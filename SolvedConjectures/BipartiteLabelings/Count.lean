import Mathlib.Data.Nat.Dist
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Fintype.Powerset

/-!
# The counting step

`K = A × B` is the set of possible edges. For fixed vertex labels, an edge set with `q` edges that realises
all `q` lengths picks exactly one pair from each length class, which leaves at most `2 ^ (|K| - q)` choices.
-/

namespace BipartiteLabeling

open Finset

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The pair `e` has length `i` modulo `2 q + 1`. -/
def HasLen (q : ℕ) (f : A ⊕ B → ℕ) (i : ℕ) (e : A × B) : Prop :=
  Nat.dist (f (Sum.inl e.1)) (f (Sum.inr e.2)) = i ∨
    Nat.dist (f (Sum.inl e.1)) (f (Sum.inr e.2)) = 2 * q + 1 - i

instance (q : ℕ) (f : A ⊕ B → ℕ) (i : ℕ) (e : A × B) : Decidable (HasLen q f i e) := by
  unfold HasLen; infer_instance

/-- Every length `1, …, q` occurs on `E`. -/
def Covers (q : ℕ) (f : A ⊕ B → ℕ) (E : Finset (A × B)) : Prop :=
  ∀ i : Fin q, ∃ e ∈ E, HasLen q f (i + 1) e

instance (q : ℕ) (f : A ⊕ B → ℕ) (E : Finset (A × B)) : Decidable (Covers q f E) := by
  unfold Covers; infer_instance

/-- All pairs of length `i + 1`. -/
def fiber (q : ℕ) (f : A ⊕ B → ℕ) (i : Fin q) : Finset (A × B) :=
  univ.filter (HasLen q f (i + 1))

theorem mem_fiber {q : ℕ} {f : A ⊕ B → ℕ} {i : Fin q} {e : A × B} :
    e ∈ fiber q f i ↔ HasLen q f (i + 1) e := by simp [fiber]

theorem len_unique {q : ℕ} {f : A ⊕ B → ℕ} {i j : Fin q} {e : A × B}
    (hi : HasLen q f (i + 1) e) (hj : HasLen q f (j + 1) e) : i = j := by
  have := i.2; have := j.2
  unfold HasLen at hi hj
  apply Fin.ext
  omega

theorem sum_fiber_le (q : ℕ) (f : A ⊕ B → ℕ) :
    ∑ i, (fiber q f i).card ≤ Fintype.card (A × B) := by
  rw [← card_biUnion]
  · exact card_le_univ _
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro e hi hj
    exact hij (len_unique (mem_fiber.1 hi) (mem_fiber.1 hj))

theorem two_mul_le_two_pow (r : ℕ) : 2 * r ≤ 2 ^ r := by
  induction r with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · have : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ 2 (k + 1)]
      omega

theorem prod_fiber_le (q : ℕ) (f : A ⊕ B → ℕ) :
    2 ^ q * ∏ i, (fiber q f i).card ≤ 2 ^ Fintype.card (A × B) := by
  calc 2 ^ q * ∏ i, (fiber q f i).card = ∏ i, (2 * (fiber q f i).card) := by
        rw [prod_mul_distrib]; simp
    _ ≤ ∏ i, 2 ^ (fiber q f i).card := prod_le_prod' fun i _ => two_mul_le_two_pow _
    _ = 2 ^ ∑ i, (fiber q f i).card := prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (sum_fiber_le q f)

/-- An edge set with `q` edges covering all lengths is a system of representatives of the length classes. -/
theorem mem_image_of_covers {q : ℕ} {f : A ⊕ B → ℕ} {E : Finset (A × B)} (hq : E.card = q)
    (h : Covers q f E) :
    E ∈ (Fintype.piFinset (fiber q f)).image fun s => univ.image s := by
  choose s hs hl using h
  refine mem_image.2 ⟨s, Fintype.mem_piFinset.2 fun i => mem_fiber.2 (hl i), ?_⟩
  apply eq_of_subset_of_card_le
  · intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.1 he
    exact hs i
  · rw [card_image_of_injective _ fun i j hij => len_unique (hl i) (by rw [hij]; exact hl j)]
    simp [hq]

/-- If every member of a family of `q`-edge sets has a covering labeling with labels at most `2 q`,
the family is small. -/
theorem card_family_le {q : ℕ} (F : Finset (Finset (A × B))) (hq : ∀ E ∈ F, E.card = q)
    (h : ∀ E ∈ F, ∃ f : A ⊕ B → Fin (2 * q + 1), Covers q (fun v => (f v : ℕ)) E) :
    2 ^ q * F.card ≤
      (2 * q + 1) ^ (Fintype.card A + Fintype.card B) * 2 ^ Fintype.card (A × B) := by
  classical
  have hsub : F ⊆ (univ : Finset (A ⊕ B → Fin (2 * q + 1))).biUnion fun f =>
      (Fintype.piFinset (fiber q fun v => (f v : ℕ))).image fun s => univ.image s := by
    intro E hE
    obtain ⟨f, hf⟩ := h E hE
    exact mem_biUnion.2 ⟨f, mem_univ _, mem_image_of_covers (hq E hE) hf⟩
  calc 2 ^ q * F.card
      ≤ 2 ^ q * ∑ f : A ⊕ B → Fin (2 * q + 1), ∏ i, (fiber q (fun v => (f v : ℕ)) i).card := by
        refine Nat.mul_le_mul_left _ ((card_le_card hsub).trans (card_biUnion_le.trans ?_))
        refine sum_le_sum fun f _ => card_image_le.trans ?_
        rw [Fintype.card_piFinset]
    _ = ∑ f : A ⊕ B → Fin (2 * q + 1), 2 ^ q * ∏ i, (fiber q (fun v => (f v : ℕ)) i).card :=
        mul_sum _ _ _
    _ ≤ ∑ _f : A ⊕ B → Fin (2 * q + 1), 2 ^ Fintype.card (A × B) :=
        sum_le_sum fun f _ => prod_fiber_le q _
    _ = _ := by simp

end BipartiteLabeling
