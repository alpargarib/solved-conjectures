import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Cycle decompositions of circulant graphs: definitions and the gluing and lifting lemmas
-/

namespace HajosCirculant

open SimpleGraph

/-- The edges of `G` can be partitioned into at most `k` cycles. -/
def CycleDecomposition {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Finset (Set (Sym2 V)), D.card ≤ k ∧
    (∀ E ∈ D, ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ {e | e ∈ w.edges} = E) ∧
    (∀ E ∈ D, ∀ F ∈ D, E ≠ F → Disjoint E F) ∧
    ∀ e, e ∈ G.edgeSet ↔ ∃ E ∈ D, e ∈ E

theorem CycleDecomposition.mono {V : Type*} {G : SimpleGraph V} {a b : ℕ}
    (h : CycleDecomposition G a) (hab : a ≤ b) : CycleDecomposition G b := by
  obtain ⟨D, h1, h2⟩ := h
  exact ⟨D, h1.trans hab, h2⟩

theorem cycleDecomposition_bot {V : Type*} : CycleDecomposition (⊥ : SimpleGraph V) 0 :=
  ⟨∅, by simp, by simp, by simp, by simp⟩

/-- Two decompositions of edge-disjoint graphs give one of the union. -/
theorem CycleDecomposition.sup {V : Type*} {G H : SimpleGraph V} {a b : ℕ}
    (hG : CycleDecomposition G a) (hH : CycleDecomposition H b)
    (hd : ∀ x y, G.Adj x y → ¬ H.Adj x y) : CycleDecomposition (G ⊔ H) (a + b) := by
  classical
  obtain ⟨D, h1, h2, h3, h4⟩ := hG
  obtain ⟨D', h1', h2', h3', h4'⟩ := hH
  have key : ∀ E ∈ D, ∀ F ∈ D', Disjoint E F := by
    intro E hE F hF
    rw [Set.disjoint_left]
    intro e he he'
    have g1 := (h4 e).2 ⟨E, hE, he⟩
    have g2 := (h4' e).2 ⟨F, hF, he'⟩
    induction e with
    | _ x y => exact hd x y g1 g2
  refine ⟨D ∪ D', (Finset.card_union_le _ _).trans (by omega), ?_, ?_, ?_⟩
  · intro E hE
    rcases Finset.mem_union.1 hE with hE | hE
    · obtain ⟨v, w, hw, hE⟩ := h2 E hE
      exact ⟨v, w.mapLe le_sup_left, hw.mapLe _, by simpa using hE⟩
    · obtain ⟨v, w, hw, hE⟩ := h2' E hE
      exact ⟨v, w.mapLe le_sup_right, hw.mapLe _, by simpa using hE⟩
  · intro E hE F hF hEF
    rcases Finset.mem_union.1 hE with hE | hE <;> rcases Finset.mem_union.1 hF with hF | hF
    · exact h3 E hE F hF hEF
    · exact key E hE F hF
    · exact (key F hF E hE).symm
    · exact h3' E hE F hF hEF
  · intro e
    rw [edgeSet_sup, Set.mem_union, h4, h4']
    constructor
    · rintro (⟨E, hE, he⟩ | ⟨E, hE, he⟩)
      · exact ⟨E, Finset.mem_union_left _ hE, he⟩
      · exact ⟨E, Finset.mem_union_right _ hE, he⟩
    · rintro ⟨E, hE, he⟩
      rcases Finset.mem_union.1 hE with hE | hE
      · exact Or.inl ⟨E, hE, he⟩
      · exact Or.inr ⟨E, hE, he⟩

/-- The circulant graph on `ZMod n` with a set of natural numbers as jumps. -/
def circ (n : ℕ) (T : Finset ℕ) : SimpleGraph (ZMod n) :=
  circulantGraph ((fun t : ℕ => (t : ZMod n)) '' (T : Set ℕ))

/-- All jumps lie strictly between `0` and `n / 2`. -/
def InRange (n : ℕ) (T : Finset ℕ) : Prop := ∀ t ∈ T, 0 < t ∧ 2 * t < n

theorem cast_ne_zero {n t : ℕ} (h0 : 0 < t) (h : t < n) : (t : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hd => absurd (Nat.le_of_dvd h0 hd) (by omega)

theorem circ_adj {n : ℕ} {T : Finset ℕ} (hT : InRange n T) (x y : ZMod n) :
    (circ n T).Adj x y ↔ ∃ t ∈ T, x = y + t ∨ y = x + t := by
  simp only [circ, circulantGraph_adj, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨-, ⟨t, ht, h⟩ | ⟨t, ht, h⟩⟩
    · exact ⟨t, ht, Or.inl (by rw [h]; ring)⟩
    · exact ⟨t, ht, Or.inr (by rw [h]; ring)⟩
  · rintro ⟨t, ht, h⟩
    have h0 := cast_ne_zero (hT t ht).1 (show t < n by have := hT t ht; omega)
    rcases h with rfl | rfl
    · exact ⟨by simpa using h0, Or.inl ⟨t, ht, by ring⟩⟩
    · exact ⟨by simpa using h0, Or.inr ⟨t, ht, by ring⟩⟩

theorem jump_unique {n s t : ℕ} (hs : 0 < s ∧ 2 * s < n) (ht : 0 < t ∧ 2 * t < n) {x y : ZMod n}
    (h1 : x = y + s ∨ y = x + s) (h2 : x = y + t ∨ y = x + t) : s = t := by
  have same : (s : ZMod n) = t → s = t := by
    intro h
    rw [ZMod.natCast_eq_natCast_iff'] at h
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  have opp : ((s + t : ℕ) : ZMod n) ≠ 0 := cast_ne_zero (by omega) (by omega)
  push_cast at opp
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact same (by linear_combination h2 - h1)
  · exact absurd (by linear_combination -h1 - h2) opp
  · exact absurd (by linear_combination -h1 - h2) opp
  · exact same (by linear_combination h2 - h1)

theorem circ_union {n : ℕ} {T U : Finset ℕ} (hT : InRange n T) (hU : InRange n U)
    (hd : Disjoint T U) {a b : ℕ} (h1 : CycleDecomposition (circ n T) a)
    (h2 : CycleDecomposition (circ n U) b) : CycleDecomposition (circ n (T ∪ U)) (a + b) := by
  have hTU : InRange n (T ∪ U) := by
    intro t ht
    rcases Finset.mem_union.1 ht with h | h
    exacts [hT t h, hU t h]
  have e : circ n (T ∪ U) = circ n T ⊔ circ n U := by
    ext x y
    rw [sup_adj, circ_adj hTU, circ_adj hT, circ_adj hU]
    simp only [Finset.mem_union, or_and_right, exists_or]
  rw [e]
  refine h1.sup h2 ?_
  intro x y hx hy
  obtain ⟨s, hs, h⟩ := (circ_adj hT x y).1 hx
  obtain ⟨t, ht, h'⟩ := (circ_adj hU x y).1 hy
  have := jump_unique (hT s hs) (hU t ht) h h'
  subst this
  exact Finset.disjoint_left.1 hd hs ht

/-! ### Lifting along `x ↦ d x + i` -/

/-- The `i`-th coset copy of `ZMod m` in `ZMod (d * m)`. -/
def copy (d m i : ℕ) (x : ZMod m) : ZMod (d * m) := ((d * x.val + i : ℕ) : ZMod (d * m))

theorem copy_add (d m i t : ℕ) [NeZero m] (x : ZMod m) :
    copy d m i (x + t) = copy d m i x + ((d * t : ℕ) : ZMod (d * m)) := by
  unfold copy
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
  have h : (x + t).val ≡ x.val + t [MOD m] := by
    rw [ZMod.val_add, ZMod.val_natCast]
    simp [Nat.ModEq]
  have h2 := (h.mul_left' d).add_right i
  have e : d * x.val + i + d * t = d * (x.val + t) + i := by ring
  rw [e]
  exact h2

theorem copy_inj {d m i j : ℕ} [NeZero m] (hi : i < d) (hj : j < d) {x y : ZMod m}
    (h : copy d m i x = copy d m j y) : i = j ∧ x = y := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have b : ∀ {k v : ℕ}, k < d → v < m → d * v + k < d * m := by
    intro k v hk hv
    calc d * v + k < d * v + d := by omega
      _ = d * (v + 1) := by ring
      _ ≤ d * m := Nat.mul_le_mul_left _ hv
  unfold copy at h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (b hi hx), Nat.mod_eq_of_lt (b hj hy)] at h
  have e1 : i = j := by
    have := congrArg (· % d) h
    simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this
  subst e1
  have hd : 0 < d := by omega
  have e2 : x.val = y.val := Nat.eq_of_mul_eq_mul_left hd (by omega)
  exact ⟨rfl, ZMod.val_injective m e2⟩

theorem copy_surj {d m : ℕ} [NeZero m] (hd : 0 < d) (z : ZMod (d * m)) :
    ∃ i < d, ∃ x : ZMod m, copy d m i x = z := by
  have : NeZero (d * m) := ⟨Nat.mul_ne_zero hd.ne' (NeZero.ne m)⟩
  have hz := ZMod.val_lt z
  refine ⟨z.val % d, Nat.mod_lt _ hd, ((z.val / d : ℕ) : ZMod m), ?_⟩
  unfold copy
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hz), Nat.div_add_mod]
  simp

theorem inRange_mul {d m : ℕ} (hd : 0 < d) {T : Finset ℕ} (hT : InRange m T) :
    InRange (d * m) (T.image (d * ·)) := by
  intro u hu
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
  have := hT t ht
  refine ⟨Nat.mul_pos hd this.1, ?_⟩
  calc 2 * (d * t) = d * (2 * t) := by ring
    _ < d * m := Nat.mul_lt_mul_of_pos_left this.2 hd

theorem copy_adj {d m i : ℕ} [NeZero m] (hd : 0 < d) {T : Finset ℕ} (hT : InRange m T)
    {x y : ZMod m} (h : (circ m T).Adj x y) :
    (circ (d * m) (T.image (d * ·))).Adj (copy d m i x) (copy d m i y) := by
  rw [circ_adj (inRange_mul hd hT)]
  obtain ⟨t, ht, h⟩ := (circ_adj hT x y).1 h
  refine ⟨d * t, Finset.mem_image_of_mem _ ht, ?_⟩
  rcases h with rfl | rfl
  · exact Or.inl (copy_add ..)
  · exact Or.inr (copy_add ..)

/-- `d` disjoint copies of a decomposed graph. -/
theorem lift {d m k : ℕ} [NeZero m] (hd : 0 < d) {T : Finset ℕ} (hT : InRange m T)
    (h : CycleDecomposition (circ m T) k) :
    CycleDecomposition (circ (d * m) (T.image (d * ·))) (d * k) := by
  classical
  obtain ⟨D, h1, h2, h3, h4⟩ := h
  let f : ℕ × Set (Sym2 (ZMod m)) → Set (Sym2 (ZMod (d * m))) :=
    fun p => Sym2.map (copy d m p.1) '' p.2
  refine ⟨(Finset.range d ×ˢ D).image f, ?_, ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul_left _ h1
  · intro E hE
    obtain ⟨⟨i, F⟩, hp, rfl⟩ := Finset.mem_image.1 hE
    obtain ⟨hi, hF⟩ := Finset.mem_product.1 hp
    obtain ⟨v, w, hw, hwF⟩ := h2 F hF
    let g : circ m T →g circ (d * m) (T.image (d * ·)) := ⟨copy d m i, copy_adj hd hT⟩
    have hi' : i < d := Finset.mem_range.1 hi
    have hg : Function.Injective g := fun x y hxy => (copy_inj hi' hi' hxy).2
    refine ⟨_, w.map g, hw.map hg, ?_⟩
    ext e
    simp only [Walk.edges_map, List.mem_map, Set.mem_ofPred_eq, f, ← hwF, Set.mem_image]
    rfl
  · intro E hE F hF hEF
    obtain ⟨⟨i, E⟩, hp, rfl⟩ := Finset.mem_image.1 hE
    obtain ⟨⟨j, F⟩, hq, rfl⟩ := Finset.mem_image.1 hF
    obtain ⟨hi, hE⟩ := Finset.mem_product.1 hp
    obtain ⟨hj, hF⟩ := Finset.mem_product.1 hq
    have hi' : i < d := Finset.mem_range.1 hi
    have hj' : j < d := Finset.mem_range.1 hj
    rw [Set.disjoint_left]
    rintro _ ⟨e, he, rfl⟩ ⟨e', he', hee⟩
    apply hEF
    have key : i = j ∧ e = e' := by
      dsimp only at hee he he'
      induction e with
      | _ x y =>
        induction e' with
        | _ x' y' =>
          rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hee
          rcases hee with ⟨a, b⟩ | ⟨a, b⟩
          · obtain ⟨r, a⟩ := copy_inj hj' hi' a
            obtain ⟨-, b⟩ := copy_inj hj' hi' b
            exact ⟨r.symm, by rw [a, b]⟩
          · obtain ⟨r, a⟩ := copy_inj hj' hi' a
            obtain ⟨-, b⟩ := copy_inj hj' hi' b
            exact ⟨r.symm, by rw [a, b, Sym2.eq_swap]⟩
    obtain ⟨rfl, rfl⟩ := key
    have : E = F := by
      by_contra hne
      exact Set.disjoint_left.1 (h3 E hE F hF hne) he he'
    rw [this]
  · intro e
    constructor
    · intro he
      induction e with
      | _ x y =>
        have adj : ∀ x y, (∃ t ∈ T, y = x + ((d * t : ℕ) : ZMod (d * m))) →
            ∃ i < d, ∃ E ∈ D, s(x, y) ∈ f (i, E) := by
          rintro x y ⟨t, ht, rfl⟩
          obtain ⟨i, hi, x, rfl⟩ := copy_surj hd x
          have : (circ m T).Adj x (x + t) := (circ_adj hT _ _).2 ⟨t, ht, Or.inr rfl⟩
          obtain ⟨E, hE, hxE⟩ := (h4 s(x, x + t)).1 this
          exact ⟨i, hi, E, hE, _, hxE, by rw [Sym2.map_mk, copy_add]⟩
        obtain ⟨u, hu, h⟩ := (circ_adj (inRange_mul hd hT) x y).1 he
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
        rcases h with h | h
        · obtain ⟨i, hi, E, hE, hx⟩ := adj y x ⟨t, ht, h⟩
          rw [Sym2.eq_swap] at hx
          exact ⟨_, Finset.mem_image_of_mem f
            (Finset.mem_product.2 ⟨Finset.mem_range.2 hi, hE⟩), hx⟩
        · obtain ⟨i, hi, E, hE, hx⟩ := adj x y ⟨t, ht, h⟩
          exact ⟨_, Finset.mem_image_of_mem f
            (Finset.mem_product.2 ⟨Finset.mem_range.2 hi, hE⟩), hx⟩
    · rintro ⟨E, hE, he⟩
      obtain ⟨⟨i, F⟩, hp, rfl⟩ := Finset.mem_image.1 hE
      obtain ⟨-, hF⟩ := Finset.mem_product.1 hp
      obtain ⟨e, heF, rfl⟩ := he
      have := (h4 e).2 ⟨F, hF, heF⟩
      induction e with
      | _ x y => exact copy_adj hd hT this

end HajosCirculant
