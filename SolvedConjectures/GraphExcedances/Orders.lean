import SolvedConjectures.GraphExcedances.Structure
open Finset Polynomial
namespace GraphExcedance
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- rank function: prescribed values at `a, b, c`, and `g` elsewhere -/
def rk (a b c : V) (w₁ w₂ w₃ : ℕ) (g : V → ℕ) (v : V) : ℕ :=
  if v = a then w₁ else if v = b then w₂ else if v = c then w₃ else g v

lemma rk_inj {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {w₁ w₂ w₃ : ℕ} {g : V → ℕ}
    (hg : Function.Injective g) (h3 : ∀ v, 3 ≤ g v) (h1 : w₁ < 3) (h2 : w₂ < 3) (h3' : w₃ < 3)
    (h12 : w₁ ≠ w₂) (h23 : w₂ ≠ w₃) (h13 : w₁ ≠ w₃) :
    Function.Injective (rk a b c w₁ w₂ w₃ g) := by
  intro u v h
  have hu := h3 u
  have hv := h3 v
  unfold rk at h
  split_ifs at h <;> first | omega | (subst_vars; rfl) | exact hg h

/-- excedances other than those inside `{a, b, c}` -/
def e' (a b c : V) (g : V → ℕ) (σ : Equiv.Perm V) : ℕ :=
  #{v | rk a b c 0 1 2 g v < rk a b c 0 1 2 g (σ v) ∧
    ¬ (v ∈ ({a, b, c} : Finset V) ∧ σ v ∈ ({a, b, c} : Finset V))}

lemma exr_rk {G : SimpleGraph V} {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hn : ¬ G.Adj a c) {g : V → ℕ} (h3 : ∀ v, 3 ≤ g v) {w₁ w₂ w₃ : ℕ}
    (h1 : w₁ < 3) (h2 : w₂ < 3) (h3' : w₃ < 3) {σ : Equiv.Perm V} (hσ : Supported G σ) :
    exr (rk a b c w₁ w₂ w₃ g) σ = e' a b c g σ +
      ((if σ a = b ∧ w₁ < w₂ then 1 else 0) +
        ((if (σ b = a ∧ w₂ < w₁) ∨ (σ b = c ∧ w₂ < w₃) then 1 else 0) +
          (if σ c = b ∧ w₃ < w₂ then 1 else 0))) := by
  have hac' : σ a ≠ c := fun h => (hσ a).elim (fun h' => hac (h'.symm.trans h)) (fun h' => hn (h ▸ h'))
  have hca' : σ c ≠ a := fun h => (hσ c).elim (fun h' => hac (h.symm.trans h'))
    (fun h' => hn (h ▸ h').symm)
  unfold exr
  rw [← card_filter_add_card_filter_not
    (s := {v | rk a b c w₁ w₂ w₃ g v < rk a b c w₁ w₂ w₃ g (σ v)})
    (fun v => ¬ (v ∈ ({a, b, c} : Finset V) ∧ σ v ∈ ({a, b, c} : Finset V)))]
  congr 1
  · unfold e'
    rw [filter_filter]
    congr 1
    apply filter_congr
    intro v _
    have hv := h3 v
    have hs := h3 (σ v)
    simp only [mem_insert, mem_singleton, rk]
    constructor <;> rintro ⟨h, h'⟩ <;> refine ⟨?_, h'⟩ <;>
      (split_ifs at h ⊢ <;> first | omega | (exfalso; apply h'; constructor <;> tauto))
  · rw [filter_filter]
    have : ({v | rk a b c w₁ w₂ w₃ g v < rk a b c w₁ w₂ w₃ g (σ v) ∧
        ¬¬ (v ∈ ({a, b, c} : Finset V) ∧ σ v ∈ ({a, b, c} : Finset V))} : Finset V) =
        ({a, b, c} : Finset V).filter (fun v => rk a b c w₁ w₂ w₃ g v < rk a b c w₁ w₂ w₃ g (σ v) ∧
          σ v ∈ ({a, b, c} : Finset V)) := by
      ext v; simp only [mem_filter, mem_univ, true_and, not_not]; tauto
    rw [this, card_filter, sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]),
      sum_singleton]
    have hba := hab.symm
    have hcb := hbc.symm
    have hca := hac.symm
    congr 1
    · by_cases h : σ a = b
      · simp [h, rk, hba]
      · by_cases h'' : σ a = a
        · simp [h'', hab]
        · simp [h, h'', hac']
    · congr 1
      · by_cases h : σ b = a
        · simp [h, rk, hba, hac]
        · by_cases h' : σ b = c
          · simp [h', rk, hba, hca, hcb]
          · by_cases h'' : σ b = b
            · simp [h'', hba, hbc]
            · simp [h, h', h'']
      · by_cases h : σ c = b
        · simp [h, rk, hba, hca, hcb]
        · by_cases h'' : σ c = c
          · simp [h'', hcb]
          · simp [h, h'', hca']

/-- The identity comparing four orders, for one permutation. -/
lemma four_orders {G : SimpleGraph V} {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hn : ¬ G.Adj a c) {g : V → ℕ} (h3 : ∀ v, 3 ≤ g v) {σ : Equiv.Perm V} (hσ : Supported G σ)
    (t : ℂ) :
    t ^ exr (rk a b c 0 1 2 g) σ - t ^ exr (rk a b c 1 0 2 g) σ - t ^ exr (rk a b c 1 2 0 g) σ
      + t ^ exr (rk a b c 2 1 0 g) σ =
    (t - 1) ^ 2 * ((if σ a = b ∧ σ b = c then t ^ e' a b c g σ else 0) +
      (if σ c = b ∧ σ b = a then t ^ e' a b c g σ else 0)) := by
  rw [exr_rk hab hbc hac hn h3 (by omega) (by omega) (by omega) hσ,
    exr_rk hab hbc hac hn h3 (by omega) (by omega) (by omega) hσ,
    exr_rk hab hbc hac hn h3 (by omega) (by omega) (by omega) hσ,
    exr_rk hab hbc hac hn h3 (by omega) (by omega) (by omega) hσ]
  have x1 : ¬ (σ a = b ∧ σ c = b) := fun h => hac (σ.injective (h.1.trans h.2.symm))
  have x2 : ¬ (σ b = a ∧ σ b = c) := fun h => hac (h.1.symm.trans h.2)
  by_cases p1 : σ a = b <;> by_cases p2 : σ c = b <;> by_cases p3 : σ b = a <;>
    by_cases p4 : σ b = c <;> first | (exfalso; tauto) | skip
  all_goals simp [p1, p2, p3, p4, hab, hbc, hac, hab.symm, hbc.symm, hac.symm, pow_add]
  all_goals try ring

end GraphExcedance
