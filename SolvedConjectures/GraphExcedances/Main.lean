import SolvedConjectures.GraphExcedances.Counting
open Finset Polynomial
namespace GraphExcedance
variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
lemma coeff_eq (G : SimpleGraph V) (o : LinearOrder V) (t : ℂ) (j : ℕ) :
    (eulerianStirling G o t).coeff j =
      ∑ σ ∈ (univ : Finset (Equiv.Perm V)).filter (fun σ => Supported G σ ∧ cyc σ = j),
        t ^ exc o σ := by
  unfold eulerianStirling
  rw [finsetSum_coeff, ← filter_filter, sum_filter (p := fun σ => cyc σ = j)]
  apply sum_congr rfl
  intro σ _
  rw [coeff_C_mul_X_pow]
  simp only [eq_comm]

lemma exc_lift (r : V → ℕ) (hr : Function.Injective r) (σ : Equiv.Perm V) :
    exc (LinearOrder.lift' r hr) σ = exr r σ := by
  unfold exc exr
  congr 1

/-- The answer to the question: for complex `t ∉ {0, 1, -1}`, if `E_{G,<}(x, 1, t)` is the same
for all linear orders, then every block of `G` is complete. -/
theorem blocksComplete_of_orderIndependent (G : SimpleGraph V) (t : ℂ)
    (h0 : t ≠ 0) (h1 : t ≠ 1) (hm1 : t ≠ -1)
    (h : ∀ o o' : LinearOrder V, eulerianStirling G o t = eulerianStirling G o' t) :
    BlocksComplete G := by
  classical
  by_contra hB
  obtain ⟨a, b, c, hab, hbc, hac, hn, hr⟩ := exists_triple hB
  have hab' := hab.ne
  have hbc' := hbc.ne
  set m := (avoid G b).dist c a with hmdef
  have hm : 2 ≤ m := by
    have p := hr.pos_dist_of_ne hac.symm
    have q : m ≠ 1 := fun e => hn (SimpleGraph.dist_eq_one_iff_adj.1 e).1.symm
    omega
  obtain ⟨τ, t1, t2, t3, t4⟩ := exists_rotation hab hbc hr hac
  -- permutations through `a → b → c`
  let F := (univ : Finset (Equiv.Perm V)).filter
    (fun σ => (Supported G σ ∧ cyc σ = Fintype.card V - (m + 1)) ∧ σ a = b ∧ σ b = c)
  have hFpos : (F.card : ℂ) ≠ 0 := by
    have : τ ∈ F := by
      simp only [F, mem_filter, mem_univ, true_and]
      exact ⟨⟨t1, by omega⟩, t3, t4⟩
    exact_mod_cast (card_pos.2 ⟨τ, this⟩).ne'
  have hcard : m + 1 ≤ Fintype.card V := by omega
  have main : ∀ (l : ℕ → ℕ) (p : ℕ), (∀ i, 1 ≤ i → i + 1 < m → l i ≠ l (i + 1)) →
      #{i ∈ range m | i = 0 ∨ (i + 1 < m ∧ l i < l (i + 1))} = p →
      t ^ p + t ^ (m - p) = 0 := by
    intro l p hl hp
    let g := layer G b c l
    have hg := layer_inj G b c l
    have h3 := layer_ge G b c l
    have hS : ∀ r r' : V → ℕ, Function.Injective r → Function.Injective r' →
        ∑ σ ∈ (univ : Finset (Equiv.Perm V)).filter
          (fun σ => Supported G σ ∧ cyc σ = Fintype.card V - (m + 1)), t ^ exr r σ =
        ∑ σ ∈ (univ : Finset (Equiv.Perm V)).filter
          (fun σ => Supported G σ ∧ cyc σ = Fintype.card V - (m + 1)), t ^ exr r' σ := by
      intro r r' hr hr'
      have := congrArg (fun P => P.coeff (Fintype.card V - (m + 1)))
        (h (LinearOrder.lift' r hr) (LinearOrder.lift' r' hr'))
      simp only [coeff_eq, exc_lift] at this
      exact this
    have i1 := rk_inj hab' hbc' hac hg h3 (w₁ := 0) (w₂ := 1) (w₃ := 2) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have i2 := rk_inj hab' hbc' hac hg h3 (w₁ := 1) (w₂ := 0) (w₃ := 2) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have i3 := rk_inj hab' hbc' hac hg h3 (w₁ := 1) (w₂ := 2) (w₃ := 0) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have i4 := rk_inj hab' hbc' hac hg h3 (w₁ := 2) (w₂ := 1) (w₃ := 0) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have hsum := sum_congr (rfl : (univ : Finset (Equiv.Perm V)).filter
          (fun σ => Supported G σ ∧ cyc σ = Fintype.card V - (m + 1)) = _)
      (fun σ hσ => four_orders hab' hbc' hac hn h3 (mem_filter.1 hσ).2.1 t)
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, hS _ _ i1 i4, hS _ _ i2 i4,
      hS _ _ i3 i4, ← mul_sum, sum_add_distrib, ← sum_filter, ← sum_filter, filter_filter,
      filter_filter] at hsum
    have hz : (t - 1) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 h1)
    have hsum' := (mul_eq_zero.1 (hsum.symm.trans (by ring))).resolve_left hz
    have hFe : ∀ σ ∈ F, e' a b c g σ = p ∧ e' a b c g σ⁻¹ = m - p := by
      intro σ hσ
      simp only [F, mem_filter, mem_univ, true_and] at hσ
      obtain ⟨⟨s1, s2⟩, s3, s4⟩ := hσ
      have hc : cyc σ + (avoid G b).dist c a + 1 = Fintype.card V := by omega
      have e1 := e'_eq hac s1 s3 s4 hab' hbc' hc hm hl
      have e2 := e'_add_inv hac s1 s3 s4 hab' hbc' hc hm hg h3
      constructor
      · exact e1.trans hp
      · have : e' a b c g σ = p := e1.trans hp
        change e' a b c g σ + e' a b c g σ⁻¹ = m at e2
        omega
    have hA : ∑ σ ∈ F, t ^ e' a b c g σ = F.card * t ^ p := by
      rw [sum_congr rfl (fun σ hσ => by rw [(hFe σ hσ).1]), sum_const, nsmul_eq_mul]
    have hBs : ∑ σ ∈ (univ : Finset (Equiv.Perm V)).filter
        (fun σ => (Supported G σ ∧ cyc σ = Fintype.card V - (m + 1)) ∧ σ c = b ∧ σ b = a),
        t ^ e' a b c g σ = F.card * t ^ (m - p) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_bij' (fun σ _ => σ⁻¹) (fun σ _ => σ⁻¹) ?_ ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [F, mem_filter, mem_univ, true_and] at hσ ⊢
        obtain ⟨⟨s1, s2⟩, s3, s4⟩ := hσ
        exact ⟨⟨supported_inv s1, by rw [cyc_inv, s2]⟩, by rw [← s4]; simp, by rw [← s3]; simp⟩
      · intro σ hσ
        simp only [F, mem_filter, mem_univ, true_and] at hσ ⊢
        obtain ⟨⟨s1, s2⟩, s3, s4⟩ := hσ
        exact ⟨⟨supported_inv s1, by rw [cyc_inv, s2]⟩, by rw [← s4]; simp, by rw [← s3]; simp⟩
      · intro σ _; simp
      · intro σ _; simp
      · intro σ hσ
        simp only [mem_filter, mem_univ, true_and] at hσ
        obtain ⟨⟨s1, s2⟩, s3, s4⟩ := hσ
        have hF : σ⁻¹ ∈ F := by
          simp only [F, mem_filter, mem_univ, true_and]
          exact ⟨⟨supported_inv s1, by rw [cyc_inv, s2]⟩, by rw [← s4]; simp, by rw [← s3]; simp⟩
        have := (hFe _ hF).2
        rw [inv_inv] at this
        rw [this]
    have hfin : (F.card : ℂ) * (t ^ p + t ^ (m - p)) = 0 := by
      rw [mul_add, ← hA, ← hBs]; exact hsum'
    exact (mul_eq_zero.1 hfin).resolve_left hFpos
  -- first arrangement: layers in increasing order
  have r1 : t ^ (m - 1) + t ^ (m - (m - 1)) = 0 := by
    apply main id (m - 1) (fun i _ _ => by simp)
    have : (range m).filter (fun i => i = 0 ∨ (i + 1 < m ∧ id i < id (i + 1))) = range (m - 1) := by
      ext i; simp only [mem_filter, mem_range, id]; omega
    rw [this, card_range]
  rw [show m - (m - 1) = 1 by omega, pow_one] at r1
  rcases Nat.lt_or_ge m 4 with hm4 | hm4
  · have : m = 2 ∨ m = 3 := by omega
    rcases this with e | e
    · rw [e] at r1
      apply h0
      have : (2 : ℂ) * t = 0 := by linear_combination r1
      simpa using this
    · rw [e] at r1
      have : t * (t + 1) = 0 := by linear_combination r1
      rcases mul_eq_zero.1 this with h' | h'
      · exact h0 h'
      · exact hm1 (eq_neg_of_add_eq_zero_left h')
  · -- second arrangement: a single ascent, from the first layer to the second
    have r2 : t ^ 2 + t ^ (m - 2) = 0 := by
      apply main (fun j => if j = 1 then 0 else m + 1 - j) 2
      · intro i hi hi'
        split_ifs <;> omega
      · have : (range m).filter (fun i => i = 0 ∨ (i + 1 < m ∧
            (if i = 1 then 0 else m + 1 - i) < (if i + 1 = 1 then 0 else m + 1 - (i + 1)))) =
            {0, 1} := by
          ext i
          simp only [mem_filter, mem_range, mem_insert, mem_singleton]
          constructor
          · rintro ⟨h, h' | ⟨h', h''⟩⟩
            · exact Or.inl h'
            · split_ifs at h'' <;> omega
          · rintro (rfl | rfl)
            · exact ⟨by omega, Or.inl rfl⟩
            · refine ⟨by omega, Or.inr ⟨by omega, ?_⟩⟩
              simp; omega
        rw [this]; rfl
    have e1 : t ^ (m - 1) = t * t ^ (m - 2) := by
      rw [← pow_succ']; congr 1; omega
    rw [e1] at r1
    have : t * ((t - 1) * (t + 1)) = 0 := by linear_combination t * r2 - r1
    rcases mul_eq_zero.1 this with h' | h'
    · exact h0 h'
    · rcases mul_eq_zero.1 h' with h' | h'
      · exact h1 (sub_eq_zero.1 h')
      · exact hm1 (eq_neg_of_add_eq_zero_left h')

theorem main : MainStatement := fun _ _ _ G t h0 h1 hm1 h =>
  blocksComplete_of_orderIndependent G t h0 h1 hm1 h

end GraphExcedance
