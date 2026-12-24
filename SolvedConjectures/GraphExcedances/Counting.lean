import SolvedConjectures.GraphExcedances.Orders
open Finset Polynomial
namespace GraphExcedance
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- order the vertices outside `{a,b,c}` by layers, the layers being arranged by `l` -/
noncomputable def layer (G : SimpleGraph V) (b c : V) (l : ℕ → ℕ) (v : V) : ℕ :=
  3 + (l ((avoid G b).dist c v) * Fintype.card V + (Fintype.equivFin V v : ℕ))

lemma layer_ge (G : SimpleGraph V) (b c : V) (l : ℕ → ℕ) (v : V) : 3 ≤ layer G b c l v := by
  unfold layer; omega

lemma layer_inj (G : SimpleGraph V) (b c : V) (l : ℕ → ℕ) :
    Function.Injective (layer G b c l) := by
  intro u v h
  unfold layer at h
  have hu := (Fintype.equivFin V u).2
  have hv := (Fintype.equivFin V v).2
  have h' := Nat.add_left_cancel h
  have := congrArg (· % Fintype.card V) h'
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at this
  exact (Fintype.equivFin V).injective (Fin.ext this)

lemma layer_lt {G : SimpleGraph V} {b c : V} {l : ℕ → ℕ} {u v : V}
    (h : l ((avoid G b).dist c u) < l ((avoid G b).dist c v)) :
    layer G b c l u < layer G b c l v := by
  unfold layer
  have hu := (Fintype.equivFin V u).2
  have := Nat.mul_le_mul_right (Fintype.card V) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at this
  omega

section
variable {G : SimpleGraph V} {a b c : V} (hac : a ≠ c)
    {σ : Equiv.Perm V} (hσ : Supported G σ) (h1 : σ a = b) (h2 : σ b = c) (hab : a ≠ b) (hbc : b ≠ c)
    (hc : cyc σ + (avoid G b).dist c a + 1 = Fintype.card V) (hm : 2 ≤ (avoid G b).dist c a)
include hac hσ h1 h2 hab hbc hc hm

lemma moved_eq :
    ({v | σ v ≠ v ∧ ¬ (v ∈ ({a, b, c} : Finset V) ∧ σ v ∈ ({a, b, c} : Finset V))} : Finset V) =
      (range ((avoid G b).dist c a)).image fun i => (σ ^ i) c := by
  obtain ⟨s1, s2, s3, s4⟩ := structure_lemma hac hσ h1 h2 hab hbc hc
  ext v
  simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
  constructor
  · rintro ⟨hv, hn⟩
    rw [← Equiv.Perm.mem_support, s3, mem_insert, mem_image] at hv
    rcases hv with rfl | ⟨i, hi, rfl⟩
    · exact absurd ⟨by simp, by simp [h2]⟩ hn
    · rw [mem_range] at hi
      refine ⟨i, ?_, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h
      · exact absurd ⟨by simp [s1], by simp [s1, h1]⟩ hn
  · rintro ⟨i, hi, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← Equiv.Perm.mem_support, s3]
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_range.2 (by omega)))
    · have hs : σ ((σ ^ i) c) = (σ ^ (i + 1)) c := by rw [pow_succ']; rfl
      rw [hs]
      simp only [mem_insert, mem_singleton]
      have d1 := s2 i (by omega)
      have d2 := s2 (i + 1) (by omega)
      have n1 := s4 i (by omega)
      have n2 := s4 (i + 1) (by omega)
      rintro ⟨h, h'⟩
      rcases h with h | h | h
      · rw [h] at d1; omega
      · exact n1 h
      · rcases h' with h' | h' | h'
        · rw [h'] at d2; rw [h, SimpleGraph.dist_self] at d1; omega
        · exact n2 h'
        · rw [h', SimpleGraph.dist_self] at d2; omega

lemma orbit_injOn :
    Set.InjOn (fun i => (σ ^ i) c) (range ((avoid G b).dist c a) : Finset ℕ) := by
  obtain ⟨_, s2, _, _⟩ := structure_lemma hac hσ h1 h2 hab hbc hc
  intro i hi j hj h
  simp only [coe_range, Set.mem_Iio] at hi hj
  have := s2 i hi.le
  have h' := s2 j hj.le
  simp only at h
  rw [h] at this; omega

lemma e'_add_inv {g : V → ℕ} (hg : Function.Injective g) (h3 : ∀ v, 3 ≤ g v) :
    e' a b c g σ + e' a b c g σ⁻¹ = (avoid G b).dist c a := by
  have hM := moved_eq hac hσ h1 h2 hab hbc hc hm
  have hcard := card_image_of_injOn (orbit_injOn hac hσ h1 h2 hab hbc hc hm)
  rw [← hM, card_range] at hcard
  rw [← hcard, ← card_filter_add_card_filter_not
    (s := ({v | σ v ≠ v ∧ ¬ (v ∈ ({a, b, c} : Finset V) ∧ σ v ∈ ({a, b, c} : Finset V))} : Finset V))
    (fun v => rk a b c 0 1 2 g v < rk a b c 0 1 2 g (σ v))]
  have hinj := rk_inj hab hbc hac hg h3 (w₁ := 0) (w₂ := 1) (w₃ := 2) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have i1 : ∀ u, σ⁻¹ (σ u) = u := fun u => by simp
  have i2 : ∀ u, σ (σ⁻¹ u) = u := fun u => by simp
  congr 1
  · unfold e'
    rw [filter_filter]
    congr 1
    apply filter_congr
    intro v _
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨⟨fun e => by rw [e] at h; omega, h'⟩, h⟩
    · rintro ⟨⟨_, h'⟩, h⟩
      exact ⟨h, h'⟩
  · unfold e'
    rw [filter_filter]
    symm
    apply card_bij (fun v _ => σ v)
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      obtain ⟨⟨h, h'⟩, h''⟩ := hv
      refine ⟨?_, ?_⟩
      · rw [i1]
        have : rk a b c 0 1 2 g v ≠ rk a b c 0 1 2 g (σ v) := fun e => h (hinj e).symm
        omega
      · rw [i1]; tauto
    · intro u _ v _ h; exact σ.injective h
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      refine ⟨σ⁻¹ v, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and, i2]
      refine ⟨⟨fun e => ?_, by tauto⟩, by omega⟩
      rw [← e] at hv; omega

lemma e'_eq {l : ℕ → ℕ} (hl : ∀ i, 1 ≤ i → i + 1 < (avoid G b).dist c a → l i ≠ l (i + 1)) :
    e' a b c (layer G b c l) σ =
      #{i ∈ range ((avoid G b).dist c a) | i = 0 ∨ (i + 1 < (avoid G b).dist c a ∧ l i < l (i + 1))} := by
  obtain ⟨s1, s2, s3, s4⟩ := structure_lemma hac hσ h1 h2 hab hbc hc
  have hM := moved_eq hac hσ h1 h2 hab hbc hc hm
  have hio := orbit_injOn hac hσ h1 h2 hab hbc hc hm
  have key : ({v | rk a b c 0 1 2 (layer G b c l) v < rk a b c 0 1 2 (layer G b c l) (σ v) ∧
      ¬ (v ∈ ({a, b, c} : Finset V) ∧ σ v ∈ ({a, b, c} : Finset V))} : Finset V) =
      ((range ((avoid G b).dist c a)).filter fun i => i = 0 ∨
        (i + 1 < (avoid G b).dist c a ∧ l i < l (i + 1))).image fun i => (σ ^ i) c := by
    have e1 : ({v | rk a b c 0 1 2 (layer G b c l) v < rk a b c 0 1 2 (layer G b c l) (σ v) ∧
      ¬ (v ∈ ({a, b, c} : Finset V) ∧ σ v ∈ ({a, b, c} : Finset V))} : Finset V) =
      ({v | σ v ≠ v ∧ ¬ (v ∈ ({a, b, c} : Finset V) ∧ σ v ∈ ({a, b, c} : Finset V))} :
        Finset V).filter
        fun v => rk a b c 0 1 2 (layer G b c l) v < rk a b c 0 1 2 (layer G b c l) (σ v) := by
      rw [filter_filter]
      apply filter_congr
      intro v _
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨⟨fun e => by rw [e] at h; omega, h'⟩, h⟩
      · rintro ⟨⟨_, h'⟩, h⟩
        exact ⟨h, h'⟩
    rw [e1, hM, filter_image]
    congr 1
    apply filter_congr
    intro i hi
    rw [mem_range] at hi
    have hs : σ ((σ ^ i) c) = (σ ^ (i + 1)) c := by rw [pow_succ']; rfl
    rw [hs]
    -- value of the rank along the orbit
    have hval : ∀ j, 1 ≤ j → j < (avoid G b).dist c a →
        rk a b c 0 1 2 (layer G b c l) ((σ ^ j) c) = layer G b c l ((σ ^ j) c) := by
      intro j hj hj'
      have d := s2 j hj'.le
      have na : (σ ^ j) c ≠ a := fun h => by rw [h] at d; omega
      have nc : (σ ^ j) c ≠ c := fun h => by rw [h, SimpleGraph.dist_self] at d; omega
      simp [rk, na, nc, s4 j hj'.le]
    by_cases h0 : i = 0
    · subst h0
      have := layer_ge G b c l ((σ ^ (0 + 1)) c)
      rw [hval (0 + 1) (by omega) (by omega)]
      simp only [pow_zero, Equiv.Perm.one_apply, true_or, iff_true]
      have : rk a b c 0 1 2 (layer G b c l) c = 2 := by simp [rk, hac.symm, hbc.symm]
      omega
    · by_cases hi1 : i + 1 < (avoid G b).dist c a
      · rw [hval i (by omega) hi, hval (i + 1) (by omega) hi1]
        simp only [h0, hi1, true_and, false_or]
        have d1 := s2 i (by omega)
        have d2 := s2 (i + 1) (by omega)
        constructor
        · intro h
          by_contra hcon
          have h' : l (i + 1) < l i := by have := hl i (by omega) hi1; omega
          have := layer_lt (G := G) (b := b) (c := c) (l := l) (u := (σ ^ (i + 1)) c)
            (v := (σ ^ i) c) (by rw [d1, d2]; exact h')
          omega
        · intro h
          exact layer_lt (by rw [d1, d2]; exact h)
      · have hie : i + 1 = (avoid G b).dist c a := by omega
        rw [hie, s1]
        have : rk a b c 0 1 2 (layer G b c l) a = 0 := by simp [rk]
        rw [this]
        simp [h0]
  unfold e'
  rw [key, card_image_of_injOn]
  exact hio.mono (by intro i hi; simp only [coe_filter, Set.mem_setOf_eq] at hi; simpa using hi.1)

end

/-- a rotation of a shortest cycle through `a b c` -/
lemma exists_rotation {G : SimpleGraph V} {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hr : (avoid G b).Reachable c a) (hac : a ≠ c) :
    ∃ σ : Equiv.Perm V, Supported G σ ∧ cyc σ + (avoid G b).dist c a + 1 = Fintype.card V ∧
      σ a = b ∧ σ b = c := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hpath := p.isPath_of_length_eq_dist hp
  have hbn : b ∉ p.support := by
    intro hb
    have : ∀ {x y : V} (q : (avoid G b).Walk x y), x ≠ b → b ∉ q.support := by
      intro x y q
      induction q with
      | nil => intro h h'; simp at h'; exact h h'.symm
      | cons h q ih =>
        intro hx h'
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h'
        exact h'.elim (fun e => hx e.symm) (ih h.2.2)
    exact this p hbc.ne' hb
  let s := b :: p.support
  have hnd : s.Nodup := List.nodup_cons.2 ⟨hbn, hpath.support_nodup⟩
  have hlen : s.length = (avoid G b).dist c a + 2 := by
    simp [s, SimpleGraph.Walk.length_support, hp]
  have hget0 : s[0]'(by omega) = b := rfl
  have hget1 : s[1]'(by omega) = c := by
    simp only [s, List.getElem_cons_succ]
    rw [SimpleGraph.Walk.support_getElem_eq_getVert]; simp
  have hgetl : s[(avoid G b).dist c a + 1]'(by omega) = a := by
    simp only [s, List.getElem_cons_succ]
    rw [SimpleGraph.Walk.support_getElem_eq_getVert, ← hp]; simp
  have happ := fun i h => List.formPerm_apply_getElem s hnd i h
  have ha : s.formPerm a = b := by
    have := happ ((avoid G b).dist c a + 1) (by omega)
    rw [hgetl] at this
    rw [this]
    simp only [hlen, Nat.mod_self]
    exact hget0
  have hb : s.formPerm b = c := by
    have := happ 0 (by omega)
    rw [hget0] at this
    rw [this]
    have hmod : (0 + 1) % s.length = 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod]
    exact hget1
  refine ⟨s.formPerm, ?_, ?_, ha, hb⟩
  · intro v
    by_cases hv : v ∈ s
    · right
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
      by_cases h0 : i = 0
      · subst h0; rw [hget0, hb]; exact hbc
      · by_cases hl : i = (avoid G b).dist c a + 1
        · subst hl; rw [hgetl, ha]; exact hab
        · rw [happ i hi]
          have hmod : (i + 1) % s.length = i + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          simp only [s, List.getElem_cons_succ]
          rw [SimpleGraph.Walk.support_getElem_eq_getVert, SimpleGraph.Walk.support_getElem_eq_getVert]
          exact (p.adj_getVert_succ (by omega)).1
    · left; exact List.formPerm_apply_of_notMem hv
  · have hcy : s.formPerm.IsCycle := List.isCycle_formPerm hnd (by omega)
    have hsupp : s.formPerm.support.card = (avoid G b).dist c a + 2 := by
      rw [List.support_formPerm_of_nodup s hnd (by
        intro x hx; have := congrArg List.length hx; simp at this; omega),
        List.toFinset_card_of_nodup hnd, hlen]
    have hle : s.formPerm.support.card ≤ Fintype.card V := card_le_univ _
    unfold cyc
    rw [hcy.cycleType, hsupp]
    rw [hsupp] at hle
    simp only [Multiset.card_singleton]
    omega

end GraphExcedance
