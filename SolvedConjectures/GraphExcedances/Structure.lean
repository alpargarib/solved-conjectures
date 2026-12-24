import SolvedConjectures.GraphExcedances.Triple
open Finset Polynomial
namespace GraphExcedance
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- excedances with respect to a rank function -/
def exr (r : V → ℕ) (σ : Equiv.Perm V) : ℕ := #{v | r v < r (σ v)}

lemma cyc_inv (σ : Equiv.Perm V) : cyc σ⁻¹ = cyc σ := by
  simp [cyc, Equiv.Perm.support_inv, Equiv.Perm.cycleType_inv]

lemma supported_inv {G : SimpleGraph V} {σ : Equiv.Perm V} (h : Supported G σ) :
    Supported G σ⁻¹ := fun v => by
  rcases h (σ⁻¹ v) with h1 | h1
  · left; simpa using h1.symm
  · right; simpa using h1.symm

/-- Structure of the permutations through `a → b → c` with as many cycles as possible. -/
lemma structure_lemma {G : SimpleGraph V} {a b c : V} (hac : a ≠ c)
    {σ : Equiv.Perm V} (hσ : Supported G σ) (h1 : σ a = b) (h2 : σ b = c) (hab : a ≠ b) (hbc : b ≠ c)
    (hc : cyc σ + (avoid G b).dist c a + 1 = Fintype.card V) :
    (σ ^ (avoid G b).dist c a) c = a ∧
    (∀ i ≤ (avoid G b).dist c a, (avoid G b).dist c ((σ ^ i) c) = i) ∧
    σ.support = insert b ((range ((avoid G b).dist c a + 1)).image fun i => (σ ^ i) c) ∧
    ∀ i ≤ (avoid G b).dist c a, (σ ^ i) c ≠ b := by
  set H := avoid G b with hH
  set m := H.dist c a with hm
  have hex : ∃ p, (σ ^ p) c = a := by
    have : σ.SameCycle c a := by
      have h3 : σ.SameCycle a c := ⟨2, by simp [zpow_ofNat, pow_two, h1, h2]⟩
      exact h3.symm
    exact this.exists_nat_pow_eq
  classical
  let L := Nat.find hex
  have hL : (σ ^ L) c = a := Nat.find_spec hex
  have hmin : ∀ i < L, (σ ^ i) c ≠ a := fun i hi => Nat.find_min hex hi
  have hstep : ∀ i, (σ ^ (i + 1)) c = σ ((σ ^ i) c) := fun i => by rw [pow_succ']; rfl
  have hb : ∀ i ≤ L, (σ ^ i) c ≠ b := by
    intro i hi
    cases i with
    | zero => simpa using hbc.symm
    | succ i =>
      rw [hstep, ← h1]
      exact fun h => hmin i (by omega) (σ.injective h)
  have hcs : σ c ≠ c := fun h => hbc (σ.injective (h2.trans h.symm))
  have hmv : ∀ i, σ ((σ ^ i) c) ≠ (σ ^ i) c := by
    intro i h
    apply hcs
    apply (σ ^ i).injective
    rw [← hstep, pow_succ] at h
    simpa using h
  have hadj : ∀ i < L, H.Adj ((σ ^ i) c) ((σ ^ (i + 1)) c) := fun i hi =>
    ⟨by rw [hstep]; exact (hσ _).resolve_left (hmv i), hb i hi.le, hb (i + 1) hi⟩
  have hwalk : ∀ d i, i + d ≤ L → ∃ p : H.Walk ((σ ^ i) c) ((σ ^ (i + d)) c), p.length = d := by
    intro d
    induction d with
    | zero => intro i _; exact ⟨.nil, rfl⟩
    | succ d ih =>
      intro i hi
      obtain ⟨p, hp⟩ := ih i (by omega)
      exact ⟨p.concat (hadj (i + d) (by omega)), by simp [hp]⟩
  have hmL : m ≤ L := by
    obtain ⟨p, hp⟩ := hwalk L 0 (by omega)
    have := H.dist_le p
    simp only [zero_add, pow_zero, Equiv.Perm.one_apply] at this hp
    rw [hL, hp] at this; exact this
  -- the L + 2 points
  let S := insert b ((range (L + 1)).image fun i => (σ ^ i) c)
  have hinj : Set.InjOn (fun i => (σ ^ i) c) (range (L + 1) : Finset ℕ) := by
    have key : ∀ i j, i < j → j ≤ L → (σ ^ i) c ≠ (σ ^ j) c := by
      intro i j hij hj h
      have e : (σ ^ (j - i)) c = c := by
        apply (σ ^ i).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega, h]
      apply hmin (L - (j - i)) (by omega)
      have : (σ ^ (L - (j - i))) ((σ ^ (j - i)) c) = a := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show L - (j - i) + (j - i) = L by omega, hL]
      rwa [e] at this
    intro i hi j hj h
    simp only [coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with h' | h' | h'
    · exact absurd h (key i j h' (by omega))
    · exact h'
    · exact absurd h.symm (key j i h' (by omega))
  have hScard : S.card = L + 2 := by
    rw [card_insert_of_notMem, card_image_of_injOn hinj, card_range]
    simp only [mem_image, mem_range, not_exists, not_and]
    exact fun i hi => hb i (by omega)
  let z := σ.cycleOf c
  have hSz : S ⊆ z.support := by
    intro s hs
    rw [Equiv.Perm.mem_support_cycleOf_iff]
    refine ⟨?_, by simpa using hcs⟩
    rcases mem_insert.1 hs with rfl | hs
    · exact Equiv.Perm.SameCycle.symm ⟨1, by simp [h2]⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hs
      exact ⟨i, by simp⟩
  have hzmem : z ∈ σ.cycleFactorsFinset :=
    Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (by simpa using hcs)
  have hdis := Equiv.Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset hzmem
  have hzc : z.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.1 hzmem).1
  have hct : σ.cycleType = (σ * z⁻¹).cycleType + {z.support.card} := by
    rw [← hzc.cycleType, ← hdis.cycleType_mul]; simp
  have hsum := σ.sum_cycleType
  have hle : Multiset.card (σ * z⁻¹).cycleType * 2 ≤ (σ * z⁻¹).cycleType.sum := by
    simpa using Multiset.card_nsmul_le_sum (s := (σ * z⁻¹).cycleType) (a := 2)
      (fun x hx => Equiv.Perm.two_le_of_mem_cycleType hx)
  have hsc : σ.support.card ≤ Fintype.card V := card_le_univ _
  have hSc := card_le_card hSz
  unfold cyc at hc
  rw [hct] at hsum hc
  simp only [Multiset.sum_add, Multiset.sum_singleton, Multiset.card_add,
    Multiset.card_singleton] at hsum hc
  have hLm : L = m := by omega
  have h0 : Multiset.card (σ * z⁻¹).cycleType = 0 := by omega
  have hz1 : σ = z := by
    have := Equiv.Perm.card_cycleType_eq_zero.1 h0
    exact mul_inv_eq_one.1 this
  have hzS : S = z.support := eq_of_subset_of_card_le hSz (by omega)
  refine ⟨hLm ▸ hL, ?_, ?_, fun i hi => hb i (by omega)⟩
  · intro i hi
    obtain ⟨p, hp⟩ : ∃ p : H.Walk c ((σ ^ i) c), p.length = i := by
      have := hwalk i 0 (by omega)
      rwa [zero_add, pow_zero, Equiv.Perm.one_apply] at this
    have hu : H.dist c ((σ ^ i) c) ≤ i := by have := H.dist_le p; omega
    obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
    obtain ⟨p', hp'⟩ := hwalk (L - i) i (by omega)
    have := H.dist_le (q.append p')
    rw [SimpleGraph.Walk.length_append, hq, hp', show i + (L - i) = L by omega, hL] at this
    omega
  · conv_lhs => rw [hz1]
    rw [← hzS, ← hLm]

end GraphExcedance
