import SolvedConjectures.HajosCirculants.Basic
import SolvedConjectures.HajosCirculants.Cycle
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# Hajós' cycle decomposition conjecture for circulant graphs

The theorem of Bermond, Favaron and Maheo is a hypothesis (`BermondFavaronMaheoCyclic`),
not an axiom.
-/

namespace HajosCirculant

open SimpleGraph

/-- The theorem of Bermond, Favaron and Maheo (J. Combin. Theory Ser. B 46 (1989) 142-153)
for cyclic groups: a connected 4-regular circulant graph with two jumps splits into two
Hamilton cycles. -/
def BermondFavaronMaheoCyclic : Prop :=
  ∀ (m : ℕ) [NeZero m] (s t : ZMod m),
    (circulantGraph {s, t}).Connected →
    (∀ v, ((circulantGraph {s, t}).neighborSet v).ncard = 4) →
    ∃ (a : ZMod m) (p : (circulantGraph {s, t}).Walk a a)
      (b : ZMod m) (q : (circulantGraph {s, t}).Walk b b),
      p.IsHamiltonianCycle ∧ q.IsHamiltonianCycle ∧
      (∀ e ∈ p.edges, e ∉ q.edges) ∧
      ∀ e ∈ (circulantGraph {s, t}).edgeSet, e ∈ p.edges ∨ e ∈ q.edges

/-- One jump coprime to `m`: a single cycle. -/
theorem single_coprime {m s : ℕ} (h0 : 0 < s) (h1 : 2 * s < m) (hc : Nat.Coprime s m) :
    CycleDecomposition (circ m {s}) 1 := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have hT : InRange (k + 3) {s} := by
    intro t ht; rw [Finset.mem_singleton.1 ht]; exact ⟨h0, h1⟩
  have hu : IsUnit (s : ZMod (k + 3)) := (ZMod.isUnit_iff_coprime s (k + 3)).2 hc
  let f : ZMod (k + 3) → ZMod (k + 3) := fun x => x * s
  have finj : Function.Injective f := fun x y h => hu.mul_right_cancel h
  have mulstep : ∀ x y : ZMod (k + 3), x - y = 1 → f x = f y + s := by
    intro x y h
    simp only [f]
    linear_combination (s : ZMod (k + 3)) * h
  have hadj : ∀ {x y : Fin (k + 3)}, (cycleGraph (k + 3)).Adj x y →
      (circ (k + 3) {s}).Adj (f x) (f y) := by
    intro x y h
    rw [circ_adj hT]
    refine ⟨s, Finset.mem_singleton_self s, ?_⟩
    have h' : (x : ZMod (k + 3)) - y = 1 ∨ (y : ZMod (k + 3)) - x = 1 := cycleGraph_adj.1 h
    rcases h' with h | h
    · exact Or.inl (mulstep x y h)
    · exact Or.inr (mulstep y x h)
  let g : cycleGraph (k + 3) →g circ (k + 3) {s} := ⟨f, hadj⟩
  let w := (cycleGraph.cycle k).map g
  have hw : w.IsCycle := cycleGraph.isCycle_cycle.map (f := g) finj
  have hall : ∀ e, e ∈ (circ (k + 3) {s}).edgeSet → e ∈ w.edges := by
    have step : ∀ x : ZMod (k + 3), s(x, x + s) ∈ w.edges := by
      intro x
      obtain ⟨j, rfl⟩ := (Finite.injective_iff_surjective.1 finj) x
      have hmem := cycle_edge k j
      have h2 : Sym2.map f s((j + 1 : ZMod (k + 3)), j) ∈ w.edges := by
        rw [Walk.edges_map]
        exact List.mem_map_of_mem hmem
      rw [Sym2.map_mk, Sym2.eq_swap] at h2
      have h3 : f (j + 1) = f j + s := by simp only [f]; ring
      rwa [h3] at h2
    intro e he
    induction e with
    | _ x y =>
      obtain ⟨t, ht, h⟩ := (circ_adj hT x y).1 he
      obtain rfl := Finset.mem_singleton.1 ht
      rcases h with rfl | rfl
      · rw [Sym2.eq_swap]; exact step y
      · exact step x
  refine ⟨{{e | e ∈ w.edges}}, by simp, ?_, ?_, ?_⟩
  · intro E hE
    rw [Finset.mem_singleton.1 hE]
    exact ⟨_, w, hw, rfl⟩
  · intro E hE F hF h
    rw [Finset.mem_singleton.1 hE, Finset.mem_singleton.1 hF] at h
    exact absurd rfl h
  · intro e
    simp only [Finset.mem_singleton, exists_eq_left, Set.mem_ofPred_eq]
    exact ⟨hall e, fun h => w.edges_subset_edgeSet h⟩

/-- One jump `s`: `gcd(s, n)` cycles. -/
theorem single {n s : ℕ} (h0 : 0 < s) (h1 : 2 * s < n) :
    CycleDecomposition (circ n {s}) (Nat.gcd s n) := by
  have hd : 0 < Nat.gcd s n := Nat.gcd_pos_of_pos_left _ h0
  obtain ⟨s', m, hc, hs, hn⟩ := Nat.exists_coprime s n
  generalize Nat.gcd s n = d at *
  subst hs hn
  have hs' : 0 < s' := Nat.pos_of_mul_pos_right h0
  have hm : 2 * s' < m := by
    refine lt_of_mul_lt_mul_right (a := d) ?_ (Nat.zero_le d)
    calc 2 * s' * d = 2 * (s' * d) := by ring
      _ < m * d := h1
  have : NeZero m := ⟨by omega⟩
  have hT : InRange m {s'} := by
    intro t ht; rw [Finset.mem_singleton.1 ht]; exact ⟨hs', hm⟩
  have := lift hd hT (single_coprime hs' hm hc)
  rw [Finset.image_singleton, mul_one, Nat.mul_comm d s'] at this
  rwa [Nat.mul_comm m d]

theorem pair_coprime (hBFM : BermondFavaronMaheoCyclic) {m s t : ℕ} (h0 : 0 < s) (hst : s < t)
    (h1 : 2 * t < m) (hc : Nat.gcd (Nat.gcd s t) m = 1) :
    CycleDecomposition (circ m {s, t}) 2 := by
  classical
  have : NeZero m := ⟨by omega⟩
  have hT : InRange m {s, t} := by
    intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · omega
    · rw [Finset.mem_singleton.1 hu]; omega
  have e : circ m {s, t} = circulantGraph {(s : ZMod m), (t : ZMod m)} := by
    unfold circ
    congr 1
    simp
  have adj : ∀ x y, (circ m {s, t}).Adj x y ↔
      (x = y + s ∨ y = x + s) ∨ (x = y + t ∨ y = x + t) := by
    intro x y
    rw [circ_adj hT]
    simp
  have conn : (circ m {s, t}).Connected := by
    let H : AddSubgroup (ZMod m) :=
      { carrier := {g | ∀ x, (circ m {s, t}).Reachable x (x + g)}
        zero_mem' := fun x => by rw [add_zero]
        add_mem' := fun {a b} ha hb x => by rw [← add_assoc]; exact (ha x).trans (hb _)
        neg_mem' := fun {a} ha x => by simpa using (ha (x + -a)).symm }
    have hs : (s : ZMod m) ∈ H := fun x => ((adj _ _).2 (Or.inl (Or.inr rfl))).reachable
    have ht : (t : ZMod m) ∈ H := fun x => ((adj _ _).2 (Or.inr (Or.inr rfl))).reachable
    have h1 : (1 : ZMod m) ∈ H := by
      have b1 := Nat.gcd_eq_gcd_ab s t
      have b2 := Nat.gcd_eq_gcd_ab (Nat.gcd s t) m
      rw [hc] at b2
      have c1 := congrArg (Int.cast : ℤ → ZMod m) b1
      have c2 := congrArg (Int.cast : ℤ → ZMod m) b2
      push_cast at c1 c2
      rw [ZMod.natCast_self, zero_mul, add_zero, c1] at c2
      have hg : (Nat.gcd s t : ZMod m) ∈ H := by
        rw [c1, mul_comm (s : ZMod m), mul_comm (t : ZMod m), ← zsmul_eq_mul, ← zsmul_eq_mul]
        exact H.add_mem (H.zsmul_mem hs _) (H.zsmul_mem ht _)
      rw [← c1] at c2
      rw [c2, mul_comm, ← zsmul_eq_mul]
      exact H.zsmul_mem hg _
    refine (connected_iff _).2 ⟨fun x y => ?_, ⟨0⟩⟩
    have hy : (y - x) ∈ H := by
      have := H.nsmul_mem h1 (y - x).val
      rwa [nsmul_one, ZMod.natCast_zmod_val] at this
    simpa using hy x
  have deg : ∀ v, ((circ m {s, t}).neighborSet v).ncard = 4 := by
    intro v
    have hs0 : 0 < s ∧ 2 * s < m := by omega
    have ht0 : 0 < t ∧ 2 * t < m := by omega
    have c : ∀ k : ℕ, 0 < k → k < m → (k : ZMod m) ≠ 0 := fun k => cast_ne_zero
    have a1 := c (2 * s) (by omega) (by omega)
    have a2 := c (2 * t) (by omega) (by omega)
    have a3 := c (s + t) (by omega) (by omega)
    have a4 := c (t - s) (by omega) (by omega)
    rw [Nat.cast_sub hst.le] at a4
    push_cast at a1 a2 a3
    have : (circ m {s, t}).neighborSet v =
        (({v + s, v - s, v + t, v - t} : Finset (ZMod m)) : Set (ZMod m)) := by
      ext x
      rw [mem_neighborSet, adj]
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
        eq_sub_iff_add_eq]
      constructor
      · rintro ((h | h) | (h | h)) <;> simp [h]
      · rintro (h | h | h | h) <;> simp [h]
    rw [this, Set.ncard_coe_finset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair]
    · intro h; exact a2 (by linear_combination h)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => a3 (by linear_combination -h), fun h => a4 (by linear_combination h)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => a1 (by linear_combination h), fun h => a4 (by linear_combination -h),
        fun h => a3 (by linear_combination h)⟩
  rw [e] at conn deg ⊢
  obtain ⟨a, p, b, q, hp, hq, hd, hc⟩ := hBFM m s t conn deg
  refine ⟨{{e | e ∈ p.edges}, {e | e ∈ q.edges}}, Finset.card_le_two, ?_, ?_, ?_⟩
  · intro E hE
    rcases Finset.mem_insert.1 hE with rfl | hE
    · exact ⟨a, p, hp.isCycle, rfl⟩
    · rw [Finset.mem_singleton.1 hE]; exact ⟨b, q, hq.isCycle, rfl⟩
  · have hpq : Disjoint {e | e ∈ p.edges} {e | e ∈ q.edges} := Set.disjoint_left.2 hd
    intro E hE F hF hEF
    rcases Finset.mem_insert.1 hE with rfl | hE <;> rcases Finset.mem_insert.1 hF with rfl | hF
    · exact absurd rfl hEF
    · rw [Finset.mem_singleton.1 hF]; exact hpq
    · rw [Finset.mem_singleton.1 hE]; exact hpq.symm
    · rw [Finset.mem_singleton.1 hE, Finset.mem_singleton.1 hF] at hEF; exact absurd rfl hEF
  · intro e
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      Set.mem_ofPred_eq]
    exact ⟨hc e, fun h => h.elim
      (fun h => p.edges_subset_edgeSet h) (fun h => q.edges_subset_edgeSet h)⟩

/-- Two jumps `s < t`: `2 gcd(s, t, n)` cycles. -/
theorem pair (hBFM : BermondFavaronMaheoCyclic) {n s t : ℕ} (h0 : 0 < s) (hst : s < t)
    (h1 : 2 * t < n) :
    CycleDecomposition (circ n {s, t}) (Nat.gcd (Nat.gcd s t) n * 2) := by
  have hd : 0 < Nat.gcd (Nat.gcd s t) n :=
    Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ h0)
  obtain ⟨s', hs⟩ := (Nat.gcd_dvd_left (Nat.gcd s t) n).trans (Nat.gcd_dvd_left s t)
  obtain ⟨t', ht⟩ := (Nat.gcd_dvd_left (Nat.gcd s t) n).trans (Nat.gcd_dvd_right s t)
  obtain ⟨m, hm⟩ := Nat.gcd_dvd_right (Nat.gcd s t) n
  have hg : Nat.gcd (Nat.gcd s' t') m = 1 := by
    have : Nat.gcd (Nat.gcd s t) n * Nat.gcd (Nat.gcd s' t') m = Nat.gcd (Nat.gcd s t) n * 1 := by
      rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← hs, ← ht, ← hm, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hd this
  generalize Nat.gcd (Nat.gcd s t) n = d at *
  subst hs ht hm
  have a0 : 0 < s' := Nat.pos_of_mul_pos_left h0
  have a1 : s' < t' := lt_of_mul_lt_mul_left hst (Nat.zero_le d)
  have a2 : 2 * t' < m := by
    refine lt_of_mul_lt_mul_left (a := d) ?_ (Nat.zero_le d)
    calc d * (2 * t') = 2 * (d * t') := by ring
      _ < d * m := h1
  have : NeZero m := ⟨by omega⟩
  have hT : InRange m {s', t'} := by
    intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · omega
    · rw [Finset.mem_singleton.1 hu]; omega
  have := lift hd hT (pair_coprime hBFM a0 a1 a2 hg)
  rwa [Finset.image_insert, Finset.image_singleton] at this

/-- The induction: with largest jump `s`, the costs with and without `s` sum to at most `2s - 1`. -/
theorem two_costs (hBFM : BermondFavaronMaheoCyclic) {n : ℕ} (T : Finset ℕ) :
    InRange n T → T = ∅ ∨ ∃ s ∈ T, (∀ t ∈ T, t ≤ s) ∧ ∃ a b,
      CycleDecomposition (circ n T) a ∧ CycleDecomposition (circ n (T.erase s)) b ∧
      a + b + 1 ≤ 2 * s := by
  have hempty : CycleDecomposition (circ n ∅) 0 := by
    have : circ n ∅ = ⊥ := by
      ext x y; rw [circ_adj (by intro t ht; simp at ht)]; simp
    rw [this]; exact cycleDecomposition_bot
  induction T using Finset.induction_on_max with
  | empty => exact fun _ => Or.inl rfl
  | insert r T hmax ih =>
    intro hT
    right
    have hr := hT r (Finset.mem_insert_self _ _)
    have hrT : r ∉ T := fun h => lt_irrefl _ (hmax r h)
    refine ⟨r, Finset.mem_insert_self _ _, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht
      exacts [le_rfl, (hmax t ht).le]
    rw [Finset.erase_insert hrT]
    have hT' : InRange n T := fun t ht => hT t (Finset.mem_insert_of_mem ht)
    rcases ih hT' with rfl | ⟨s, hs, -, a, b, ha, hb, hab⟩
    · refine ⟨_, 0, single hr.1 hr.2, hempty, ?_⟩
      have := Nat.le_of_dvd hr.1 (Nat.gcd_dvd_left r n)
      omega
    · have hsr := hmax s hs
      have hs0 := hT' s hs
      have hset : insert r T = T.erase s ∪ {s, r} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
        by_cases hx : x = s
        · subst hx; simp [hs]
        · simp [hx, or_comm]
      have hdis : Disjoint (T.erase s) {s, r} := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        rcases Finset.mem_insert.1 hx' with rfl | hx'
        · simp at hx
        · rw [Finset.mem_singleton.1 hx'] at hx
          exact hrT (Finset.mem_of_mem_erase hx)
      refine ⟨b + Nat.gcd (Nat.gcd s r) n * 2, a, ?_, ha, ?_⟩
      · rw [hset]
        refine circ_union (fun t ht => hT' t (Finset.mem_of_mem_erase ht)) ?_ hdis hb
          (pair hBFM hs0.1 hsr hr.2)
        intro t ht
        rcases Finset.mem_insert.1 ht with rfl | ht
        · exact hs0
        · rw [Finset.mem_singleton.1 ht]; exact hr
      · have hg : Nat.gcd (Nat.gcd s r) n ≤ r - s := by
          refine Nat.le_of_dvd (by omega) ?_
          have h1 := (Nat.gcd_dvd_left (Nat.gcd s r) n).trans (Nat.gcd_dvd_left s r)
          have h2 := (Nat.gcd_dvd_left (Nat.gcd s r) n).trans (Nat.gcd_dvd_right s r)
          exact Nat.dvd_sub h2 h1
        omega

/-- The bound for jumps strictly between `0` and `n / 2`. -/
theorem circ_bound (hBFM : BermondFavaronMaheoCyclic) {n : ℕ} {T : Finset ℕ} (hT : InRange n T) :
    CycleDecomposition (circ n T) ((n - 1) / 2) := by
  rcases two_costs hBFM T hT with rfl | ⟨s, hs, -, a, b, ha, hb, hab⟩
  · have : circ n ∅ = ⊥ := by
      ext x y; rw [circ_adj hT]; simp
    rw [this]; exact cycleDecomposition_bot.mono (Nat.zero_le _)
  · have hs0 := hT s hs
    have hsing := single hs0.1 hs0.2
    have hu := circ_union (fun t ht => hT t (Finset.mem_of_mem_erase ht))
      (fun t ht => by rw [Finset.mem_singleton.1 ht]; exact hs0)
      (by simp : Disjoint (T.erase s) {s}) hb hsing
    have he : T.erase s ∪ {s} = T := by
      ext x
      by_cases hx : x = s
      · subst hx; simp [hs]
      · simp [hx]
    rw [he] at hu
    have hg : Nat.gcd s n ≤ n - 2 * s := by
      refine Nat.le_of_dvd (by omega) ?_
      exact Nat.dvd_sub (Nat.gcd_dvd_right s n) ((Nat.gcd_dvd_left s n).mul_left 2)
    rcases le_total a (b + Nat.gcd s n) with h | h
    · exact ha.mono (by omega)
    · exact hu.mono (by omega)

/-- **Hajós' conjecture for circulant graphs** (given Bermond-Favaron-Maheo): if every degree of a
circulant graph on `n` vertices is even, its edges split into at most `(n - 1) / 2` cycles. -/
theorem hajos_circulant (hBFM : BermondFavaronMaheoCyclic) (n : ℕ) [NeZero n] (S : Set (ZMod n))
    (heven : ∀ v, Even ((circulantGraph S).neighborSet v).ncard) :
    CycleDecomposition (circulantGraph S) ((n - 1) / 2) := by
  classical
  let N : Finset (ZMod n) := Finset.univ.filter fun g => g ≠ 0 ∧ (g ∈ S ∨ -g ∈ S)
  have hN : ((circulantGraph S).neighborSet 0) = (N : Set (ZMod n)) := by
    ext g
    simp only [mem_neighborSet, circulantGraph_adj, zero_sub, sub_zero, N, Finset.coe_filter,
      Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [or_comm, ne_comm]
  have hNeven : Even N.card := by
    have := heven 0
    rwa [hN, Set.ncard_coe_finset] at this
  have hneg : ∀ g ∈ N, -g ∈ N := by
    intro g hg
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg, ne_eq, neg_eq_zero] at hg ⊢
    exact ⟨hg.1, hg.2.symm⟩
  -- no involution among the jumps
  have hhalf : ∀ h ∈ N, 2 * h.val ≠ n := by
    intro h hh hv
    have huniq : ∀ g ∈ N.erase h, -g ≠ g := by
      intro g hg hgg
      have hg0 : g ≠ 0 := by
        have := Finset.mem_of_mem_erase hg
        simp only [N, Finset.mem_filter] at this
        exact this.2.1
      have h2 : ((2 * g.val : ℕ) : ZMod n) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        linear_combination -hgg
      rw [ZMod.natCast_eq_zero_iff] at h2
      have hlt := ZMod.val_lt g
      have hpos : 0 < g.val := Nat.pos_of_ne_zero (by rwa [Ne, ZMod.val_eq_zero])
      obtain ⟨c, hc⟩ := h2
      have : c = 1 := by
        rcases c with _ | _ | c
        · omega
        · rfl
        · have := Nat.mul_le_mul_left n (show 2 ≤ c + 1 + 1 by omega)
          omega
      subst this
      exact (Finset.ne_of_mem_erase hg) (ZMod.val_injective n (by omega))
    have hhneg : -h = h := by
      have : ((2 * h.val : ℕ) : ZMod n) = 0 := by rw [hv, ZMod.natCast_self]
      push_cast at this
      rw [ZMod.natCast_zmod_val] at this
      linear_combination -this
    have hsum : ∑ _g ∈ N.erase h, (1 : ZMod 2) = 0 := by
      refine Finset.sum_involution (fun g _ => -g) (fun _ _ => by decide)
        (fun g hg _ => huniq g hg) (fun g hg => ?_) (fun g _ => neg_neg g)
      refine Finset.mem_erase.2 ⟨fun e => ?_, hneg g (Finset.mem_of_mem_erase hg)⟩
      exact Finset.ne_of_mem_erase hg (by rw [← neg_neg g, e, hhneg])
    rw [Finset.sum_const, nsmul_one, ZMod.natCast_eq_zero_iff, Finset.card_erase_of_mem hh] at hsum
    have := Finset.card_pos.2 ⟨h, hh⟩
    obtain ⟨c, hc⟩ := hNeven
    omega
  let T : Finset ℕ := (Finset.range n).filter fun t => 0 < t ∧ 2 * t < n ∧ (t : ZMod n) ∈ N
  have hT : InRange n T := by
    intro t ht
    have := (Finset.mem_filter.1 ht).2
    exact ⟨this.1, this.2.1⟩
  have hfind : ∀ g ∈ N, ∃ t ∈ T, g = t ∨ -g = t := by
    intro g hg
    have hlt := ZMod.val_lt g
    have hg0 : g ≠ 0 := by
      simp only [N, Finset.mem_filter] at hg
      exact hg.2.1
    have hpos : 0 < g.val := Nat.pos_of_ne_zero (by rwa [Ne, ZMod.val_eq_zero])
    have hh := hhalf g hg
    rcases lt_or_gt_of_ne hh with h | h
    · refine ⟨g.val, Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, hpos, h, ?_⟩, Or.inl ?_⟩
      · rwa [ZMod.natCast_zmod_val]
      · rw [ZMod.natCast_zmod_val]
    · have e : ((n - g.val : ℕ) : ZMod n) = -g := by
        rw [Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
      refine ⟨n - g.val, Finset.mem_filter.2
        ⟨Finset.mem_range.2 (by omega), by omega, by omega, ?_⟩, Or.inr e.symm⟩
      rw [e]; exact hneg g hg
  have hG : circulantGraph S = circ n T := by
    ext x y
    rw [circ_adj hT]
    have h1 : (circulantGraph S).Adj x y ↔ x - y ∈ N := by
      simp only [circulantGraph_adj, N, Finset.mem_filter, Finset.mem_univ, true_and, neg_sub,
        ne_eq, sub_eq_zero]
    rw [h1]
    constructor
    · intro h
      obtain ⟨t, ht, h | h⟩ := hfind _ h
      · exact ⟨t, ht, Or.inl (by linear_combination h)⟩
      · exact ⟨t, ht, Or.inr (by linear_combination h)⟩
    · rintro ⟨t, ht, h⟩
      have hm := (Finset.mem_filter.1 ht).2.2.2
      rcases h with rfl | rfl
      · simpa using hm
      · simpa using hneg _ hm
  rw [hG]
  exact circ_bound hBFM hT

end HajosCirculant
