import SolvedConjectures.SymmetricTrees.Glue
import Mathlib.Tactic.IntervalCases

/-! The explicit labelings of the outer two branches. -/
namespace SymmetricTrees

/-- complement -/
theorem Good.compl {ks f} (h : Good ks f) : Good ks (fun v => size ks - 1 - f v) := by
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun u v hu hv e => ?_, fun u v hu hv nu nv e => ?_⟩
  · have := h.hi v hv; omega
  · have := h.lo v hv; omega
  · exact h.inj u v hu hv (by omega)
  · refine h.edge u v hu hv nu nv ?_
    rw [abs_sub_comm (f u), abs_sub_comm (f v)]
    convert e using 2 <;> ring

/-- One vertex. -/
theorem good_nil : Good [] (fun _ => 0) := by
  have e : ∀ v, Valid [] v → v = [] := by rintro (_ | ⟨i, w⟩) h; · rfl
                                          · exact h.elim
  refine ⟨fun _ _ => le_rfl, fun _ _ => by simp [size], fun u v hu hv _ => ?_,
    fun u v hu hv nu _ _ => absurd (e u hu) nu⟩
  rw [e u hu, e v hv]

/-- Every rooted symmetric tree has a graceful labeling with zero at the root
(known since Bermond and Sotteau 1976). -/
theorem root_zero : ∀ ks : List ℕ, ∃ f, Good ks f ∧ f [] = 0
  | [] => ⟨_, good_nil, rfl⟩
  | k :: ks => by
    obtain ⟨g, hg, g0⟩ := root_zero ks
    have hg' := hg.compl
    have := glue (r := 0) (p := k) (c := 0) (O := fun _ => 0) hg'
      (by simp only [g0]; ring) le_rfl le_rfl (by simp)
      (by intro i w h; exact absurd h (Nat.not_lt_zero i))
      (by intro i w h; exact absurd h (Nat.not_lt_zero i))
      (by intro i w _ _ h; exact absurd h (Nat.not_lt_zero i))
      (by intro i w h; exact absurd h (Nat.not_lt_zero i))
      (by intro i w _ _ h; exact absurd h (Nat.not_lt_zero i))
    rw [Nat.zero_add] at this
    exact ⟨_, this, rfl⟩

theorem size2 (b K : ℕ) : ((size [b, K] : ℕ) : ℤ) = 1 + b * (K + 1) := by
  simp only [size]; push_cast; ring

/-- The rank (distance from the largest label) of leaf `l` at the middle vertex `x`. -/
def rank (k K : ℕ) (x l : ℕ) : ℤ :=
  if x = 0 ∧ 0 < l then l - 1
  else if x % 2 = 0 then K - 1 + (if 0 < l then 1 else 0) + l * (2 * k - 1) + k - x / 2
  else K - 1 + l * (2 * k - 1) + (4 * k + 1 - x) / 2

/-- first outer labeling: the root sits exactly at the cut `2k`. -/
def outA (k K : ℕ) (q : ℤ) : List ℕ → ℤ
  | [] => 2 * k
  | [i] => if i = 0 then q - (K - 1) else q - (2 * k * K + 1)
  | [i, j] => i * k + j
  | [i, j, l] => q - rank k K (i * k + j) l
  | _ => 0

/-- facts about the products `l*(2k-1)` that make everything else linear. -/
theorem prods {k K l l' : ℕ} (hk : 1 ≤ k) (hl : l < K) (hl' : l' < K) :
    ∃ P P' N : ℤ, (l : ℤ) * (2 * k - 1) = P ∧ (l' : ℤ) * (2 * k - 1) = P' ∧ 2 * (k : ℤ) * K = N ∧
      0 ≤ P ∧ 0 ≤ P' ∧ P ≤ N - 2 * k - K + 1 ∧ P' ≤ N - 2 * k - K + 1 ∧
      (l = 0 → P = 0) ∧ (l' = 0 → P' = 0) ∧ (0 < l → 2 * k - 1 ≤ P) ∧ (0 < l' → 2 * k - 1 ≤ P') ∧
      (l = l' → P = P') ∧ (l < l' → P + (2 * k - 1) ≤ P') ∧ (l' < l → P' + (2 * k - 1) ≤ P) := by
  have hk' : (0 : ℤ) ≤ 2 * k - 1 := by omega
  refine ⟨_, _, _, rfl, rfl, rfl, by positivity, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (l : ℤ) ≤ K - 1 := by omega
    nlinarith
  · have : (l' : ℤ) ≤ K - 1 := by omega
    nlinarith
  · rintro rfl; simp
  · rintro rfl; simp
  · intro h; have : (1 : ℤ) ≤ l := by omega
    nlinarith
  · intro h; have : (1 : ℤ) ≤ l' := by omega
    nlinarith
  · rintro rfl; rfl
  · intro h; have : (l : ℤ) + 1 ≤ l' := by omega
    nlinarith
  · intro h; have : (l' : ℤ) + 1 ≤ l := by omega
    nlinarith

theorem rank_bounds {k K x l : ℕ} (hk : 1 ≤ k) (hl : l < K) (hx : x < 2 * k) :
    0 ≤ rank k K x l ∧ rank k K x l ≤ 2 * k * K ∧ rank k K x l ≠ K - 1 ∧
    0 ≤ rank k K x l + x ∧ rank k K x l + x ≤ 2 * k * K + k ∧
    ¬ (K - 1 ≤ rank k K x l + x ∧ rank k K x l + x < K - 1 + k) ∧
    rank k K x l + x ≠ K - 1 + 2 * k := by
  obtain ⟨P, -, N, e, -, eN, h1, -, h2, -, h3, -, h4, -⟩ := prods hk hl hl
  unfold rank; rw [e, eN]
  split_ifs <;> omega

theorem rank_inj {k K x l x' l' : ℕ} (hk : 1 ≤ k) (hl : l < K) (hx : x < 2 * k)
    (hl' : l' < K) (hx' : x' < 2 * k) (h : rank k K x l = rank k K x' l') : x = x' ∧ l = l' := by
  obtain ⟨P, P', N, e, e', eN, h1, h1', h2, h2', h3, h3', h4, h4', h5, h6, h7⟩ := prods hk hl hl'
  unfold rank at h; rw [e, e'] at h
  rcases lt_trichotomy l l' with c | c | c
  · have := h6 c; split_ifs at h <;> omega
  · have := h5 c; split_ifs at h <;> omega
  · have := h7 c; split_ifs at h <;> omega

theorem sum_inj {k K x l x' l' : ℕ} (hk : 1 ≤ k) (hl : l < K) (hx : x < 2 * k)
    (hl' : l' < K) (hx' : x' < 2 * k) (h : rank k K x l + x = rank k K x' l' + x') :
    x = x' ∧ l = l' := by
  obtain ⟨P, P', N, e, e', eN, h1, h1', h2, h2', h3, h3', h4, h4', h5, h6, h7⟩ := prods hk hl hl'
  unfold rank at h; rw [e, e'] at h
  rcases lt_trichotomy l l' with c | c | c
  · have := h6 c; split_ifs at h <;> omega
  · have := h5 c; split_ifs at h <;> omega
  · have := h7 c; split_ifs at h <;> omega

theorem valid2 {k K : ℕ} : ∀ {w}, Valid [k, K] w →
    w = [] ∨ (∃ j, j < k ∧ w = [j]) ∨ ∃ j l, j < k ∧ l < K ∧ w = [j, l]
  | [], _ => Or.inl rfl
  | [j], h => Or.inr (Or.inl ⟨j, h.1, rfl⟩)
  | [j, l], h => Or.inr (Or.inr ⟨j, l, h.1, h.2.1, rfl⟩)
  | _ :: _ :: _ :: _, h => h.2.2.elim

/-- the edge above a vertex of the outer part has length `q - sumA`. -/
def sumA (k K : ℕ) : List ℕ → ℤ
  | [i] => (if i = 0 then (K : ℤ) - 1 else 2 * k * K + 1) + 2 * k
  | [i, j] => (if i = 0 then (K : ℤ) - 1 else 2 * k * K + 1) + (i * k + j : ℕ)
  | [i, j, l] => rank k K (i * k + j) l + (i * k + j : ℕ)
  | _ => 0

theorem idx {k i j i' j' : ℕ} (hi : i < 2) (hj : j < k) (hi' : i' < 2) (hj' : j' < k)
    (h : i * k + j = i' * k + j') : i = i' ∧ j = j' := by
  interval_cases i <;> interval_cases i' <;> omega

theorem idx_lt {k i j : ℕ} (hi : i < 2) (hj : j < k) : i * k + j < 2 * k := by
  interval_cases i <;> omega

theorem main_labeling {k K : ℕ} (p : ℕ) (hk : 1 ≤ k) (hK : 1 ≤ K) :
    ∃ f, Good [2 + p, k, K] f ∧ f [0, 0] = 0 ∧
      (2 ≤ K → f [0, 0, 1] = size [2 + p, k, K] - 1) := by
  obtain ⟨g0, hg0, g0z⟩ := root_zero [k, K]
  have hg := hg0.compl
  set m : ℤ := ((size [k, K] : ℕ) : ℤ) with hm
  have em : m = 1 + k * K + k := by rw [hm, size2]; ring
  obtain ⟨N, hN⟩ : ∃ N : ℤ, 2 * (k : ℤ) * K = N := ⟨_, rfl⟩
  have hNK : 2 * (K : ℤ) ≤ N := by
    have : (1 : ℤ) ≤ k := by omega
    nlinarith
  have hNk : 2 * (k : ℤ) ≤ N := by
    have : (1 : ℤ) ≤ K := by omega
    nlinarith
  have e2m : 2 * m = N + 2 * k + 2 := by rw [em]; linarith
  obtain ⟨A, hA⟩ : ∃ A : ℤ, (p : ℤ) * m = A := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [← hA]; positivity
  set q : ℤ := A + N + 2 * k + 2 with hq
  have cast2 : (((2 : ℕ) : ℤ) + p) * m = q := by rw [hq]; push_cast; linarith
  -- lengths
  have len : ∀ i w, i < 2 → Valid [k, K] w →
      |outA k K q (i :: w) - outA k K q (i :: w).dropLast| = q - sumA k K (i :: w) ∧
      0 ≤ sumA k K (i :: w) ∧ sumA k K (i :: w) ≤ N + 2 * k + 1 := by
    intro i w hi hw
    rcases valid2 hw with rfl | ⟨j, hj, rfl⟩ | ⟨j, l, hj, hl, rfl⟩
    · simp only [outA, sumA, List.dropLast_singleton, hN]
      split_ifs
      · rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega
    · have hx := idx_lt hi hj
      have e : [i, j].dropLast = [i] := rfl
      simp only [outA, sumA, e, hN]
      have ex : (i : ℤ) * k + j = ((i * k + j : ℕ) : ℤ) := by push_cast; ring
      rw [ex]
      generalize i * k + j = x at *
      split_ifs
      · rw [abs_of_nonpos (by omega)]; omega
      · rw [abs_of_nonpos (by omega)]; omega
    · have hx := idx_lt hi hj
      have e : [i, j, l].dropLast = [i, j] := rfl
      simp only [outA, sumA, e]
      have ex : (i : ℤ) * k + j = ((i * k + j : ℕ) : ℤ) := by push_cast; ring
      rw [ex]
      generalize i * k + j = x at *
      obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := rank_bounds hk hl hx
      rw [hN] at r2 r5
      rw [abs_of_nonneg (by omega)]; omega
  have := glue (r := 2) (p := p) (c := 2 * k) (O := outA k K q) hg
    (by simp only [outA, g0z]; ring) (by simp only [outA]; positivity) (by simp only [outA]; rfl)
    (by rw [← hm]; push_cast; rw [e2m]; omega)
    (by
      intro i w hi hw
      rw [← hm, cast2, hA]
      rcases valid2 hw with rfl | ⟨j, hj, rfl⟩ | ⟨j, l, hj, hl, rfl⟩
      · simp only [outA, hN]; split_ifs <;> omega
      · have hx := idx_lt hi hj
        simp only [outA]
        have ex : (i : ℤ) * k + j = ((i * k + j : ℕ) : ℤ) := by push_cast; ring
        rw [ex]; omega
      · have hx := idx_lt hi hj
        simp only [outA]
        obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := rank_bounds hk hl hx
        rw [hN] at r2 r5
        omega)
    (by
      intro i w hi hw
      rcases valid2 hw with rfl | ⟨j, hj, rfl⟩ | ⟨j, l, hj, hl, rfl⟩
      · simp only [outA, hN]; split_ifs <;> omega
      · have hx := idx_lt hi hj
        simp only [outA]
        have ex : (i : ℤ) * k + j = ((i * k + j : ℕ) : ℤ) := by push_cast; ring
        rw [ex]; omega
      · have hx := idx_lt hi hj
        simp only [outA]
        obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := rank_bounds hk hl hx
        rw [hN] at r2 r5
        omega)
    (by
      intro i w i' w' hi hw hi' hw' h
      rcases valid2 hw with rfl | ⟨j, hj, rfl⟩ | ⟨j, l, hj, hl, rfl⟩ <;>
      rcases valid2 hw' with rfl | ⟨j', hj', rfl⟩ | ⟨j', l', hj', hl', rfl⟩ <;>
      simp only [outA, hN] at h
      · have : i = i' := by split_ifs at h <;> omega
        rw [this]
      · exfalso
        have hx := idx_lt hi' hj'
        have ex : (i' : ℤ) * k + j' = ((i' * k + j' : ℕ) : ℤ) := by push_cast; ring
        rw [ex] at h; split_ifs at h <;> omega
      · exfalso
        obtain ⟨r1, r2, r3, -⟩ := rank_bounds hk hl' (idx_lt hi' hj')
        rw [hN] at r2
        split_ifs at h <;> omega
      · exfalso
        have hx := idx_lt hi hj
        have ex : (i : ℤ) * k + j = ((i * k + j : ℕ) : ℤ) := by push_cast; ring
        rw [ex] at h; split_ifs at h <;> omega
      · have := idx hi hj hi' hj' (by exact_mod_cast h)
        rw [this.1, this.2]
      · exfalso
        have hx := idx_lt hi hj
        have ex : (i : ℤ) * k + j = ((i * k + j : ℕ) : ℤ) := by push_cast; ring
        obtain ⟨r1, r2, r3, -⟩ := rank_bounds hk hl' (idx_lt hi' hj')
        rw [hN] at r2; rw [ex] at h; omega
      · exfalso
        obtain ⟨r1, r2, r3, -⟩ := rank_bounds hk hl (idx_lt hi hj)
        rw [hN] at r2
        split_ifs at h <;> omega
      · exfalso
        have hx := idx_lt hi' hj'
        have ex : (i' : ℤ) * k + j' = ((i' * k + j' : ℕ) : ℤ) := by push_cast; ring
        obtain ⟨r1, r2, r3, -⟩ := rank_bounds hk hl (idx_lt hi hj)
        rw [hN] at r2; rw [ex] at h; omega
      · obtain ⟨h1, h2⟩ := rank_inj hk hl (idx_lt hi hj) hl' (idx_lt hi' hj') (by linarith)
        have := idx hi hj hi' hj' h1
        rw [this.1, this.2, h2])
    (by
      intro i w hi hw
      obtain ⟨e, -, e'⟩ := len i w hi hw
      rw [e, ← hm, hA]; omega)
    (by
      intro i w i' w' hi hw hi' hw' h
      rw [(len i w hi hw).1, (len i' w' hi' hw').1] at h
      replace h : sumA k K (i :: w) = sumA k K (i' :: w') := by linarith
      rcases valid2 hw with rfl | ⟨j, hj, rfl⟩ | ⟨j, l, hj, hl, rfl⟩ <;>
      rcases valid2 hw' with rfl | ⟨j', hj', rfl⟩ | ⟨j', l', hj', hl', rfl⟩ <;>
      simp only [sumA, hN] at h
      · have : i = i' := by split_ifs at h <;> omega
        rw [this]
      · exfalso
        interval_cases i' <;> simp at h <;> split_ifs at h <;> omega
      · exfalso
        obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := rank_bounds hk hl' (idx_lt hi' hj')
        rw [hN] at r2 r5
        split_ifs at h <;> omega
      · exfalso
        interval_cases i <;> simp at h <;> split_ifs at h <;> omega
      · interval_cases i <;> interval_cases i' <;> simp at h ⊢ <;> omega
      · exfalso
        obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := rank_bounds hk hl' (idx_lt hi' hj')
        rw [hN] at r2 r5
        generalize i' * k + j' = x' at *
        interval_cases i <;> simp at h <;> omega
      · exfalso
        obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := rank_bounds hk hl (idx_lt hi hj)
        rw [hN] at r2 r5
        split_ifs at h <;> omega
      · exfalso
        obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := rank_bounds hk hl (idx_lt hi hj)
        rw [hN] at r2 r5
        generalize i * k + j = x' at *
        interval_cases i' <;> simp at h <;> omega
      · obtain ⟨h1, h2⟩ := sum_inj hk hl (idx_lt hi hj) hl' (idx_lt hi' hj') h
        have := idx hi hj hi' hj' h1
        rw [this.1, this.2, h2])
  refine ⟨_, this, by simp [glued, outA], fun h => ?_⟩
  have es : ((size [2 + p, k, K] : ℕ) : ℤ) = 1 + q := by
    have : size [2 + p, k, K] = 1 + (2 + p) * size [k, K] := rfl
    rw [this]; push_cast; rw [← hm, ← cast2]; push_cast; ring
  rw [es]
  simp [glued, outA, rank]

end SymmetricTrees
