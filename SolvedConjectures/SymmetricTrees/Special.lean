import SolvedConjectures.SymmetricTrees.Outer

/-! The two remaining labelings: a single branch, and leaf bundles of size one. -/
namespace SymmetricTrees

/-- shift the first entry -/
def bump : List ℕ → List ℕ
  | [] => []
  | j :: w => (j + 1) :: w

/-- one branch: leaf `[0,0,l]` gets `l`, vertex `[0,0]` gets the largest label. -/
def outB (s K : ℤ) (g : List ℕ → ℤ) : List ℕ → ℤ
  | [] => s + K
  | [_] => K
  | [_, 0] => s + K + 1
  | [_, 0, l] => l
  | _ :: (j + 1) :: w => K + g (j :: w)
  | _ => 0

theorem one_branch {k K : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K) :
    ∃ f, Good [1, k, K] f ∧ f [0, 0, 0] = 0 ∧ f [0, 0] = size [1, k, K] - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨g, hg, g0⟩ := root_zero [n, K]
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = ((size [n, K] : ℕ) : ℤ) := ⟨_, rfl⟩
  have es : ((size [1, n + 1, K] : ℕ) : ℤ) = s + K + 2 := by
    rw [hs]; simp only [size]; push_cast; ring
  have hs0 : 0 < s := by rw [hs]; exact_mod_cast size_pos _
  have cl : ∀ v, Valid [1, n + 1, K] v →
      (v = [] ∧ outB s K g v = s + K) ∨
      (v = [0] ∧ outB s K g v = K ∧ |outB s K g v - outB s K g v.dropLast| = s) ∨
      (v = [0, 0] ∧ outB s K g v = s + K + 1 ∧
        |outB s K g v - outB s K g v.dropLast| = s + 1) ∨
      (∃ l, l < K ∧ v = [0, 0, l] ∧ outB s K g v = l ∧
        |outB s K g v - outB s K g v.dropLast| = s + K + 1 - l) ∨
      (∃ w, Valid [n, K] w ∧ w ≠ [] ∧ v = 0 :: bump w ∧ outB s K g v = K + g w ∧
        |outB s K g v - outB s K g v.dropLast| = |g w - g w.dropLast| ∧ 1 ≤ g w ∧ g w < s ∧
        |g w - g w.dropLast| < s) := by
    have pos : ∀ w, Valid [n, K] w → w ≠ [] → 1 ≤ g w ∧ g w < s ∧ |g w - g w.dropLast| < s := by
      intro w hw hne
      have h0 := hg.lo w hw
      have h1 := hg.hi w hw
      have hd := valid_dropLast _ w hw
      have h2 := hg.lo _ hd
      have h3 := hg.hi _ hd
      rw [← hs] at h1 h3
      refine ⟨?_, h1, by rw [abs_lt]; constructor <;> omega⟩
      rcases eq_or_lt_of_le h0 with h | h
      · exact absurd (hg.inj w [] hw (valid_nil _) (by rw [g0]; exact h.symm)) hne
      · omega
    rintro (_ | ⟨i, w⟩) h
    · exact Or.inl ⟨rfl, rfl⟩
    · have : i = 0 := by have := h.1; omega
      subst this
      rcases valid2 h.2 with rfl | ⟨j, hj, rfl⟩ | ⟨j, l, hj, hl, rfl⟩
      · refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
        change |(K : ℤ) - (s + K)| = s
        rw [abs_of_nonpos (by omega)]; ring
      · rcases j with _ | j
        · refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_⟩))
          change |(s + K + 1) - (K : ℤ)| = s + 1
          rw [abs_of_nonneg (by omega)]; ring
        · have hv : Valid [n, K] [j] := ⟨by omega, trivial⟩
          refine Or.inr (Or.inr (Or.inr (Or.inr ⟨[j], hv, by simp, rfl, rfl, ?_, pos _ hv (by simp)⟩)))
          change |(K + g [j]) - (K : ℤ)| = |g [j] - g []|
          rw [g0]; congr 1; ring
      · rcases j with _ | j
        · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hl, rfl, rfl, ?_⟩)))
          change |(l : ℤ) - (s + K + 1)| = s + K + 1 - l
          rw [abs_of_nonpos (by omega)]; ring
        · have hv : Valid [n, K] [j, l] := ⟨by omega, hl, trivial⟩
          refine Or.inr (Or.inr (Or.inr (Or.inr
            ⟨[j, l], hv, by simp, rfl, rfl, ?_, pos _ hv (by simp)⟩)))
          change |(K + g [j, l]) - (K + g [j])| = |g [j, l] - g [j]|
          congr 1; ring
  refine ⟨outB s K g, ⟨?_, ?_, ?_, ?_⟩, rfl, by rw [es]; simp only [outB]; ring⟩
  · intro v hv
    rcases cl v hv with ⟨-, e⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨l, hl, -, e, -⟩ | ⟨w, -, -, -, e, -, h, -⟩ <;>
      rw [e] <;> omega
  · intro v hv; rw [es]
    rcases cl v hv with ⟨-, e⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨l, hl, -, e, -⟩ | ⟨w, -, -, -, e, -, -, h, -⟩ <;>
      rw [e] <;> omega
  · intro u v hu hv h
    rcases cl u hu with ⟨a, e⟩ | ⟨a, e, -⟩ | ⟨a, e, -⟩ | ⟨l, hl, a, e, -⟩ |
        ⟨w, hw, -, a, e, -, h1, h2, -⟩ <;>
    rcases cl v hv with ⟨a', e'⟩ | ⟨a', e', -⟩ | ⟨a', e', -⟩ | ⟨l', hl', a', e', -⟩ |
        ⟨w', hw', -, a', e', -, h1', h2', -⟩ <;>
    rw [e, e'] at h <;> first
      | (rw [a, a']; done)
      | (exfalso; omega)
      | skip
    · have : l = l' := by omega
      rw [a, a', this]
    · rw [a, a', hg.inj w w' hw hw' (by omega)]
  · intro u v hu hv nu nv h
    rcases cl u hu with ⟨a, -⟩ | ⟨a, -, e⟩ | ⟨a, -, e⟩ | ⟨l, hl, a, -, e⟩ |
        ⟨w, hw, hn, a, -, e, -, -, h1⟩
    · exact absurd a nu
    all_goals
      rcases cl v hv with ⟨a', -⟩ | ⟨a', -, e'⟩ | ⟨a', -, e'⟩ | ⟨l', hl', a', -, e'⟩ |
        ⟨w', hw', hn', a', -, e', -, -, h1'⟩
      · exact absurd a' nv
      all_goals
        rw [e, e'] at h
        first
          | (rw [a, a']; done)
          | (exfalso; omega)
          | (have : l = l' := by omega
             rw [a, a', this])
          | (rw [a, a', hg.edge w w' hw hw' hn hn' h])

/-- A permutation of `0..2n-1` whose displacements are exactly `±1, …, ±n`:
five reversed blocks. -/
def sig (n w : ℤ) : ℤ :=
  if w < n / 2 + n % 2 - 1 then 2 * (n / 2) + n % 2 - 2 - w
  else if w < n / 2 + n % 2 then 2 * n - 1 - n / 2
  else if w < 2 * (n / 2) + n % 2 then 2 * (n / 2) + n % 2 - 1 - w
  else if w < 3 * (n / 2) + n % 2 then 2 * n + 2 * (n / 2) + n % 2 - 1 - w
  else 2 * n + 2 * (n / 2) + n % 2 - 2 - w

theorem sig_bounds {n w : ℤ} (h0 : 0 ≤ w) (h1 : w < 2 * n) :
    0 ≤ sig n w ∧ sig n w < 2 * n ∧ sig n w ≠ w ∧ sig n w - w ≤ n ∧ -n ≤ sig n w - w := by
  unfold sig; split_ifs <;> omega

theorem sig_inj {n w w' : ℤ} (h0 : 0 ≤ w) (h1 : w < 2 * n) (h0' : 0 ≤ w') (h1' : w' < 2 * n)
    (h : sig n w = sig n w') : w = w' := by
  unfold sig at h; split_ifs at h <;> omega

theorem sig_disp {n w w' : ℤ} (h0 : 0 ≤ w) (h1 : w < 2 * n) (h0' : 0 ≤ w') (h1' : w' < 2 * n)
    (h : sig n w - w = sig n w' - w') : w = w' := by
  unfold sig at h; split_ifs at h <;> omega

/-- pattern for leaf bundles of size one: the root gets the second largest label. -/
def nextF (k : ℕ) : List ℕ → ℤ
  | [] => 2 * k - 1
  | [j] => if j = 0 then 0 else 2 * j - 1
  | [j, _] => 2 * k - 2 * j
  | _ => 0

theorem next_good {k : ℕ} (hk : 1 ≤ k) : Good [k, 1] (nextF k) := by
  have es : ((size [k, 1] : ℕ) : ℤ) = 1 + 2 * k := by rw [size2]; push_cast; ring
  have L1 : ∀ j, j < k → |nextF k [j] - nextF k ([j] : List ℕ).dropLast| =
      if j = 0 then 2 * (k : ℤ) - 1 else 2 * k - 2 * j := by
    intro j hj; simp only [nextF, List.dropLast_singleton]
    split_ifs <;> rw [abs_of_nonpos (by omega)] <;> omega
  have L2 : ∀ j l, |nextF k [j, l] - nextF k ([j, l] : List ℕ).dropLast| =
      if j = 0 then 2 * (k : ℤ) else |2 * (k : ℤ) + 1 - 4 * j| := by
    intro j l
    change |2 * (k : ℤ) - 2 * j - (if j = 0 then 0 else 2 * (j : ℤ) - 1)| = _
    split_ifs with h
    · subst h; rw [abs_of_nonneg (by push_cast; omega)]; push_cast; ring
    · congr 1; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases valid2 hv with rfl | ⟨j, hj, rfl⟩ | ⟨j, l, hj, hl, rfl⟩ <;> simp only [nextF] <;>
      (try split_ifs) <;> omega
  · intro v hv; rw [es]
    rcases valid2 hv with rfl | ⟨j, hj, rfl⟩ | ⟨j, l, hj, hl, rfl⟩ <;> simp only [nextF] <;>
      (try split_ifs) <;> omega
  · intro u v hu hv h
    rcases valid2 hu with rfl | ⟨j, hj, rfl⟩ | ⟨j, l, hj, hl, rfl⟩ <;>
    rcases valid2 hv with rfl | ⟨j', hj', rfl⟩ | ⟨j', l', hj', hl', rfl⟩ <;>
    simp only [nextF] at h <;> (try split_ifs at h) <;> first
      | rfl
      | (exfalso; omega)
      | (have : j = j' := by omega
         subst this; first | rfl | (have : l = l' := by omega
                                    subst this; rfl))
  · intro u v hu hv nu nv h
    rcases valid2 hu with rfl | ⟨j, hj, rfl⟩ | ⟨j, l, hj, hl, rfl⟩
    · exact absurd rfl nu
    all_goals
      rcases valid2 hv with rfl | ⟨j', hj', rfl⟩ | ⟨j', l', hj', hl', rfl⟩
      · exact absurd rfl nv
      all_goals
        simp only [L1, L2, hj, hj'] at h
        try rw [L1 j hj] at h
        try rw [L1 j' hj'] at h
        rcases abs_cases (2 * (k : ℤ) + 1 - 4 * j) with ⟨e, -⟩ | ⟨e, -⟩ <;>
        rcases abs_cases (2 * (k : ℤ) + 1 - 4 * j') with ⟨e', -⟩ | ⟨e', -⟩ <;>
        (try rw [e] at h) <;> (try rw [e'] at h) <;> split_ifs at h <;> first
          | (exfalso; omega)
          | (have : j = j' := by omega
             subst this; first | rfl | (have : l = l' := by omega
                                        subst this; rfl))

/-- label of the middle vertex number `x` -/
def mid (k x : ℕ) : ℤ := if x = 2 * k - 1 then 2 * k else x

/-- rank of the leaf at the middle vertex number `x` -/
def rk (k x : ℕ) : ℤ :=
  if x = 0 then 0 else if x = 2 * k - 1 then 2 * k + 1 else sig (k - 1) (2 * k - 2 - x) + 2

def outC (k : ℕ) (q : ℤ) : List ℕ → ℤ
  | [] => 2 * k - 1
  | [i] => if i = 0 then q - 1 else q - 2 * k
  | [i, j] => mid k (i * k + j)
  | [i, j, _] => q - rk k (i * k + j)
  | _ => 0

theorem rk_facts {k x : ℕ} (hk : 1 ≤ k) (hx : x < 2 * k) :
    0 ≤ rk k x ∧ rk k x ≤ 2 * k + 1 ∧ rk k x ≠ 1 ∧ rk k x ≠ 2 * k ∧
    ((x = 0 ∧ rk k x + mid k x = 0) ∨ (x = 2 * k - 1 ∧ rk k x + mid k x = 4 * k + 1) ∨
      (0 < x ∧ x < 2 * k - 1 ∧ rk k x + mid k x = 2 * k + (sig (k - 1) (2 * k - 2 - x) -
        (2 * k - 2 - x)) ∧ k + 1 ≤ rk k x + mid k x ∧ rk k x + mid k x ≤ 3 * k - 1 ∧
        rk k x + mid k x ≠ 2 * k)) := by
  by_cases h : x = 0
  · subst h
    have a : rk k 0 = 0 := by simp [rk]
    have b : mid k 0 = 0 := by unfold mid; rw [ite_eq_right (by omega)]; rfl
    rw [a, b]
    exact ⟨by omega, by omega, by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩
  unfold rk mid
  rw [ite_eq_right h]
  by_cases h' : x = 2 * k - 1
  · rw [ite_eq_left h', ite_eq_left h']; omega
  · rw [ite_eq_right h', ite_eq_right h']
    have := sig_bounds (n := k - 1) (w := 2 * k - 2 - x) (by omega) (by omega)
    generalize sig (k - 1) (2 * k - 2 - x) = t at *
    omega

theorem rk_inj {k x x' : ℕ} (hk : 1 ≤ k) (hx : x < 2 * k) (hx' : x' < 2 * k)
    (h : rk k x = rk k x') : x = x' := by
  unfold rk at h
  have b : ∀ y : ℕ, 0 < y → y < 2 * k - 1 → 0 ≤ sig (k - 1) (2 * k - 2 - y) ∧
      sig (k - 1) (2 * k - 2 - y) < 2 * (k - 1) := fun y _ _ =>
    let t := sig_bounds (n := k - 1) (w := 2 * k - 2 - y) (by omega) (by omega)
    ⟨t.1, t.2.1⟩
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8
  all_goals first
    | omega
    | (have := b x (by omega) (by omega); omega)
    | (have := b x' (by omega) (by omega); omega)
    | (have := sig_inj (n := k - 1) (w := 2 * k - 2 - x) (w' := 2 * k - 2 - x') (by omega)
        (by omega) (by omega) (by omega) (by omega)
       omega)

theorem rk_sum_inj {k x x' : ℕ} (hk : 1 ≤ k) (hx : x < 2 * k) (hx' : x' < 2 * k)
    (h : rk k x + mid k x = rk k x' + mid k x') : x = x' := by
  rcases (rk_facts hk hx).2.2.2.2 with ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, a2, e, b1, b2, -⟩ <;>
  rcases (rk_facts hk hx').2.2.2.2 with ⟨a', e'⟩ | ⟨a', e'⟩ | ⟨a', a2', e', b1', b2', -⟩ <;>
  first
    | omega
    | (have := sig_disp (n := k - 1) (w := 2 * k - 2 - x) (w' := 2 * k - 2 - x') (by omega)
        (by omega) (by omega) (by omega) (by omega)
       omega)

def sumC (k : ℕ) : List ℕ → ℤ
  | [i] => if i = 0 then 2 * k else 4 * k - 1
  | [i, j] => (if i = 0 then 1 else 2 * k) + mid k (i * k + j)
  | [i, j, _] => rk k (i * k + j) + mid k (i * k + j)
  | _ => 0

theorem mid_facts {k i j : ℕ} (hi : i < 2) (hj : j < k) :
    0 ≤ mid k (i * k + j) ∧ mid k (i * k + j) ≤ 2 * k ∧ mid k (i * k + j) ≠ 2 * k - 1 ∧
    (i = 0 → mid k (i * k + j) < k) ∧ (i = 1 → k ≤ mid k (i * k + j)) := by
  unfold mid
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> interval_cases i <;> split_ifs at * <;> omega

theorem mid_inj {k x x' : ℕ} (hk : 1 ≤ k) (hx : x < 2 * k) (hx' : x' < 2 * k)
    (h : mid k x = mid k x') : x = x' := by
  unfold mid at h; split_ifs at h <;> omega

theorem unit_leaf {k : ℕ} (p : ℕ) (hk : 1 ≤ k) :
    ∃ f, Good [2 + p, k, 1] f ∧ f [0, 0, 0] = size [2 + p, k, 1] - 1 := by
  have hg := next_good hk
  set m : ℤ := ((size [k, 1] : ℕ) : ℤ) with hm
  have em : m = 1 + 2 * k := by rw [hm, size2]; push_cast; ring
  obtain ⟨A, hA⟩ : ∃ A : ℤ, (p : ℤ) * m = A := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [← hA]; positivity
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = A + 4 * k + 2 := ⟨_, rfl⟩
  have cast2 : (((2 : ℕ) : ℤ) + p) * m = q := by rw [hq]; push_cast; linarith
  have len : ∀ i w, i < 2 → Valid [k, 1] w →
      |outC k q (i :: w) - outC k q (i :: w).dropLast| = q - sumC k (i :: w) ∧
      0 ≤ sumC k (i :: w) ∧ sumC k (i :: w) ≤ 4 * k + 1 := by
    intro i w hi hw
    rcases valid2 hw with rfl | ⟨j, hj, rfl⟩ | ⟨j, l, hj, hl, rfl⟩
    · simp only [outC, sumC, List.dropLast_singleton]
      split_ifs <;> rw [abs_of_nonneg (by omega)] <;> omega
    · have hx := mid_facts hi hj
      have e : [i, j].dropLast = [i] := rfl
      simp only [outC, sumC, e]
      generalize mid k (i * k + j) = y at *
      split_ifs <;> rw [abs_of_nonpos (by omega)] <;> omega
    · have hx := mid_facts hi hj
      have hr := rk_facts hk (idx_lt hi hj)
      have e : [i, j, l].dropLast = [i, j] := rfl
      simp only [outC, sumC, e]
      generalize mid k (i * k + j) = y at *
      generalize rk k (i * k + j) = z at *
      rw [abs_of_nonneg (by omega)]; omega
  have := glue (r := 2) (p := p) (c := 2 * k) (O := outC k q) hg
    (by rw [← hm, em]; simp only [outC, nextF]; ring) (by simp only [outC]; omega)
    (by simp only [outC]; omega)
    (by rw [← hm, em]; push_cast; omega)
    (by
      intro i w hi hw
      rw [← hm, cast2, hA]
      rcases valid2 hw with rfl | ⟨j, hj, rfl⟩ | ⟨j, l, hj, hl, rfl⟩
      · simp only [outC]; split_ifs <;> omega
      · have hx := mid_facts hi hj
        simp only [outC]; omega
      · have hr := rk_facts hk (idx_lt hi hj)
        simp only [outC]; omega)
    (by
      intro i w hi hw
      rcases valid2 hw with rfl | ⟨j, hj, rfl⟩ | ⟨j, l, hj, hl, rfl⟩
      · simp only [outC]; split_ifs <;> omega
      · have hx := mid_facts hi hj
        simp only [outC]; omega
      · have hr := rk_facts hk (idx_lt hi hj)
        simp only [outC]; omega)
    (by
      intro i w i' w' hi hw hi' hw' h
      rcases valid2 hw with rfl | ⟨j, hj, rfl⟩ | ⟨j, l, hj, hl, rfl⟩ <;>
      rcases valid2 hw' with rfl | ⟨j', hj', rfl⟩ | ⟨j', l', hj', hl', rfl⟩ <;>
      simp only [outC] at h
      · have : i = i' := by split_ifs at h <;> omega
        rw [this]
      · exfalso; have hx := mid_facts hi' hj'
        split_ifs at h <;> omega
      · exfalso; have hr := rk_facts hk (idx_lt hi' hj')
        split_ifs at h <;> omega
      · exfalso; have hx := mid_facts hi hj
        split_ifs at h <;> omega
      · have := idx hi hj hi' hj' (mid_inj hk (idx_lt hi hj) (idx_lt hi' hj') h)
        rw [this.1, this.2]
      · exfalso; have hx := mid_facts hi hj
        have hr := rk_facts hk (idx_lt hi' hj'); omega
      · exfalso; have hr := rk_facts hk (idx_lt hi hj)
        split_ifs at h <;> omega
      · exfalso; have hx := mid_facts hi' hj'
        have hr := rk_facts hk (idx_lt hi hj); omega
      · have := idx hi hj hi' hj' (rk_inj hk (idx_lt hi hj) (idx_lt hi' hj') (by linarith))
        have hl2 : l = l' := by omega
        rw [this.1, this.2, hl2])
    (by
      intro i w hi hw
      obtain ⟨e, -, e'⟩ := len i w hi hw
      rw [e, ← hm, hA]; omega)
    (by
      intro i w i' w' hi hw hi' hw' h
      rw [(len i w hi hw).1, (len i' w' hi' hw').1] at h
      replace h : sumC k (i :: w) = sumC k (i' :: w') := by linarith
      rcases valid2 hw with rfl | ⟨j, hj, rfl⟩ | ⟨j, l, hj, hl, rfl⟩ <;>
      rcases valid2 hw' with rfl | ⟨j', hj', rfl⟩ | ⟨j', l', hj', hl', rfl⟩ <;>
      simp only [sumC] at h
      · have : i = i' := by split_ifs at h <;> omega
        rw [this]
      · exfalso; have hx := mid_facts hi' hj'
        split_ifs at h <;> omega
      · exfalso; have hr := rk_facts hk (idx_lt hi' hj')
        split_ifs at h <;> omega
      · exfalso; have hx := mid_facts hi hj
        split_ifs at h <;> omega
      · have hx := mid_facts hi hj
        have hx' := mid_facts hi' hj'
        have := idx hi hj hi' hj' (mid_inj hk (idx_lt hi hj) (idx_lt hi' hj')
          (by split_ifs at h <;> omega))
        rw [this.1, this.2]
      · exfalso; have hx := mid_facts hi hj
        have hr := rk_facts hk (idx_lt hi' hj')
        split_ifs at h <;> omega
      · exfalso; have hr := rk_facts hk (idx_lt hi hj)
        split_ifs at h <;> omega
      · exfalso; have hx := mid_facts hi' hj'
        have hr := rk_facts hk (idx_lt hi hj)
        split_ifs at h <;> omega
      · have := idx hi hj hi' hj' (rk_sum_inj hk (idx_lt hi hj) (idx_lt hi' hj') h)
        have hl2 : l = l' := by omega
        rw [this.1, this.2, hl2])
  refine ⟨_, this, ?_⟩
  have es : ((size [2 + p, k, 1] : ℕ) : ℤ) = 1 + q := by
    have : size [2 + p, k, 1] = 1 + (2 + p) * size [k, 1] := rfl
    rw [this]; push_cast; rw [← hm, ← cast2]; push_cast; ring
  rw [es]
  simp [glued, outC, rk]

end SymmetricTrees
