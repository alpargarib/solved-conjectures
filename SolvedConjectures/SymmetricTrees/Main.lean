import SolvedConjectures.SymmetricTrees.Broom
import SolvedConjectures.SymmetricTrees.Special
import Mathlib.Data.Int.Interval

/-! The two theorems. -/
namespace SymmetricTrees

/-- in coordinates again -/
theorem Graceful.good {ks : List ℕ} {F : {v : List ℕ // Valid ks v} → ℕ}
    (h : Graceful (tree ks) F) : ∃ f, Good ks f ∧ ∀ v (hv : Valid ks v), f v = F ⟨v, hv⟩ := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  have hc := edge_card ks
  let f : List ℕ → ℤ := fun v => if hv : Valid ks v then F ⟨v, hv⟩ else 0
  have e : ∀ v (hv : Valid ks v), f v = F ⟨v, hv⟩ := fun v hv => dif_pos hv
  refine ⟨f, ⟨fun v hv => ?_, fun v hv => ?_, fun u v hu hv k => ?_,
    fun u v hu hv nu nv k => ?_⟩, e⟩
  · rw [e v hv]; exact Int.natCast_nonneg _
  · rw [e v hv]; have := h2 ⟨v, hv⟩; omega
  · rw [e u hu, e v hv] at k
    exact congrArg Subtype.val (h1 (by exact_mod_cast k))
  · rw [e u hu, e v hv, e _ (valid_dropLast _ _ hu), e _ (valid_dropLast _ _ hv)] at k
    have := h3 _ _ _ _ (adj_par ⟨u, hu⟩ nu).symm (adj_par ⟨v, hv⟩ nv).symm k
    rcases Sym2.eq_iff.1 this with ⟨a, -⟩ | ⟨a, b⟩
    · exact congrArg Subtype.val a
    · exfalso
      have a := congrArg (fun x => x.1.length) a
      have b := congrArg (fun x => x.1.length) b
      have := List.length_pos_iff.2 nu
      have := List.length_pos_iff.2 nv
      simp [par] at a b; omega

/-- every number below `size ks` is a label -/
theorem Good.label {ks f} (h : Good ks f) {x : ℤ} (h0 : 0 ≤ x) (h1 : x < size ks) :
    ∃ v, Valid ks v ∧ f v = x := by
  obtain ⟨hf, hc⟩ := finite_card ks
  have e : (fun v : {v : List ℕ // Valid ks v} => f v.1) '' Set.univ = Set.Ico 0 (size ks : ℤ) := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro _ ⟨v, -, rfl⟩; exact ⟨h.lo _ v.2, h.hi _ v.2⟩
    · rw [Set.ncard_image_of_injective _ fun u v k => Subtype.ext (h.inj _ _ u.2 v.2 k),
        Set.ncard_univ, hc, ← Finset.coe_Ico, Set.ncard_coe_finset, Int.card_Ico]
      omega
  obtain ⟨v, -, hv⟩ := e.symm.subset ⟨h0, h1⟩
  exact ⟨v.1, v.2, hv⟩

/-- every number from `1` to `size ks - 1` is a length -/
theorem Good.length {ks f} (h : Good ks f) {x : ℤ} (h0 : 1 ≤ x) (h1 : x < size ks) :
    ∃ v, Valid ks v ∧ v ≠ [] ∧ |f v - f v.dropLast| = x := by
  obtain ⟨hf, hc⟩ := finite_card ks
  have hn : {v : {v : List ℕ // Valid ks v} | v.1 ≠ []}.ncard + 1 = size ks := by
    have : {v : {v : List ℕ // Valid ks v} | v.1 ≠ []} = {⟨[], valid_nil ks⟩}ᶜ := by
      ext v; simp [Subtype.ext_iff]
    rw [this, ← hc, add_comm, ← Set.ncard_add_ncard_compl {⟨[], valid_nil ks⟩}, Set.ncard_singleton]
  have e : (fun v : {v : List ℕ // Valid ks v} => |f v.1 - f v.1.dropLast|) ''
      {v | v.1 ≠ []} = Set.Ico 1 (size ks : ℤ) := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro _ ⟨v, hv, rfl⟩
      have hd := valid_dropLast ks _ v.2
      have := h.lo _ v.2; have := h.hi _ v.2; have := h.lo _ hd; have := h.hi _ hd
      have ne : f v.1 - f v.1.dropLast ≠ 0 := fun k =>
        dropLast_ne hv (h.inj _ _ v.2 hd (by linarith))
      have := abs_pos.2 ne
      refine ⟨by simp only; omega, ?_⟩
      simp only; rw [abs_lt]; constructor <;> omega
    · rw [Set.InjOn.ncard_image fun u hu v hv k =>
          Subtype.ext (h.edge _ _ u.2 v.2 hu hv k), ← Finset.coe_Ico, Set.ncard_coe_finset,
        Int.card_Ico]
      omega
  obtain ⟨v, hv, k⟩ := e.symm.subset ⟨h0, h1⟩
  exact ⟨v.1, v.2, hv, k⟩

/-- zero at a child of the root -/
theorem child_zero (k : ℕ) (ks : List ℕ) (hk : 0 < k) :
    ∃ f, Good (k :: ks) f ∧ f [k - 1] = 0 := by
  obtain ⟨g, hg, g0⟩ := root_zero (k :: ks)
  -- the edge of largest length ends at the zero, so the root is next to the largest label
  obtain ⟨v, hv, nv, e⟩ := hg.length (x := size (k :: ks) - 1)
    (by have := size_pos ks; simp only [size]; push_cast; nlinarith) (by omega)
  have hd := valid_dropLast _ v hv
  have a1 := hg.lo _ hv; have a2 := hg.hi _ hv; have a3 := hg.lo _ hd; have a4 := hg.hi _ hd
  have n0 : g v ≠ 0 := fun h => nv (hg.inj _ _ hv (valid_nil _) (by rw [h, g0]))
  have t : g v = size (k :: ks) - 1 ∧ g v.dropLast = 0 := by
    rw [abs_eq_max_neg] at e; omega
  have t2 : v.dropLast = [] := hg.inj _ _ hd (valid_nil _) (by rw [t.2, g0])
  have hl : v.length = 1 := by
    have := congrArg List.length t2
    have := List.length_pos_iff.2 nv
    simp at *; omega
  obtain ⟨f, hf, h⟩ := hg.compl.move (v := [k - 1]) (w := v) ⟨by omega, valid_nil _⟩ hv
    (by rw [hl]; rfl)
  exact ⟨f, hf, by rw [h]; simp only [t.1]; ring⟩

/-- Every rooted symmetric tree with four levels is 0-rotatable. -/
theorem fourLevel : FourLevelStatement := by
  rintro a b c ha hb hc ⟨v, hv⟩
  refine zero_at _ ?_
  simp only
  have hs : ∀ x y z, 0 < x → 0 < y → 0 < z → Valid [x, y, z] [0, 0, 0] :=
    fun x y z h1 h2 h3 => ⟨h1, h2, h3, trivial⟩
  have key : (∃ f, Good [a, b, c] f ∧ f [0, 0] = 0) ∧
      ∃ w f, Valid [a, b, c] w ∧ w.length = 3 ∧ Good [a, b, c] f ∧ f w = 0 := by
    rcases Nat.lt_or_ge a 2 with h | h
    · have : a = 1 := by omega
      subst this
      obtain ⟨f, hf, h0, h1⟩ := one_branch hb hc
      exact ⟨⟨_, hf.compl, by simp only [h1]; ring⟩,
        [0, 0, 0], f, hs _ _ _ ha hb hc, rfl, hf, h0⟩
    · obtain ⟨p, rfl⟩ : ∃ p, a = 2 + p := ⟨a - 2, by omega⟩
      obtain ⟨f, hf, h0, h1⟩ := main_labeling p hb hc
      refine ⟨⟨f, hf, h0⟩, ?_⟩
      rcases Nat.lt_or_ge c 2 with h' | h'
      · have : c = 1 := by omega
        subst this
        obtain ⟨g, hg, e⟩ := unit_leaf p hb
        exact ⟨[0, 0, 0], _, hs _ _ _ ha hb hc, rfl, hg.compl, by simp only [e]; ring⟩
      · exact ⟨[0, 0, 1], _, ⟨ha, hb, h', trivial⟩, rfl, hf.compl, by simp only [h1 h']; ring⟩
  obtain ⟨g, hg, g0⟩ := root_zero [a, b, c]
  match v, hv with
  | [], _ => exact ⟨[], g, valid_nil _, rfl, hg, g0⟩
  | [_], _ =>
    obtain ⟨f, hf, h1⟩ := child_zero a [b, c] ha
    exact ⟨[a - 1], f, ⟨by omega, trivial⟩, rfl, hf, h1⟩
  | [_, _], _ =>
    obtain ⟨f, hf, h0⟩ := key.1
    exact ⟨[0, 0], f, ⟨ha, hb, trivial⟩, rfl, hf, h0⟩
  | [_, _, _], _ =>
    obtain ⟨w, f, hw, hl, hf, h0⟩ := key.2
    exact ⟨w, f, hw, hl, hf, h0⟩
  | _ :: _ :: _ :: _ :: _, h => exact h.2.2.2.elim

/-- the obstruction -/
theorem broom_only_if {m : ℕ} (hm : 1 ≤ m) {f} (h : Good [1, 1, 1, m] f) (h0 : f [0, 0] = 0) :
    3 ∣ m + 3 ∨ 4 ∣ m + 3 := by
  have es : ((size [1, 1, 1, m] : ℕ) : ℤ) = m + 4 := by rw [broom_size]; push_cast; ring
  have v0 : Valid [1, 1, 1, m] [] := trivial
  have v1 : Valid [1, 1, 1, m] [0] := ⟨by omega, trivial⟩
  have v2 : Valid [1, 1, 1, m] [0, 0] := ⟨by omega, by omega, trivial⟩
  have v3 : Valid [1, 1, 1, m] [0, 0, 0] := ⟨by omega, by omega, by omega, trivial⟩
  have v4 : ∀ l, l < m → Valid [1, 1, 1, m] [0, 0, 0, l] :=
    fun l hl => ⟨by omega, by omega, by omega, hl, trivial⟩
  obtain ⟨r, hr⟩ : ∃ r, f [] = r := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, f [0] = a := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, f [0, 0, 0] = c := ⟨_, rfl⟩
  have rr := And.intro (h.lo _ v0) (h.hi _ v0)
  have ra := And.intro (h.lo _ v1) (h.hi _ v1)
  have rc := And.intro (h.lo _ v3) (h.hi _ v3)
  rw [hr, es] at rr; rw [ha, es] at ra; rw [hc, es] at rc
  have nra : r ≠ a := fun k => by simpa using h.inj _ _ v0 v1 (by rw [hr, ha, k])
  have nrc : r ≠ c := fun k => by simpa using h.inj _ _ v0 v3 (by rw [hr, hc, k])
  have nac : a ≠ c := fun k => by simpa using h.inj _ _ v1 v3 (by rw [ha, hc, k])
  have nr0 : r ≠ 0 := fun k => by simpa using h.inj _ _ v0 v2 (by rw [hr, h0, k])
  have na0 : a ≠ 0 := fun k => by simpa using h.inj _ _ v1 v2 (by rw [ha, h0, k])
  have nc0 : c ≠ 0 := fun k => by simpa using h.inj _ _ v3 v2 (by rw [hc, h0, k])
  have d1 : ([0] : List ℕ).dropLast = [] := rfl
  have d2 : ([0, 0] : List ℕ).dropLast = [0] := rfl
  have d3 : ([0, 0, 0] : List ℕ).dropLast = [0, 0] := rfl
  have d4 : ∀ l, ([0, 0, 0, l] : List ℕ).dropLast = [0, 0, 0] := fun _ => rfl
  have l12 : |a - r| ≠ a := fun k => by
    have := h.edge _ _ v1 v2 (by simp) (by simp)
      (by rw [d1, d2, ha, hr, h0, k, zero_sub, abs_neg, abs_of_nonneg ra.1])
    simp at this
  have l13 : |a - r| ≠ c := fun k => by
    have := h.edge _ _ v1 v3 (by simp) (by simp)
      (by rw [d1, d3, ha, hr, h0, hc, k, sub_zero, abs_of_nonneg rc.1])
    simp at this
  -- a label that is not on the path sits on a leaf, and its edge has a new length
  have leaf : ∀ x : ℤ, 0 < x → x < m + 4 → x ≠ r → x ≠ a → x ≠ c →
      ∃ l, l < m ∧ f [0, 0, 0, l] = x := by
    intro x x0 x1 xr xa xc
    obtain ⟨v, hv, e⟩ := h.label (x := x) (by omega) (by rw [es]; exact x1)
    rcases broom_cases hv with rfl | rfl | rfl | rfl | ⟨l, hl, rfl⟩
    · exact absurd (e.symm.trans hr) xr
    · exact absurd (e.symm.trans ha) xa
    · omega
    · exact absurd (e.symm.trans hc) xc
    · exact ⟨l, hl, e⟩
  have A : ∀ x : ℤ, 0 < x → x < m + 4 → x ≠ r → x ≠ a → x ≠ c →
      |x - c| ≠ |a - r| ∧ |x - c| ≠ a ∧ |x - c| ≠ c := by
    intro x x0 x1 xr xa xc
    obtain ⟨l, hl, e⟩ := leaf x x0 x1 xr xa xc
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
    · have := h.edge _ _ (v4 l hl) v1 (by simp) (by simp) (by rw [d4, d1, e, hc, ha, hr, k])
      simp at this
    · have := h.edge _ _ (v4 l hl) v2 (by simp) (by simp)
        (by rw [d4, d2, e, hc, ha, h0, k, zero_sub, abs_neg, abs_of_nonneg ra.1])
      simp at this
    · have := h.edge _ _ (v4 l hl) v3 (by simp) (by simp)
        (by rw [d4, d3, e, hc, h0, k, sub_zero, abs_of_nonneg rc.1])
      simp at this
  have B : ∀ x y : ℤ, 0 < x → x < m + 4 → 0 < y → y < m + 4 → x ≠ y →
      x ≠ r → x ≠ a → x ≠ c → y ≠ r → y ≠ a → y ≠ c → |x - c| ≠ |y - c| := by
    intro x y x0 x1 y0 y1 xy xr xa xc yr ya yc k
    obtain ⟨l, hl, e⟩ := leaf x x0 x1 xr xa xc
    obtain ⟨l', hl', e'⟩ := leaf y y0 y1 yr ya yc
    have := h.edge _ _ (v4 l hl) (v4 l' hl') (by simp) (by simp) (by rw [d4, d4, e, e', hc, k])
    exact xy (by rw [← e, ← e', this])
  -- the edge of length `m + 3` ends at the zero
  have top : a = m + 3 ∨ c = m + 3 := by
    obtain ⟨v, hv, nv, e⟩ := h.length (x := m + 3) (by omega) (by rw [es]; omega)
    rcases broom_cases hv with rfl | rfl | rfl | rfl | ⟨l, hl, rfl⟩
    · exact absurd rfl nv
    · rw [d1, ha, hr, abs_eq_max_neg] at e; omega
    · rw [d2, ha, h0, abs_eq_max_neg] at e; omega
    · rw [d3, hc, h0, abs_eq_max_neg] at e; omega
    · have b1 := h.lo _ (v4 l hl); have b2 := h.hi _ (v4 l hl)
      have b3 : f [0, 0, 0, l] ≠ 0 := fun k => by
        simpa using h.inj _ _ (v4 l hl) v2 (by rw [k, h0])
      rw [es] at b2; rw [d4, hc, abs_eq_max_neg] at e; omega
  rcases top with rfl | rfl
  · -- the largest label at the child of the root: only possible for `m = 1`
    have t : |(m : ℤ) + 3 - r| = m + 3 - r := abs_of_nonneg (by omega)
    rw [t] at A l12 l13
    clear t
    by_cases c1 : c = 1
    · have a2 := A 2
      have a3 := A (m + 2)
      clear A B leaf
      simp only [abs_eq_max_neg] at a2 a3
      omega
    by_cases c2 : c = m + 2
    · have a1 := A (r - 1)
      clear A B leaf
      simp only [abs_eq_max_neg] at a1
      omega
    have b1 : r = c - 1 ∨ r = c + 1 := by
      by_contra k
      exact B (c - 1) (c + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by simp only [abs_eq_max_neg]; omega)
    have b2 : c = 2 ∨ c = m + 1 := by
      by_contra k
      exact B (c - 2) (c + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by simp only [abs_eq_max_neg]; omega)
    rcases b2 with b2 | b2
    · have a4 := A 4
      have a5 := A 1
      clear A B leaf
      simp only [abs_eq_max_neg] at a4 a5
      omega
    · have a3 := A (m + 2)
      have a7 := A m
      have a8 := A (m - 2)
      clear A B leaf
      simp only [abs_eq_max_neg] at a3 a7 a8
      omega
  · have a1 := A (m + 3 - a)
    have a2 := A (m + 3 - |a - r|)
    clear A B leaf
    simp only [abs_eq_max_neg] at *
    omega

/-- the exact answer for every vertex of every broom -/
theorem broomVertex : BroomVertexStatement := by
  rintro m hm ⟨v, hv⟩
  constructor
  · rintro ⟨F, hF, e⟩
    by_cases h : v = [0, 0]
    · subst h
      obtain ⟨f, hf, k⟩ := hF.good
      exact Or.inr (broom_only_if hm hf (by rw [k _ hv, e]; rfl))
    · exact Or.inl h
  · intro h
    refine zero_at _ ?_
    simp only at h ⊢
    have o : (0 : ℕ) < 1 := Nat.one_pos
    obtain ⟨f, hf, f0, f1⟩ := broom_root m hm
    obtain ⟨g, hg, g0, g1⟩ := broom_leaf m hm
    rcases broom_cases hv with rfl | rfl | rfl | rfl | ⟨l, hl, rfl⟩
    · exact ⟨[], f, hv, rfl, hf, f0⟩
    · exact ⟨[0], _, hv, rfl, hf.compl, by simp only [f1]; ring⟩
    · obtain ⟨e, he, e0⟩ := broom_mid m (h.resolve_left fun k => k rfl) hm
      exact ⟨[0, 0], e, hv, rfl, he, e0⟩
    · exact ⟨[0, 0, 0], _, hv, rfl, hg.compl, by simp only [g1]; ring⟩
    · exact ⟨[0, 0, 0, 0], g, ⟨o, o, o, hm, trivial⟩, rfl, hg, g0⟩

/-- which brooms are 0-rotatable -/
theorem broom : BroomStatement := by
  intro m hm
  have o : (0 : ℕ) < 1 := Nat.one_pos
  constructor
  · intro h
    exact ((broomVertex m hm ⟨[0, 0], o, o, trivial⟩).1 (h _)).resolve_left fun k => k rfl
  · exact fun h v => (broomVertex m hm v).2 (Or.inr h)

end SymmetricTrees
