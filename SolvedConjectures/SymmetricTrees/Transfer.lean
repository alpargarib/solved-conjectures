import SolvedConjectures.SymmetricTrees.Glue
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Option

/-! From coordinate labelings to graceful labelings of the graph, and moving the
zero to any vertex on the same level. -/
namespace SymmetricTrees

/-- the vertices of a tree: its root, or a vertex of one of the branches -/
def split (k : ℕ) (ks : List ℕ) :
    {v : List ℕ // Valid (k :: ks) v} ≃ Option (Fin k × {v : List ℕ // Valid ks v}) where
  toFun v := match v with
    | ⟨[], _⟩ => none
    | ⟨i :: w, h⟩ => some (⟨i, h.1⟩, ⟨w, h.2⟩)
  invFun x := match x with
    | none => ⟨[], trivial⟩
    | some (i, w) => ⟨i.1 :: w.1, i.2, w.2⟩
  left_inv := by rintro ⟨_ | ⟨i, w⟩, h⟩ <;> rfl
  right_inv := by rintro (_ | ⟨i, w⟩) <;> rfl

theorem finite_card : ∀ ks : List ℕ,
    Finite {v : List ℕ // Valid ks v} ∧ Nat.card {v : List ℕ // Valid ks v} = size ks
  | [] => by
    have e : ∀ v, Valid [] v → v = [] := by
      rintro (_ | ⟨i, w⟩) h
      · rfl
      · exact h.elim
    have : Unique {v : List ℕ // Valid [] v} :=
      ⟨⟨⟨[], trivial⟩⟩, fun v => Subtype.ext (e v.1 v.2)⟩
    exact ⟨inferInstance, Nat.card_unique⟩
  | k :: ks => by
    obtain ⟨h1, h2⟩ := finite_card ks
    refine ⟨Finite.of_equiv _ (split k ks).symm, ?_⟩
    rw [Nat.card_congr (split k ks), Finite.card_option, Nat.card_prod, Nat.card_fin, h2, size]
    ring

theorem valid_append : ∀ ks v i, Valid ks (v ++ [i]) → Valid ks v := by
  intro ks v i h
  have := valid_dropLast ks _ h
  rwa [List.dropLast_concat] at this

/-- the parent of a vertex -/
def par (ks) (v : {v : List ℕ // Valid ks v}) : {v : List ℕ // Valid ks v} :=
  ⟨v.1.dropLast, valid_dropLast _ _ v.2⟩

theorem adj_par {ks} (v : {v : List ℕ // Valid ks v}) (h : v.1 ≠ []) :
    (tree ks).Adj (par ks v) v :=
  Or.inl ⟨v.1.getLast h, (List.dropLast_append_getLast h).symm⟩

/-- every edge joins a vertex other than the root to its parent -/
theorem adj_cases {ks} {u v : {v : List ℕ // Valid ks v}} (h : (tree ks).Adj u v) :
    (v.1 ≠ [] ∧ u = par ks v) ∨ (u.1 ≠ [] ∧ v = par ks u) := by
  rcases h with ⟨i, h⟩ | ⟨i, h⟩
  · exact Or.inl ⟨by rw [h]; simp, Subtype.ext (by simp [par, h])⟩
  · exact Or.inr ⟨by rw [h]; simp, Subtype.ext (by simp [par, h])⟩

theorem reach (ks) : ∀ n (v : {v : List ℕ // Valid ks v}), v.1.length = n →
    (tree ks).Reachable v ⟨[], valid_nil ks⟩
  | 0, v, h => by
    have : v = ⟨[], valid_nil ks⟩ := Subtype.ext (List.length_eq_zero_iff.1 h)
    rw [this]
  | n + 1, v, h => by
    have hne : v.1 ≠ [] := by intro e; rw [e] at h; simp at h
    exact (adj_par v hne).symm.reachable.trans (reach ks n (par ks v) (by simp [par, h]))

theorem connected (ks) : (tree ks).Connected := by
  have : Nonempty {v : List ℕ // Valid ks v} := ⟨⟨[], valid_nil ks⟩⟩
  exact ⟨fun u v => (reach ks _ u rfl).trans (reach ks _ v rfl).symm⟩

theorem edge_card (ks) : (tree ks).edgeSet.ncard + 1 = size ks := by
  obtain ⟨hf, hc⟩ := finite_card ks
  have lower := (connected ks).card_vert_le_card_edgeSet_add_one
  rw [hc, Nat.card_coe_set_eq] at lower
  have sub : (tree ks).edgeSet ⊆
      (fun v => s(par ks v, v)) '' {v : {v : List ℕ // Valid ks v} | v.1 ≠ []} := by
    intro e he
    induction e with
    | _ u v =>
      rcases adj_cases ((SimpleGraph.mem_edgeSet _).1 he) with ⟨h, e⟩ | ⟨h, e⟩
      · exact ⟨v, h, by rw [e]⟩
      · exact ⟨u, h, by rw [e]; exact Sym2.eq_swap⟩
  have h1 := Set.ncard_le_ncard sub (Set.toFinite _)
  have h2 := Set.ncard_image_le (f := fun v => s(par ks v, v))
    (Set.toFinite {v : {v : List ℕ // Valid ks v} | v.1 ≠ []})
  have h3 : {v : {v : List ℕ // Valid ks v} | v.1 ≠ []}.ncard + 1 ≤ size ks := by
    rw [← hc, ← Set.ncard_univ]
    refine Nat.succ_le_of_lt (Set.ncard_lt_ncard ?_ (Set.toFinite _))
    refine ⟨Set.subset_univ _, fun h => ?_⟩
    exact h (Set.mem_univ ⟨[], valid_nil ks⟩) rfl
  omega

/-- the graphs in question are trees -/
theorem tree_isTree (ks) : (tree ks).IsTree := by
  obtain ⟨hf, hc⟩ := finite_card ks
  rw [SimpleGraph.isTree_iff_connected_and_card]
  exact ⟨connected ks, by rw [Nat.card_coe_set_eq, edge_card, hc]⟩

theorem Good.graceful {ks f} (h : Good ks f) :
    Graceful (tree ks) (fun v => (f v.1).toNat) := by
  have hc := edge_card ks
  have cast : ∀ v : {v : List ℕ // Valid ks v}, (((f v.1).toNat : ℕ) : ℤ) = f v.1 :=
    fun v => Int.toNat_of_nonneg (h.lo _ v.2)
  refine ⟨fun u v e => Subtype.ext (h.inj _ _ u.2 v.2 ?_), fun v => ?_, ?_⟩
  · rw [← cast u, ← cast v]; exact congrArg _ e
  · have h1 := h.hi _ v.2
    have h2 := cast v
    simp only at *; omega
  · have flip : ∀ u v, (tree ks).Adj u v → ∃ w : {v : List ℕ // Valid ks v}, w.1 ≠ [] ∧
        s(u, v) = s(par ks w, w) ∧ |(((f u.1).toNat : ℕ) : ℤ) - ((f v.1).toNat : ℕ)| =
          |f w.1 - f w.1.dropLast| := by
      intro u v a
      rw [cast, cast]
      rcases adj_cases a with ⟨hn, e⟩ | ⟨hn, e⟩
      · exact ⟨v, hn, by rw [e], by rw [e, abs_sub_comm]; rfl⟩
      · exact ⟨u, hn, by rw [e]; exact Sym2.eq_swap, by rw [e]; rfl⟩
    intro u v u' v' a a' e
    obtain ⟨w, hn, e1, e2⟩ := flip u v a
    obtain ⟨w', hn', e1', e2'⟩ := flip u' v' a'
    have := h.edge _ _ w.2 w'.2 hn hn' (by rw [← e2, ← e2']; exact e)
    rw [e1, e1', Subtype.ext this]

/-- exchange the siblings `a` and `b` place by place -/
def act : List ℕ → List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs, u :: us => Equiv.swap a b u :: act as bs us
  | _, _, us => us

theorem act_nil (a b) : act a b [] = [] := by cases a <;> cases b <;> rfl

theorem act_act : ∀ a b u, act a b (act a b u) = u
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | a :: as, b :: bs, u :: us => by
    simp only [act, Equiv.swap_apply_self, act_act as bs us]

theorem act_valid : ∀ ks a b u, Valid ks a → Valid ks b → Valid ks u → Valid ks (act a b u)
  | _, [], _, _, _, _, h => h
  | _, _ :: _, [], _, _, _, h => h
  | _, _ :: _, _ :: _, [], _, _, h => h
  | [], _ :: _, _ :: _, _ :: _, h, _, _ => h.elim
  | k :: ks, a :: as, b :: bs, u :: us, ha, hb, hu => by
    refine ⟨?_, act_valid ks as bs us ha.2 hb.2 hu.2⟩
    rw [Equiv.swap_apply_def]
    split_ifs
    · exact hb.1
    · exact ha.1
    · exact hu.1

theorem act_dropLast : ∀ a b u, (act a b u).dropLast = act a b u.dropLast
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | a :: as, b :: bs, [u] => by simp [act, act_nil]
  | a :: as, b :: bs, u :: v :: us => by
    have ih := act_dropLast as bs (v :: us)
    have hne : act as bs (v :: us) ≠ [] := by
      intro e; have := act_act as bs (v :: us); rw [e, act_nil] at this; simp at this
    rw [List.dropLast_cons_of_ne_nil (by simp)]
    simp only [act]
    rw [List.dropLast_cons_of_ne_nil hne, ih]

theorem act_self : ∀ a b : List ℕ, a.length = b.length → act a b a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    simp only [act, Equiv.swap_apply_left, act_self as bs (by simpa using h)]

/-- the zero may be moved to any vertex on the same level -/
theorem Good.move {ks f} (h : Good ks f) {v w : List ℕ} (hv : Valid ks v) (hw : Valid ks w)
    (hl : v.length = w.length) : ∃ f', Good ks f' ∧ f' v = f w := by
  have inj : ∀ x y, act v w x = act v w y → x = y := fun x y e => by
    rw [← act_act v w x, e, act_act]
  refine ⟨fun x => f (act v w x), ⟨fun x hx => h.lo _ (act_valid _ _ _ _ hv hw hx),
    fun x hx => h.hi _ (act_valid _ _ _ _ hv hw hx), fun x y hx hy e => ?_,
    fun x y hx hy nx ny e => ?_⟩, congrArg f (act_self v w hl)⟩
  · exact inj _ _ (h.inj _ _ (act_valid _ _ _ _ hv hw hx) (act_valid _ _ _ _ hv hw hy) e)
  · have nz : ∀ z, z ≠ [] → act v w z ≠ [] := fun z hz e => hz (inj _ _ (by rw [e, act_nil]))
    refine inj _ _ (h.edge _ _ (act_valid _ _ _ _ hv hw hx) (act_valid _ _ _ _ hv hw hy)
      (nz x nx) (nz y ny) ?_)
    simpa only [act_dropLast] using e

/-- one labeling with the zero on the level of `v` is enough -/
theorem zero_at {ks : List ℕ} (v : {v : List ℕ // Valid ks v})
    (h : ∃ w f, Valid ks w ∧ w.length = v.1.length ∧ Good ks f ∧ f w = 0) :
    ∃ F, Graceful (tree ks) F ∧ F v = 0 := by
  obtain ⟨w, f, hw, hl, hf, h0⟩ := h
  obtain ⟨f', hf', e⟩ := hf.move v.2 hw hl.symm
  exact ⟨_, hf'.graceful, by simp only [e, h0]; rfl⟩

end SymmetricTrees
