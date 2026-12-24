import SolvedConjectures.GraphExcedances.Statement

open Finset Polynomial

namespace GraphExcedance

variable {V : Type*}

/-- Delete all edges at `b`. -/
def avoid (G : SimpleGraph V) (b : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ≠ b ∧ v ≠ b
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

/-- Keep only the edges inside `S`. -/
def inside (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ S ∧ v ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

lemma reach_inside {G : SimpleGraph V} {S : Set V} : ∀ {x y : V} (p : G.Walk x y),
    (∀ z ∈ p.support, z ∈ S) → ∀ z ∈ p.support, (inside G S).Reachable x z
  | x, _, .nil, _, z, hz => by
      simp at hz; subst hz; exact SimpleGraph.Reachable.refl _
  | x, y, .cons (v := v) h p, hS, z, hz => by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact SimpleGraph.Reachable.refl _
      · have hx : x ∈ S := hS x (by simp)
        have hv : v ∈ S := hS v (by simp)
        have ha : (inside G S).Adj x v := ⟨h, hx, hv⟩
        exact ha.reachable.trans
          (reach_inside p (fun z hz => hS z (by simp [hz])) z hz)

lemma reach_avoid {G : SimpleGraph V} {b : V} : ∀ {x : V} (p : G.Walk x b), p.IsPath →
    ∀ z ∈ p.support, z ≠ b → (avoid G b).Reachable x z
  | x, .nil, _, z, hz, hzb => by simp at hz; exact absurd hz hzb
  | x, .cons (v := v) h p, hp, z, hz, hzb => by
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp
      have hxb : x ≠ b := fun e => hp.2 (e ▸ p.end_mem_support)
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact SimpleGraph.Reachable.refl _
      · by_cases hv : v = b
        · subst hv
          have hn : p = .nil := SimpleGraph.Walk.isPath_iff_eq_nil.1 hp.1
          rw [hn] at hz; simp at hz; exact absurd hz hzb
        · have ha : (avoid G b).Adj x v := ⟨h, hxb, hv⟩
          exact ha.reachable.trans (reach_avoid p hp.1 z hz hzb)

/-- If some block is not complete, there is an induced path `a b c` with `a, c` joined off `b`. -/
lemma exists_triple {G : SimpleGraph V} (h : ¬ BlocksComplete G) :
    ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ a ≠ c ∧ ¬ G.Adj a c ∧ (avoid G b).Reachable c a := by
  classical
  unfold BlocksComplete at h
  push Not at h
  obtain ⟨v, w, hw, x, hx, y, hy, hxy, hn⟩ := h
  let S : Set V := {z | z ∈ w.support}
  have hreach : (inside G S).Reachable x y :=
    (reach_inside w (fun z hz => hz) x hx).symm.trans (reach_inside w (fun z hz => hz) y hy)
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  match p, hp with
  | .nil, _ => exact absurd rfl hxy
  | .cons h1 .nil, _ => exact absurd h1.1 hn
  | .cons (v := u) h1 (.cons (v := z) h2 q), hp =>
    simp only [SimpleGraph.Walk.length_cons] at hp
    have hxz : x ≠ z := by
      rintro rfl
      have := SimpleGraph.dist_le q; omega
    have hnz : ¬ G.Adj x z := by
      intro hadj
      have := SimpleGraph.dist_le (SimpleGraph.Walk.cons (G := inside G S) ⟨hadj, h1.2.1, h2.2.2⟩ q)
      change _ ≤ q.length + 1 at this; omega
    refine ⟨x, u, z, h1.1, h2.1, hxz, hnz, ?_⟩
    have hu : u ∈ w.support := h1.2.2
    have hw' := hw.rotate hu
    have hmem : ∀ s ∈ w.support, s ∈ (w.rotate u hu).support := fun s hs =>
      (SimpleGraph.Walk.mem_support_rotate_iff w ..).2 hs
    generalize w.rotate u hu = w' at hw' hmem
    cases w' with
    | nil => exact absurd hw' SimpleGraph.Walk.not_isCycle_nil
    | cons h3 r =>
      rename_i t
      have hr := (SimpleGraph.Walk.cons_isCycle_iff r h3).1 hw'
      have key : ∀ s ∈ w.support, s ≠ u → (avoid G u).Reachable t s := fun s hs hsu => by
        have := hmem s hs
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at this
        exact reach_avoid r hr.1 s (this.resolve_left hsu) hsu
      exact (key z h2.2.2 h2.1.ne').symm.trans (key x h1.2.1 h1.1.ne)

end GraphExcedance
