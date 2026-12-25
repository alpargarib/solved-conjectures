import SolvedConjectures.BipartiteLabelings.Count
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum

/-!
# A connected bipartite graph without a ρ-labeling

`exists_connected_bipartite`: some connected bipartite graph on `49 + 49` vertices has no
ρ-labeling, no odd-graceful labeling and no graceful labeling.
-/

namespace BipartiteLabeling

open Finset

variable {V : Type*}

/-- Rosa's ρ-labeling of a graph with `q` edges: distinct labels in `{0, …, 2 q}` such that the edge
labels are `a₁, …, a_q` with `a_i = i` or `a_i = 2 q + 1 - i`. -/
def IsRhoLabeling (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  Function.Injective f ∧ (∀ v, f v ≤ 2 * G.edgeSet.ncard) ∧
    ∀ i, 1 ≤ i → i ≤ G.edgeSet.ncard → ∃ u v, G.Adj u v ∧
      (Nat.dist (f u) (f v) = i ∨ Nat.dist (f u) (f v) = 2 * G.edgeSet.ncard + 1 - i)

/-- Odd-graceful labeling of a graph with `q` edges: distinct labels in `{0, …, 2 q - 1}` such that
the set of edge labels is `{1, 3, …, 2 q - 1}`. -/
def IsOddGraceful (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  Function.Injective f ∧ (∀ v, f v ≤ 2 * G.edgeSet.ncard - 1) ∧
    {d | ∃ u v, G.Adj u v ∧ Nat.dist (f u) (f v) = d} = {d | Odd d ∧ d < 2 * G.edgeSet.ncard}

/-- Graceful labeling of a graph with `q` edges: distinct labels in `{0, …, q}` such that the set of
edge labels is `{1, …, q}`. -/
def IsGraceful (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  Function.Injective f ∧ (∀ v, f v ≤ G.edgeSet.ncard) ∧
    {d | ∃ u v, G.Adj u v ∧ Nat.dist (f u) (f v) = d} = {d | 1 ≤ d ∧ d ≤ G.edgeSet.ncard}

theorem IsOddGraceful.isRhoLabeling {G : SimpleGraph V} {f : V → ℕ} (h : IsOddGraceful G f) :
    IsRhoLabeling G f := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun v => (h2 v).trans (by omega), fun i hi hq => ?_⟩
  rcases Nat.even_or_odd i with he | ho
  · have : 2 * G.edgeSet.ncard + 1 - i ∈ {d | Odd d ∧ d < 2 * G.edgeSet.ncard} := by
      obtain ⟨k, rfl⟩ := he
      exact ⟨⟨G.edgeSet.ncard - k, by omega⟩, by omega⟩
    rw [← h3] at this
    obtain ⟨u, v, ha, hd⟩ := this
    exact ⟨u, v, ha, Or.inr hd⟩
  · have : i ∈ {d | Odd d ∧ d < 2 * G.edgeSet.ncard} := ⟨ho, by omega⟩
    rw [← h3] at this
    obtain ⟨u, v, ha, hd⟩ := this
    exact ⟨u, v, ha, Or.inl hd⟩

theorem IsGraceful.isRhoLabeling {G : SimpleGraph V} {f : V → ℕ} (h : IsGraceful G f) :
    IsRhoLabeling G f := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun v => (h2 v).trans (by omega), fun i hi hq => ?_⟩
  have : i ∈ {d | 1 ≤ d ∧ d ≤ G.edgeSet.ncard} := ⟨hi, hq⟩
  rw [← h3] at this
  obtain ⟨u, v, ha, hd⟩ := this
  exact ⟨u, v, ha, Or.inl hd⟩

variable {A B : Type*}

/-- The bipartite graph with sides `A`, `B` and edge set `E`. -/
def bip (E : Finset (A × B)) : SimpleGraph (A ⊕ B) where
  Adj
    | Sum.inl a, Sum.inr b => (a, b) ∈ E
    | Sum.inr b, Sum.inl a => (a, b) ∈ E
    | _, _ => False
  symm := ⟨by rintro (a | a) (b | b) h <;> exact h⟩
  loopless := ⟨by rintro (a | a) h <;> exact h⟩

theorem bip_isBipartite (E : Finset (A × B)) : (bip E).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => if v.isLeft then 0 else 1) ?_⟩
  rintro (a | a) (b | b) h
  · exact h.elim
  · simp
  · simp
  · exact h.elim

theorem ncard_edgeSet_bip (E : Finset (A × B)) : (bip E).edgeSet.ncard = E.card := by
  have : (bip E).edgeSet = (fun e : A × B => s(Sum.inl e.1, Sum.inr e.2)) '' (E : Set (A × B)) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet]
      constructor
      · intro h
        rcases u with a | a <;> rcases v with b | b
        · exact h.elim
        · exact ⟨(a, b), h, rfl⟩
        · exact ⟨(b, a), h, Sym2.eq_swap⟩
        · exact h.elim
      · rintro ⟨⟨a, b⟩, h, he⟩
        have hab : (bip E).Adj (Sum.inl a) (Sum.inr b) := h
        rw [← SimpleGraph.mem_edgeSet] at hab ⊢
        rw [← he]
        exact hab
  rw [this, Set.ncard_image_of_injective, Set.ncard_coe_finset]
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simpa using h

/-- A ρ-labeling of `bip E` covers all lengths in the sense of the counting step. -/
theorem covers_of_rho [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {E : Finset (A × B)}
    {q : ℕ} (hq : E.card = q) (h : ∃ f, IsRhoLabeling (bip E) f) :
    ∃ f : A ⊕ B → Fin (2 * q + 1), Covers q (fun v => (f v : ℕ)) E := by
  subst hq
  obtain ⟨f, -, h2, h3⟩ := h
  rw [ncard_edgeSet_bip] at h2 h3
  refine ⟨fun v => ⟨f v, by have := h2 v; omega⟩, fun i => ?_⟩
  obtain ⟨u, v, ha, hd⟩ := h3 (i + 1) (by omega) (by omega)
  rcases u with a | a <;> rcases v with b | b
  · exact ha.elim
  · exact ⟨(a, b), ha, hd⟩
  · refine ⟨(b, a), ha, ?_⟩
    rw [Nat.dist_comm] at hd
    exact hd
  · exact ha.elim

/-- All edges at the first vertex of either side. -/
def star (m : ℕ) : Finset (Fin (m + 1) × Fin (m + 1)) :=
  univ.filter fun e => e.1 = 0 ∨ e.2 = 0

theorem card_compl_star (m : ℕ) : (star m)ᶜ.card = m * m := by
  have : (star m)ᶜ = (univ : Finset (Fin m × Fin m)).map
      ((Fin.succEmb m).prodMap (Fin.succEmb m)) := by
    ext ⟨a, b⟩
    cases a using Fin.cases <;> cases b using Fin.cases <;> simp [star, Fin.succ_ne_zero]
  rw [this, card_map]
  simp

theorem card_star (m : ℕ) : (star m).card = 2 * m + 1 := by
  have h := card_add_card_compl (star m)
  rw [card_compl_star] at h
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  nlinarith

theorem connected_of_star {m : ℕ} {E : Finset (Fin (m + 1) × Fin (m + 1))} (h : star m ⊆ E) :
    (bip E).Connected := by
  have hr : ∀ b, (bip E).Adj (Sum.inl 0) (Sum.inr b) := fun b => h (by simp [star])
  have hl : ∀ a, (bip E).Adj (Sum.inr 0) (Sum.inl a) := fun a => h (by simp [star])
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨Sum.inl 0, ?_⟩
  rintro (a | b)
  · exact (hr 0).reachable.trans (hl a).reachable
  · exact (hr b).reachable

/-- If the numbers are right, some connected bipartite graph on `(m+1) + (m+1)` vertices has no
ρ-labeling. -/
theorem exists_of_count {m t : ℕ}
    (hc : (2 * (2 * m + 1 + t) + 1) ^ (2 * (m + 1)) * 2 ^ ((m + 1) * (m + 1)) <
      2 ^ (2 * m + 1 + t) * (m * m).choose t) :
    ∃ G : SimpleGraph (Fin (m + 1) ⊕ Fin (m + 1)), G.IsBipartite ∧ G.Connected ∧
      G.edgeSet.ncard = 2 * m + 1 + t ∧ ¬ ∃ f, IsRhoLabeling G f := by
  by_contra hno
  let F := ((star m)ᶜ.powersetCard t).image (star m ∪ ·)
  have hcard : ∀ E ∈ F, E.card = 2 * m + 1 + t := by
    intro E hE
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hE
    obtain ⟨hX, hXt⟩ := mem_powersetCard.1 hX
    rw [card_union_of_disjoint, card_star, hXt]
    exact disjoint_left.2 fun e he hx => mem_compl.1 (hX hx) he
  have hF : F.card = (m * m).choose t := by
    rw [card_image_of_injOn, card_powersetCard, card_compl_star]
    intro X hX Y hY hXY
    have hX := (mem_powersetCard.1 hX).1
    have hY := (mem_powersetCard.1 hY).1
    ext e
    have := congrArg (e ∈ ·) hXY
    simp only [mem_union, eq_iff_iff] at this
    constructor
    · intro he
      exact (this.1 (Or.inr he)).resolve_left (mem_compl.1 (hX he))
    · intro he
      exact (this.2 (Or.inr he)).resolve_left (mem_compl.1 (hY he))
  have key := card_family_le F hcard fun E hE => by
    have hE' := hcard E hE
    have : ∃ f, IsRhoLabeling (bip E) f := by
      by_contra hf
      refine hno ⟨bip E, bip_isBipartite E, connected_of_star ?_, ?_, hf⟩
      · obtain ⟨X, -, rfl⟩ := mem_image.1 hE
        exact subset_union_left
      · rw [ncard_edgeSet_bip, hE']
    exact covers_of_rho hE' this
  rw [hF] at key
  simp only [Fintype.card_prod, Fintype.card_fin, ← two_mul] at key
  exact absurd key (not_le.2 hc)

/-- **Main theorem.** Some connected bipartite graph on `49 + 49` vertices with `1249` edges has no
ρ-labeling, no odd-graceful labeling and no graceful labeling. -/
theorem exists_connected_bipartite :
    ∃ G : SimpleGraph (Fin 49 ⊕ Fin 49), G.IsBipartite ∧ G.Connected ∧ G.edgeSet.ncard = 1249 ∧
      (¬ ∃ f, IsRhoLabeling G f) ∧ (¬ ∃ f, IsOddGraceful G f) ∧ ¬ ∃ f, IsGraceful G f := by
  have hc : (2 * (2 * 48 + 1 + 1152) + 1) ^ (2 * (48 + 1)) * 2 ^ ((48 + 1) * (48 + 1)) <
      2 ^ (2 * 48 + 1 + 1152) * (48 * 48).choose 1152 := by
    have h := Nat.four_pow_lt_mul_centralBinom 1152 (by norm_num)
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    norm_num at h ⊢
    omega
  obtain ⟨G, h1, h2, h3, h4⟩ := exists_of_count hc
  exact ⟨G, h1, h2, h3, h4, fun ⟨f, hf⟩ => h4 ⟨f, hf.isRhoLabeling⟩,
    fun ⟨f, hf⟩ => h4 ⟨f, hf.isRhoLabeling⟩⟩

/-- The conjecture of El-Zanati and Vanden Eynden that every bipartite graph has a ρ-labeling is
false. -/
theorem not_all_bipartite_rho :
    ¬ ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.IsBipartite → G.Connected →
      ∃ f, IsRhoLabeling G f := by
  intro h
  obtain ⟨G, h1, h2, -, h4, -⟩ := exists_connected_bipartite
  exact h4 (h _ inferInstance G h1 h2)

/-- Barrientos's conjecture that every bipartite graph is odd-graceful is false. -/
theorem not_all_bipartite_oddGraceful :
    ¬ ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.IsBipartite → G.Connected →
      ∃ f, IsOddGraceful G f := by
  intro h
  obtain ⟨G, h1, h2, -, -, h5, -⟩ := exists_connected_bipartite
  exact h5 (h _ inferInstance G h1 h2)

end BipartiteLabeling
