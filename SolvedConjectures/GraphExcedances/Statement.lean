import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Excedances of graph-supported permutations: definitions and statement

A question of Yaqubi and Mirzavaziri (arXiv:2612.39302, Section 8), answered for all complex `t`.
-/

open Finset Polynomial

namespace GraphExcedance

section
variable {V : Type*}

/-- Every block of `G` is complete: any two distinct vertices on a common cycle are adjacent. -/
def BlocksComplete (G : SimpleGraph V) : Prop :=
  ∀ (v : V) (w : G.Walk v v), w.IsCycle →
    ∀ x ∈ w.support, ∀ y ∈ w.support, x ≠ y → G.Adj x y

end

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `σ` moves every vertex to itself or to a neighbour. -/
def Supported (G : SimpleGraph V) (σ : Equiv.Perm V) : Prop := ∀ v, σ v = v ∨ G.Adj v (σ v)

/-- Number of cycles of `σ`, fixed points included. -/
def cyc (σ : Equiv.Perm V) : ℕ := (Fintype.card V - σ.support.card) + Multiset.card σ.cycleType

/-- Number of excedances of `σ` with respect to the linear order `o`. -/
def exc (o : LinearOrder V) (σ : Equiv.Perm V) : ℕ := by
  classical exact #{v | o.lt v (σ v)}

open Classical in
/-- The Eulerian–Stirling polynomial `E_{G,<}(x, 1, t)` as a polynomial in `x`:
the sum of `x ^ (number of cycles) * t ^ (number of excedances)` over the permutations moving
every vertex to itself or to a neighbour. -/
noncomputable def eulerianStirling (G : SimpleGraph V) (o : LinearOrder V) (t : ℂ) : ℂ[X] :=
  ∑ σ ∈ (univ : Finset (Equiv.Perm V)).filter (Supported G), C (t ^ exc o σ) * X ^ cyc σ

/-- For complex `t ∉ {0, 1, -1}`: if `E_{G,<}(x, 1, t)` does not depend on the linear order `<`,
then every block of `G` is complete. -/
def MainStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : ℂ), t ≠ 0 → t ≠ 1 → t ≠ -1 →
    (∀ o o' : LinearOrder V, eulerianStirling G o t = eulerianStirling G o' t) → BlocksComplete G

end GraphExcedance
