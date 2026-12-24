import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card

/-!
# Rooted symmetric trees and 0-rotatability: definitions

`tree [k₁, …, k_d]` is the rooted tree in which every vertex at distance `i - 1`
from the root has exactly `kᵢ` children. A vertex is written as its address: the
root is `[]`, and `[i₁, …, i_r]` is child number `i_r` of `[i₁, …, i_{r-1}]`.
-/
namespace SymmetricTrees

/-- `Valid ks v` says that `v` is the address of a vertex of `tree ks`. -/
def Valid : List ℕ → List ℕ → Prop
  | _, [] => True
  | [], _ :: _ => False
  | k :: ks, i :: v => i < k ∧ Valid ks v

/-- The rooted symmetric tree with branching numbers `ks`. Two vertices are adjacent
when one address extends the other by a single entry. -/
def tree (ks : List ℕ) : SimpleGraph {v : List ℕ // Valid ks v} where
  Adj u v := (∃ i, v.1 = u.1 ++ [i]) ∨ ∃ i, u.1 = v.1 ++ [i]
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases h with ⟨i, h⟩ | ⟨i, h⟩ <;> simpa using congrArg List.length h⟩

/-- A graceful labeling (Rosa 1967): distinct labels between `0` and the number of
edges, such that different edges have different absolute label differences. -/
def Graceful {V : Type*} (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  Function.Injective f ∧ (∀ v, f v ≤ G.edgeSet.ncard) ∧
    ∀ u v u' v', G.Adj u v → G.Adj u' v' →
      |(f u : ℤ) - f v| = |(f u' : ℤ) - f v'| → s(u, v) = s(u', v')

/-- Every vertex can receive the label `0` in some graceful labeling. -/
def ZeroRotatable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v, ∃ f, Graceful G f ∧ f v = 0

/-- Every rooted symmetric tree with four levels is 0-rotatable. -/
def FourLevelStatement : Prop :=
  ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → ZeroRotatable (tree [a, b, c])

/-- With five levels it can fail. The broom `[1, 1, 1, m]` is a path with four vertices
`[], [0], [0, 0], [0, 0, 0]` and `m` leaves at its last vertex. Only `[0, 0]` can be
unable to get the label `0`, and this happens exactly when the number of edges `m + 3`
is divisible by neither `3` nor `4`. -/
def BroomVertexStatement : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ v : {v : List ℕ // Valid [1, 1, 1, m] v},
    (∃ f, Graceful (tree [1, 1, 1, m]) f ∧ f v = 0) ↔ v.1 ≠ [0, 0] ∨ 3 ∣ m + 3 ∨ 4 ∣ m + 3

/-- The brooms that are 0-rotatable. -/
def BroomStatement : Prop :=
  ∀ m : ℕ, 1 ≤ m → (ZeroRotatable (tree [1, 1, 1, m]) ↔ 3 ∣ m + 3 ∨ 4 ∣ m + 3)

end SymmetricTrees
