import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-! # The standard cycle walk uses every edge `{j + 1, j}` -/

namespace HajosCirculant

open SimpleGraph

theorem cycle_edge (k : ℕ) (j : Fin (k + 3)) : s(j + 1, j) ∈ (cycleGraph.cycle k).edges := by
  have hj := j.isLt
  rw [Walk.mk_mem_edges_iff_exists]
  refine ⟨k + 2 - j.val, ?_, ?_⟩
  · rw [cycleGraph.length_cycle]; omega
  · rw [cycleGraph.getVert_cycle (by omega), cycleGraph.getVert_cycle (by omega)]
    have e1 : (⟨(k + 3 - (k + 2 - j.val)) % (k + 3), Nat.mod_lt _ (by omega)⟩ : Fin (k + 3)) =
        j + 1 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one]
      change (k + 3 - (k + 2 - j.val)) % (k + 3) = (j.val + 1) % (k + 3)
      congr 1; omega
    have e2 : (⟨(k + 3 - (k + 2 - j.val + 1)) % (k + 3), Nat.mod_lt _ (by omega)⟩ :
        Fin (k + 3)) = j := by
      apply Fin.ext
      change (k + 3 - (k + 2 - j.val + 1)) % (k + 3) = j.val
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [e1, e2]

end HajosCirculant
