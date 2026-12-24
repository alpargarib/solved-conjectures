import SolvedConjectures.SymmetricTrees.Transfer
import SolvedConjectures.SymmetricTrees.Outer

/-! Five levels: the brooms `[1, 1, 1, m]`. -/
namespace SymmetricTrees

/-- linear arithmetic with absolute values -/
macro "abs_omega" : tactic => `(tactic| (try simp only [abs_eq_max_neg] at *) <;> omega)

theorem broom_cases {m : ℕ} : ∀ {v}, Valid [1, 1, 1, m] v →
    v = [] ∨ v = [0] ∨ v = [0, 0] ∨ v = [0, 0, 0] ∨ ∃ l, l < m ∧ v = [0, 0, 0, l]
  | [], _ => Or.inl rfl
  | [a], h => by
    have := h.1; have : a = 0 := by omega
    subst this; simp
  | [a, b], h => by
    have := h.1; have := h.2.1; have : a = 0 := by omega
    have : b = 0 := by omega
    subst_vars; simp
  | [a, b, c], h => by
    have := h.1; have := h.2.1; have := h.2.2.1; have : a = 0 := by omega
    have : b = 0 := by omega
    have : c = 0 := by omega
    subst_vars; simp
  | [a, b, c, l], h => by
    have := h.1; have := h.2.1; have := h.2.2.1; have : a = 0 := by omega
    have : b = 0 := by omega
    have : c = 0 := by omega
    subst_vars; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨l, h.2.2.2.1, rfl⟩)))
  | _ :: _ :: _ :: _ :: _ :: _, h => h.2.2.2.2.elim

theorem broom_size (m : ℕ) : size [1, 1, 1, m] = m + 4 := by simp only [size]; ring

/-- a labeling of the broom from the labels of the path and of the leaves -/
def bf (r a b c : ℤ) (L : ℕ → ℤ) : List ℕ → ℤ
  | [] => r
  | [_] => a
  | [_, _] => b
  | [_, _, _] => c
  | [_, _, _, l] => L l
  | _ => 0

theorem broom_good {m : ℕ} {r a b c : ℤ} {L : ℕ → ℤ}
    (hr : 0 ≤ r ∧ r ≤ m + 3) (ha : 0 ≤ a ∧ a ≤ m + 3) (hb : 0 ≤ b ∧ b ≤ m + 3)
    (hc : 0 ≤ c ∧ c ≤ m + 3) (hL : ∀ l, l < m → 0 ≤ L l ∧ L l ≤ m + 3 ∧ L l ≠ r ∧ L l ≠ a ∧
      L l ≠ b ∧ L l ≠ c ∧ |L l - c| ≠ |a - r| ∧ |L l - c| ≠ |b - a| ∧ |L l - c| ≠ |c - b|)
    (d : r ≠ a ∧ r ≠ b ∧ r ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (e : |a - r| ≠ |b - a| ∧ |a - r| ≠ |c - b| ∧ |b - a| ≠ |c - b|)
    (iL : ∀ l l', l < m → l' < m → L l = L l' → l = l')
    (iE : ∀ l l', l < m → l' < m → |L l - c| = |L l' - c| → l = l') :
    Good [1, 1, 1, m] (bf r a b c L) := by
  have es : ((size [1, 1, 1, m] : ℕ) : ℤ) = m + 4 := by rw [broom_size]; push_cast; ring
  have d1 : ([0] : List ℕ).dropLast = [] := rfl
  have d2 : ([0, 0] : List ℕ).dropLast = [0] := rfl
  have d3 : ([0, 0, 0] : List ℕ).dropLast = [0, 0] := rfl
  have d4 : ∀ l, ([0, 0, 0, l] : List ℕ).dropLast = [0, 0, 0] := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases broom_cases hv with rfl | rfl | rfl | rfl | ⟨l, hl, rfl⟩ <;> simp only [bf]
    · omega
    · omega
    · omega
    · omega
    · exact (hL l hl).1
  · intro v hv; rw [es]
    rcases broom_cases hv with rfl | rfl | rfl | rfl | ⟨l, hl, rfl⟩ <;> simp only [bf]
    · omega
    · omega
    · omega
    · omega
    · have := (hL l hl).2.1; omega
  · intro u v hu hv h
    rcases broom_cases hu with rfl | rfl | rfl | rfl | ⟨l, hl, rfl⟩ <;>
    rcases broom_cases hv with rfl | rfl | rfl | rfl | ⟨l', hl', rfl⟩ <;>
    simp only [bf] at h <;> first
      | rfl
      | (exfalso; omega)
      | (exfalso; have := hL l hl; omega)
      | (exfalso; have := hL l' hl'; omega)
      | rw [iL l l' hl hl' h]
  · intro u v hu hv nu nv h
    rcases broom_cases hu with rfl | rfl | rfl | rfl | ⟨l, hl, rfl⟩ <;>
    rcases broom_cases hv with rfl | rfl | rfl | rfl | ⟨l', hl', rfl⟩ <;>
    simp only [bf, d1, d2, d3, d4] at h <;> first
      | rfl
      | exact absurd rfl nu
      | exact absurd rfl nv
      | exact absurd h e.1
      | exact absurd h e.2.1
      | exact absurd h e.2.2
      | exact absurd h.symm e.1
      | exact absurd h.symm e.2.1
      | exact absurd h.symm e.2.2
      | exact absurd h (hL l hl).2.2.2.2.2.2.1
      | exact absurd h (hL l hl).2.2.2.2.2.2.2.1
      | exact absurd h (hL l hl).2.2.2.2.2.2.2.2
      | exact absurd h.symm (hL l' hl').2.2.2.2.2.2.1
      | exact absurd h.symm (hL l' hl').2.2.2.2.2.2.2.1
      | exact absurd h.symm (hL l' hl').2.2.2.2.2.2.2.2
      | rw [iE l l' hl hl' h]

/-- zero at a leaf and the largest label at the centre -/
theorem broom_leaf (m : ℕ) (hm : 1 ≤ m) : ∃ f, Good [1, 1, 1, m] f ∧ f [0, 0, 0, 0] = 0 ∧
    f [0, 0, 0] = size [1, 1, 1, m] - 1 := by
  refine ⟨bf (m + 1) (m + 2) m (m + 3) (fun l => l), broom_good ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, rfl, ?_⟩
  any_goals abs_omega
  · rw [broom_size]; simp only [bf]; push_cast; ring

/-- zero at the root and the largest label at its child -/
theorem broom_root (m : ℕ) (hm : 1 ≤ m) : ∃ f, Good [1, 1, 1, m] f ∧ f [] = 0 ∧
    f [0] = size [1, 1, 1, m] - 1 := by
  refine ⟨bf 0 (m + 3) 1 (m + 2) (fun l => l + 2), broom_good ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, rfl, ?_⟩
  any_goals abs_omega
  · rw [broom_size]; simp only [bf]; push_cast; ring

/-- zero at the remaining vertex, from two numbers `a, b` with
`{a, |a - b|} = {q - a, q - b}` -/
theorem broom_mid (m : ℕ) (h : 3 ∣ m + 3 ∨ 4 ∣ m + 3) (hm : 1 ≤ m) :
    ∃ f, Good [1, 1, 1, m] f ∧ f [0, 0] = 0 := by
  -- `x < y` are the two labels on the path
  have gen : ∀ x y a r : ℤ, 0 < x → x < y → y < m + 3 →
      ((a = x ∧ r = y) ∨ (a = y ∧ r = x)) →
      ((a = m + 3 - x ∧ y - x = m + 3 - y) ∨ (a = m + 3 - y ∧ y - x = m + 3 - x)) →
      ∃ f, Good [1, 1, 1, m] f ∧ f [0, 0] = 0 := by
    intro x y a r h1 h2 h3 h4 h5
    refine ⟨bf r a 0 (m + 3) (fun l => if (l : ℤ) + 1 < x then l + 1 else
      if (l : ℤ) + 2 < y then l + 2 else l + 3), broom_good ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, rfl⟩
    any_goals abs_omega
  rcases h with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact gen t (2 * t) (2 * t) t (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact gen (2 * t) (3 * t) (2 * t) (3 * t) (by omega) (by omega) (by omega) (by omega) (by omega)

end SymmetricTrees
