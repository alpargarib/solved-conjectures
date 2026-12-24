import SolvedConjectures.SymmetricTrees.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Gluing equal branches into a labeled tree. -/
namespace SymmetricTrees

def size : List ℕ → ℕ
  | [] => 1
  | k :: ks => 1 + k * size ks

/-- A graceful labeling in coordinates. -/
structure Good (ks : List ℕ) (f : List ℕ → ℤ) : Prop where
  lo : ∀ v, Valid ks v → 0 ≤ f v
  hi : ∀ v, Valid ks v → f v < size ks
  inj : ∀ u v, Valid ks u → Valid ks v → f u = f v → u = v
  edge : ∀ u v, Valid ks u → Valid ks v → u ≠ [] → v ≠ [] →
    |f u - f u.dropLast| = |f v - f v.dropLast| → u = v

theorem size_pos (ks) : 0 < size ks := by cases ks <;> simp [size]

theorem valid_nil (ks) : Valid ks [] := by cases ks <;> trivial

theorem valid_dropLast : ∀ ks v, Valid ks v → Valid ks v.dropLast
  | ks, [], _ => valid_nil ks
  | [], _ :: _, h => h.elim
  | _ :: ks, [_], _ => valid_nil _
  | _ :: ks, _ :: j :: v, h => ⟨h.1, valid_dropLast ks (j :: v) h.2⟩

theorem dropLast_ne {w : List ℕ} (h : w ≠ []) : w ≠ w.dropLast := fun e => by
  have := congrArg List.length e
  have := List.length_pos_iff.2 h
  simp at *; omega

theorem key {m a b x y : ℤ} (hx : 0 < |x|) (hx' : |x| < m) (hy' : |y| < m)
    (par : (a - b) % 2 = 0) (par' : (a + b) % 2 = 0) (h : |a * m + x| = |b * m + y|) :
    (a = b ∧ x = y) ∨ (a = -b ∧ x = -y) := by
  have hm : 0 < m := by omega
  rw [abs_lt] at hx' hy'
  have aux : ∀ t z : ℤ, 2 * t * m = z → -(2 * m) < z → z < 2 * m → t = 0 := by
    intro t z e l u
    by_contra ht
    rcases lt_or_gt_of_ne ht with h | h
    · nlinarith
    · nlinarith
  rcases abs_eq_abs.1 h with h | h
  · obtain ⟨t, ht⟩ : ∃ t, a - b = 2 * t := ⟨(a - b) / 2, by omega⟩
    have := aux t (y - x) (by rw [← ht]; linarith) (by omega) (by omega)
    left; subst this
    have : a = b := by omega
    subst this; exact ⟨rfl, by linarith⟩
  · obtain ⟨t, ht⟩ : ∃ t, a + b = 2 * t := ⟨(a + b) / 2, by omega⟩
    have := aux t (-y - x) (by rw [← ht]; linarith) (by omega) (by omega)
    right; subst this
    have : a = -b := by omega
    subst this; exact ⟨rfl, by linarith⟩

/-- Outer labels `O` on the first `r` branches and `p` more branches, all labeled
from the same pattern `g`, filling the gap `c+1, …, c+p*m`. -/
def glued (r p : ℕ) (c m : ℤ) (O g : List ℕ → ℤ) : List ℕ → ℤ
  | [] => O []
  | i :: w => if i < r then O (i :: w) else
      c + 1 + (if w.length % 2 = 0 then (i : ℤ) - r else p - 1 - ((i : ℤ) - r)) * m + g w

theorem block_inj {m b b' x x' : ℤ} (h : b * m + x = b' * m + x')
    (h0 : 0 ≤ x) (h1 : x < m) (h2 : 0 ≤ x') (h3 : x' < m) : b = b' ∧ x = x' := by
  have : b = b' := by
    by_contra hb
    rcases lt_or_gt_of_ne hb with hb | hb
    · nlinarith
    · nlinarith
  subst this; exact ⟨rfl, by linarith⟩

theorem no_mult {m a t x : ℤ} (hm : 0 < m) (h0 : 0 < |x|) (h1 : |x| < m)
    (h : |a * m + x| = t * m) : False := by
  have hx : x % m = 0 := by
    rcases abs_choice (a * m + x) with e | e <;> rw [e] at h
    · have : x = m * (t - a) := by linarith
      rw [this]; exact Int.mul_emod_right _ _
    · have : x = m * (-t - a) := by linarith
      rw [this]; exact Int.mul_emod_right _ _
  have := Int.eq_zero_of_abs_lt_dvd (Int.dvd_of_emod_eq_zero hx) h1
  rw [this] at h0; simp at h0

theorem glue {ks : List ℕ} {r p : ℕ} {c : ℤ} {O g : List ℕ → ℤ} (hg : Good ks g)
    (hub : O [] = c + 1 + g [] - size ks) (h0 : 0 ≤ O []) (hc : O [] ≤ c)
    (hcr : c ≤ r * size ks)
    (hO : ∀ i w, i < r → Valid ks w → 0 ≤ O (i :: w) ∧
      O (i :: w) < 1 + (r + p) * size ks ∧ (O (i :: w) ≤ c ∨ c + p * size ks < O (i :: w)))
    (hroot : ∀ i w, i < r → Valid ks w → O (i :: w) ≠ O [])
    (hinj : ∀ i w i' w', i < r → Valid ks w → i' < r → Valid ks w' →
      O (i :: w) = O (i' :: w') → i :: w = i' :: w')
    (hlen : ∀ i w, i < r → Valid ks w →
      p * size ks < |O (i :: w) - O (i :: w).dropLast|)
    (hedge : ∀ i w i' w', i < r → Valid ks w → i' < r → Valid ks w' →
      |O (i :: w) - O (i :: w).dropLast| = |O (i' :: w') - O (i' :: w').dropLast| →
      i :: w = i' :: w') :
    Good ((r + p) :: ks) (glued r p c (size ks) O g) := by
  have hm : (0 : ℤ) < size ks := by exact_mod_cast size_pos ks
  set m : ℤ := ((size ks : ℕ) : ℤ) with hmdef
  -- shape of the inner labels
  have inner : ∀ i w, i < r + p → ¬ i < r → Valid ks w → ∃ b : ℤ, 0 ≤ b ∧ b < p ∧
      b = (if w.length % 2 = 0 then (i : ℤ) - r else p - 1 - ((i : ℤ) - r)) ∧
      glued r p c m O g (i :: w) = c + 1 + (b * m + g w) := by
    intro i w hi hir hw
    refine ⟨_, ?_, ?_, rfl, ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · simp only [glued, ite_eq_right hir]; ring
  have range : ∀ i w, i < r + p → ¬ i < r → Valid ks w →
      c < glued r p c m O g (i :: w) ∧ glued r p c m O g (i :: w) ≤ c + p * m := by
    intro i w hi hir hw
    obtain ⟨b, b0, b1, -, e⟩ := inner i w hi hir hw
    have := hg.lo w hw
    have := hg.hi w hw
    rw [e]; constructor <;> nlinarith
  have outer : ∀ i w, i < r → glued r p c m O g (i :: w) = O (i :: w) := by
    intro i w hi; simp only [glued, ite_eq_left hi]
  have nilv : glued r p c m O g [] = O [] := rfl
  have odrop : ∀ i w, i < r → glued r p c m O g (i :: w).dropLast = O (i :: w).dropLast := by
    intro i w hi
    cases w with
    | nil => rfl
    | cons j w => exact outer i _ hi
  have hp : (0 : ℤ) ≤ p * m := by positivity
  -- lengths of the inner edges
  have rootlen : ∀ i, i < r + p → ¬ i < r →
      |glued r p c m O g [i] - glued r p c m O g [i].dropLast| = ((i : ℤ) - r + 1) * m := by
    intro i hi hir
    have : glued r p c m O g [i] - glued r p c m O g [i].dropLast = ((i : ℤ) - r + 1) * m := by
      simp only [List.dropLast_singleton, nilv, hub]
      simp only [glued, ite_eq_right hir, List.length_nil, Nat.zero_mod, ite_true]; ring
    rw [this, abs_of_nonneg]
    have : (0 : ℤ) ≤ (i : ℤ) - r + 1 := by omega
    positivity
  have intlen : ∀ i w, i < r + p → ¬ i < r → Valid ks w → w ≠ [] →
      glued r p c m O g (i :: w) - glued r p c m O g (i :: w).dropLast =
        (if w.length % 2 = 0 then 2 * ((i : ℤ) - r) - (p - 1) else (p - 1) - 2 * ((i : ℤ) - r)) * m
          + (g w - g w.dropLast) := by
    intro i w hi hir hw hne
    have hl : 0 < w.length := List.length_pos_iff.2 hne
    rw [List.dropLast_cons_of_ne_nil hne]
    simp only [glued, ite_eq_right hir, List.length_dropLast]
    by_cases hpar : w.length % 2 = 0
    · rw [ite_eq_left hpar, ite_eq_left hpar, ite_eq_right (by omega)]; ring
    · rw [ite_eq_right hpar, ite_eq_right hpar, ite_eq_left (by omega)]; ring
  have del : ∀ w, Valid ks w → w ≠ [] → 0 < |g w - g w.dropLast| ∧ |g w - g w.dropLast| < m := by
    intro w hw hne
    have hd := valid_dropLast ks w hw
    refine ⟨abs_pos.2 fun h => dropLast_ne hne (hg.inj _ _ hw hd (by linarith)), ?_⟩
    have := hg.lo w hw; have := hg.hi w hw; have := hg.lo _ hd; have := hg.hi _ hd
    rw [abs_lt]; constructor <;> linarith
  have innerle : ∀ i w, i < r + p → ¬ i < r → Valid ks w →
      |glued r p c m O g (i :: w) - glued r p c m O g (i :: w).dropLast| ≤ p * m := by
    intro i w hi hir hw
    by_cases hne : w = []
    · subst hne; rw [rootlen i hi hir]
      have : (i : ℤ) - r + 1 ≤ p := by omega
      nlinarith
    · have h1 := range i w hi hir hw
      have h2 := range i w.dropLast hi hir (valid_dropLast ks w hw)
      rw [List.dropLast_cons_of_ne_nil hne, abs_le]; constructor <;> linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (_ | ⟨i, w⟩) hv
    · exact h0
    · by_cases hir : i < r
      · rw [outer i w hir]; exact (hO i w hir hv.2).1
      · have := range i w hv.1 hir hv.2; linarith
  · have hs : ((size ((r + p) :: ks) : ℕ) : ℤ) = 1 + (r + p) * m := by
      simp only [size, hmdef]; push_cast; ring
    rintro (_ | ⟨i, w⟩) hv
    · rw [hs, nilv]; nlinarith
    · rw [hs]
      by_cases hir : i < r
      · rw [outer i w hir]; exact (hO i w hir hv.2).2.1
      · have := range i w hv.1 hir hv.2; nlinarith
  · rintro (_ | ⟨i, w⟩) (_ | ⟨i', w'⟩) hv hv' h
    · rfl
    · exfalso
      rw [nilv] at h
      by_cases hir : i' < r
      · rw [outer _ _ hir] at h; exact hroot i' w' hir hv'.2 h.symm
      · have := range i' w' hv'.1 hir hv'.2; linarith
    · exfalso
      rw [nilv] at h
      by_cases hir : i < r
      · rw [outer _ _ hir] at h; exact hroot i w hir hv.2 h
      · have := range i w hv.1 hir hv.2; linarith
    · by_cases hir : i < r <;> by_cases hir' : i' < r
      · rw [outer _ _ hir, outer _ _ hir'] at h
        exact hinj i w i' w' hir hv.2 hir' hv'.2 h
      · exfalso
        rw [outer _ _ hir] at h
        have := range i' w' hv'.1 hir' hv'.2
        have := (hO i w hir hv.2).2.2
        omega
      · exfalso
        rw [outer _ _ hir'] at h
        have := range i w hv.1 hir hv.2
        have := (hO i' w' hir' hv'.2).2.2
        omega
      · obtain ⟨b, -, -, eb, e⟩ := inner i w hv.1 hir hv.2
        obtain ⟨b', -, -, eb', e'⟩ := inner i' w' hv'.1 hir' hv'.2
        rw [e, e'] at h
        obtain ⟨hb, hx⟩ := block_inj (by linarith : b * m + g w = b' * m + g w')
          (hg.lo w hv.2) (hg.hi w hv.2) (hg.lo w' hv'.2) (hg.hi w' hv'.2)
        have hw := hg.inj w w' hv.2 hv'.2 hx
        subst hw
        have : i = i' := by rw [eb, eb'] at hb; split_ifs at hb <;> omega
        rw [this]
  · rintro (_ | ⟨i, w⟩) (_ | ⟨i', w'⟩) hv hv' hn hn' h
    · exact absurd rfl hn
    · exact absurd rfl hn
    · exact absurd rfl hn'
    · by_cases hir : i < r <;> by_cases hir' : i' < r
      · rw [outer _ _ hir, outer _ _ hir', odrop _ _ hir, odrop _ _ hir'] at h
        exact hedge i w i' w' hir hv.2 hir' hv'.2 h
      · exfalso
        have a1 := innerle i' w' hv'.1 hir' hv'.2
        have a2 := hlen i w hir hv.2
        rw [← h, outer _ _ hir, odrop _ _ hir] at a1
        linarith
      · exfalso
        have a1 := innerle i w hv.1 hir hv.2
        have a2 := hlen i' w' hir' hv'.2
        rw [h, outer _ _ hir', odrop _ _ hir'] at a1
        linarith
      · by_cases hw : w = [] <;> by_cases hw' : w' = []
        · subst hw; subst hw'
          rw [rootlen i hv.1 hir, rootlen i' hv'.1 hir'] at h
          have := mul_right_cancel₀ hm.ne' h
          have : i = i' := by omega
          rw [this]
        · exfalso
          subst hw
          obtain ⟨d1, d2⟩ := del w' hv'.2 hw'
          rw [rootlen i hv.1 hir, intlen i' w' hv'.1 hir' hv'.2 hw'] at h
          exact no_mult hm d1 d2 h.symm
        · exfalso
          subst hw'
          obtain ⟨d1, d2⟩ := del w hv.2 hw
          rw [rootlen i' hv'.1 hir', intlen i w hv.1 hir hv.2 hw] at h
          exact no_mult hm d1 d2 h
        · obtain ⟨d1, d2⟩ := del w hv.2 hw
          obtain ⟨d1', d2'⟩ := del w' hv'.2 hw'
          rw [intlen i w hv.1 hir hv.2 hw, intlen i' w' hv'.1 hir' hv'.2 hw'] at h
          have hk := key d1 d2 d2' (by split_ifs <;> omega) (by split_ifs <;> omega) h
          have hww : w = w' := hg.edge w w' hv.2 hv'.2 hw hw' (by
            rcases hk with ⟨-, e⟩ | ⟨-, e⟩
            · rw [e]
            · rw [e, abs_neg])
          subst hww
          rcases hk with ⟨e, -⟩ | ⟨-, e⟩
          · have : i = i' := by split_ifs at e <;> omega
            rw [this]
          · exfalso
            have : g w - g w.dropLast = 0 := by linarith
            rw [this] at d1; simp at d1

end SymmetricTrees
