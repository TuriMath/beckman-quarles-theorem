import Theorems.BeckmanQuarles.Config
import Theorems.BeckmanQuarles.Density

/-!
# Beckman–Quarles: ratio rules for preserved distances
-/

namespace TuriMath.BeckmanQuarles

open Module

variable {m : ℕ}

local notation "E" m => EuclideanSpace ℝ (Fin (m + 1))

lemma sqrt_eq_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x = y ^ 2) : Real.sqrt x = y := by
  rw [h, Real.sqrt_sq hy]

/-- Regular flip with exclusion. -/
lemma pres_regular (hm : 1 ≤ m) (f : (E m) → (E m)) {s ρ t r : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    (hdisc : (m : ℝ) * s ^ 2 < 2 * (m + 1) * ρ ^ 2) (hPs : Pres f s) (hPρ : Pres f ρ)
    (ht : 0 ≤ t) (hteq : 4 * ρ ^ 2 - 2 * m * s ^ 2 / (m + 1) = t ^ 2)
    (hPr : Pres f r) (hr0 : 0 < r) (hr2 : r ≤ 2 * t) (hrt : r ≠ t) : Pres f t := by
  have hdich := regular_dich f hs hρ hdisc hPs hPρ
  rw [sqrt_eq_of_sq ht hteq] at hdich
  have ht0 : 0 < t := by
    rcases ht.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hr2; linarith
  exact pres_of_dich (by simp; omega) ht0 hdich hPr hr0 hr2 hrt

/-- The ratio `D = √(2(m+2)/(m+1))` (regular simplex flipped over a facet). -/
noncomputable def D (m : ℕ) : ℝ := Real.sqrt (2 * (m + 2) / (m + 1))

lemma D_sq (m : ℕ) : D m ^ 2 = 2 * (m + 2) / (m + 1) := Real.sq_sqrt (by positivity)

lemma D_pos (m : ℕ) : 0 < D m := Real.sqrt_pos.mpr (by positivity)

lemma one_lt_D (m : ℕ) : 1 < D m := by
  rw [D, Real.lt_sqrt (by norm_num), one_pow, lt_div_iff₀ (by positivity)]
  linarith

lemma D_lt_two (hm : 1 ≤ m) : D m < 2 := by
  rw [D, Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by positivity)]
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

/-- Rule D: `ρ ↦ D ρ`. -/
lemma rule_D (hm : 1 ≤ m) (f : (E m) → (E m)) {ρ : ℝ} (hρ : 0 < ρ) (h : Pres f ρ) :
    Pres f (D m * ρ) := by
  have hD := one_lt_D m
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  refine pres_regular hm f hρ hρ ?_ h h (by positivity) ?_ h hρ ?_ ?_
  · have : (0 : ℝ) ≤ m := by positivity
    nlinarith [sq_pos_of_pos hρ]
  · rw [mul_pow, D_sq]; field_simp; ring
  · nlinarith
  · intro h'; nlinarith

lemma rule_D_pow (hm : 1 ≤ m) (f : (E m) → (E m)) (j : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (h : Pres f ρ) : Pres f (D m ^ j * ρ) :=
  pow_closure (D_pos m) (fun _ hr h => rule_D hm f hr h) j ρ hρ h

/-- Rule c (needs `D^j ≥ (m+1)/4`): `ρ ↦ (2 D^j/(m+1)) ρ`. -/
lemma rule_c (hm : 1 ≤ m) (f : (E m) → (E m)) {j : ℕ} (hj : ((m : ℝ) + 1) / 4 ≤ D m ^ j)
    (hne : 2 * D m ^ j / (m + 1) ≠ 1) {ρ : ℝ} (hρ : 0 < ρ) (h : Pres f ρ) :
    Pres f (2 * D m ^ j / (m + 1) * ρ) := by
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hDj : 0 < D m ^ j := pow_pos (D_pos m) j
  set ρ' := D m ^ j * ρ with hρ'
  have hρ'0 : 0 < ρ' := mul_pos hDj hρ
  have h1 : Pres f ρ' := rule_D_pow hm f j hρ h
  have h2 : Pres f (D m * ρ') := rule_D hm f hρ'0 h1
  have hc : 2 * D m ^ j / (m + 1) * ρ = 2 * ρ' / (m + 1) := by rw [hρ']; ring
  clear_value ρ'
  rw [hc]
  refine pres_regular hm f (mul_pos (D_pos m) hρ'0) hρ'0 ?_ h2 h1 (by positivity) ?_ h hρ ?_ ?_
  · rw [mul_pow, D_sq]
    have : (0 : ℝ) ≤ m := by positivity
    rw [show (m : ℝ) * (2 * (m + 2) / (m + 1) * ρ' ^ 2) = 2 * m * (m + 2) / (m + 1) * ρ' ^ 2 by
      ring]
    rw [show 2 * ((m : ℝ) + 1) * ρ' ^ 2 = 2 * (m + 1) ^ 2 / (m + 1) * ρ' ^ 2 by field_simp]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    apply div_lt_div_of_pos_right _ hm1
    nlinarith
  · rw [mul_pow, D_sq]; field_simp; ring
  · rw [hρ']
    have : ρ * ((m : ℝ) + 1) ≤ 4 * D m ^ j * ρ := by nlinarith
    rw [show 2 * (2 * (D m ^ j * ρ) / (m + 1)) = 4 * D m ^ j * ρ / (m + 1) by ring,
      le_div_iff₀ hm1]
    linarith
  · intro h'
    apply hne
    have : 2 * D m ^ j / (m + 1) * ρ = 1 * ρ := by rw [one_mul, hc]; exact h'.symm
    exact mul_right_cancel₀ hρ.ne' this

end TuriMath.BeckmanQuarles
