import Theorems.BeckmanQuarles.A
import Theorems.BeckmanQuarles.Plane

/-!
# Beckman–Quarles theorem: proof

Outline (see `Flip.lean`, `Metric.lean`, `Config.lean`, `Rules.lean`, `Plane.lean`,
`Density.lean`):
1. *Flip lemma*: if `f` preserves the edge lengths of a facet-simplex and the distances from an
   apex to it, then `f` collapses or preserves the distance between the apex and its mirror image.
2. *Exclusion*: a collapse is impossible when some smaller preserved distance exists.
3. Ratio rules: preserved distances are closed under multiplication by two multiplicatively
   independent ratios `g₁ > 1 > g₂`, so (starting from `1`) a dense set is preserved.
4. *Finish*: preserving a dense set of distances forces `f` to be an isometry
   (triangle inequality from above and below).
-/

namespace TuriMath.BeckmanQuarles

open Module

/-- Generators in the plane are independent: `(11/3)^a (1/3)^b ≠ 1` for `a > 0`. -/
lemma plane_indep (a b : ℕ) (ha : 0 < a) :
    Real.sqrt (11 / 3) ^ a * Real.sqrt (1 / 3) ^ b ≠ 1 := by
  intro h
  have h2 := congrArg (· ^ 2) h
  simp only [one_pow, mul_pow, ← pow_mul] at h2
  rw [mul_comm a 2, mul_comm b 2, pow_mul, pow_mul, Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by norm_num), div_pow, div_pow, one_pow, div_mul_div_comm,
    div_eq_one_iff_eq (by positivity), ← pow_add, mul_one] at h2
  have hN : (11 : ℕ) ^ a = 3 ^ (a + b) := by exact_mod_cast h2
  have h3 : 3 ∣ 11 ^ a := hN ▸ dvd_pow_self 3 (by omega)
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
  norm_num at this

/-- Generators in dimension `m + 1 ≥ 3` are independent. -/
lemma high_indep {m : ℕ} (j a b : ℕ) (ha : 0 < a) :
    D m ^ a * (2 * D m ^ j / (m + 1)) ^ b ≠ 1 := by
  intro h
  set q : ℝ := 2 * (m + 2) / (m + 1) with hq
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have h2 := congrArg (· ^ 2) h
  simp only [one_pow, mul_pow, div_pow, ← pow_mul] at h2
  have hDsq : ∀ n : ℕ, D m ^ (2 * n) = q ^ n := fun n => by rw [pow_mul, D_sq]
  rw [show j * b * 2 = 2 * (j * b) by ring, show a * 2 = 2 * a by ring] at h2
  simp only [hDsq] at h2
  have h3 : q ^ a * (2 ^ (b * 2) * q ^ (j * b)) = ((m : ℝ) + 1) ^ (b * 2) := by
    have hne : ((m : ℝ) + 1) ^ (b * 2) ≠ 0 := by positivity
    rw [mul_div_assoc'] at h2
    rwa [div_eq_one_iff_eq hne] at h2
  have key : (2 * ((m : ℝ) + 2)) ^ (a + j * b) * 4 ^ b = ((m : ℝ) + 1) ^ (a + j * b + 2 * b) := by
    have hq' : q ^ (a + j * b) = (2 * ((m : ℝ) + 2)) ^ (a + j * b) / ((m : ℝ) + 1) ^ (a + j * b) := by
      rw [hq, div_pow]
    have h4 : (4 : ℝ) ^ b = 2 ^ (b * 2) := by rw [pow_mul']; norm_num
    have h5 : q ^ (a + j * b) * 4 ^ b = ((m : ℝ) + 1) ^ (b * 2) := by
      rw [pow_add, h4]; linear_combination h3
    rw [hq'] at h5
    rw [pow_add ((m : ℝ) + 1), mul_comm 2 b]
    field_simp at h5
    linear_combination h5
  have hN : (2 * (m + 2)) ^ (a + j * b) * 4 ^ b = (m + 1) ^ (a + j * b + 2 * b) := by
    exact_mod_cast key
  have hdvd : m + 2 ∣ (m + 1) ^ (a + j * b + 2 * b) := by
    rw [← hN]
    exact dvd_mul_of_dvd_left (dvd_pow (dvd_mul_left _ _) (by omega)) _
  have hcop : Nat.Coprime (m + 2) ((m + 1) ^ (a + j * b + 2 * b)) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_self_add_left (m := m + 1) (n := 1)).mpr
      (Nat.coprime_one_left _))
  have := Nat.Coprime.eq_one_of_dvd hcop hdvd
  omega

theorem main : A.Statement := by
  intro d hd f hf
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hP1 : Pres f 1 := hf
  have hfin : 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by simp; omega
  apply isometry_of_dense hfin
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm2
  · -- the plane
    have hD : D 1 = Real.sqrt 3 := by rw [D]; norm_num
    have hc1 : ∀ r, 0 < r → Pres f r → Pres f (Real.sqrt (11 / 3) * r) := fun r hr h =>
      rule_B f hr h (by rw [← hD]; exact rule_D le_rfl f hr h)
    refine dense_of_gens hP1 (g₁ := Real.sqrt (11 / 3)) (g₂ := Real.sqrt (1 / 3)) ?_ ?_ ?_
      plane_indep hc1 (fun r hr h => rule_C f hr h (hc1 r hr h))
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · positivity
    · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  · -- dimension at least 3
    classical
    have hm1 : (0 : ℝ) < m + 1 := by positivity
    have hex : ∃ j : ℕ, ((m : ℝ) + 1) / 4 ≤ D m ^ j := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (((m : ℝ) + 1) / 4) (one_lt_D m)
      exact ⟨n, hn.le⟩
    set j := Nat.find hex with hjdef
    have hj : ((m : ℝ) + 1) / 4 ≤ D m ^ j := Nat.find_spec hex
    have hc_lt : 2 * D m ^ j / (m + 1) < 1 := by
      rw [div_lt_one hm1]
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · rw [h0, pow_zero]
        have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
        linarith
      · obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have hmin : ¬ (((m : ℝ) + 1) / 4 ≤ D m ^ i) := Nat.find_min hex (by omega)
        push Not at hmin
        rw [hi, pow_succ]
        have := D_lt_two hm
        have := pow_pos (D_pos m) i
        nlinarith
    have hc_pos : 0 < 2 * D m ^ j / (m + 1) := by
      have := pow_pos (D_pos m) j
      positivity
    exact dense_of_gens hP1 (one_lt_D m) hc_pos hc_lt (fun a b ha => high_indep j a b ha)
      (fun r hr h => rule_D hm f hr h)
      (fun r hr h => rule_c hm f hj hc_lt.ne hr h)

end TuriMath.BeckmanQuarles
