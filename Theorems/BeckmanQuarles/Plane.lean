import Theorems.BeckmanQuarles.Rules

/-!
# Beckman–Quarles: the extra rules needed in the plane
-/

namespace TuriMath.BeckmanQuarles

open Module

local notation "E2" => EuclideanSpace ℝ (Fin (1 + 1))

/-- Non-isosceles flip in the plane: `ρ, √3 ρ ↦ √(11/3) ρ`. -/
lemma rule_B (f : E2 → E2) {ρ : ℝ} (hρ : 0 < ρ) (h1 : Pres f ρ)
    (h3 : Pres f (Real.sqrt 3 * ρ)) : Pres f (Real.sqrt (11 / 3) * ρ) := by
  set u := ρ / Real.sqrt 12 with hu
  have hu2 : u ^ 2 = ρ ^ 2 / 12 := by rw [hu, div_pow, Real.sq_sqrt (by norm_num)]
  have hu0 : 0 < u := by positivity
  set w := Real.sqrt 11 * u with hw
  have hw2 : w ^ 2 = 11 * u ^ 2 := by rw [hw, mul_pow, Real.sq_sqrt (by norm_num)]
  have s3 : (Real.sqrt 3 * ρ) ^ 2 = 3 * ρ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have s11 : (Real.sqrt (11 / 3) * ρ) ^ 2 = 11 / 3 * ρ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  let a : Fin (1 + 1) → E2 := ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![6 * u, 0]]
  let x0 : E2 := WithLp.toLp 2 ![u, w]
  let x1 : E2 := WithLp.toLp 2 ![u, -w]
  have d00 : dist x0 (a 0) = ρ := by
    simp only [x0, a, Matrix.cons_val_zero]
    rw [dist_toLp_sum, sqrt_eq_of_sq hρ.le]
    simp [Fin.sum_univ_two]; nlinarith
  have d01 : dist x0 (a 1) = Real.sqrt 3 * ρ := by
    show dist (WithLp.toLp 2 ![u, w] : E2) (WithLp.toLp 2 ![6 * u, 0]) = _
    rw [dist_toLp_sum]; apply sqrt_eq_of_sq (by positivity); rw [s3]
    simp [Fin.sum_univ_two]; nlinarith
  have d10 : dist x1 (a 0) = ρ := by
    simp only [x1, a, Matrix.cons_val_zero]
    rw [dist_toLp_sum, sqrt_eq_of_sq hρ.le]
    simp [Fin.sum_univ_two]; nlinarith
  have d11 : dist x1 (a 1) = Real.sqrt 3 * ρ := by
    show dist (WithLp.toLp 2 ![u, -w] : E2) (WithLp.toLp 2 ![6 * u, 0]) = _
    rw [dist_toLp_sum]; apply sqrt_eq_of_sq (by positivity); rw [s3]
    simp [Fin.sum_univ_two]; nlinarith
  have da : dist (a 0) (a 1) = Real.sqrt 3 * ρ := by
    show dist (WithLp.toLp 2 ![0, 0] : E2) (WithLp.toLp 2 ![6 * u, 0]) = _
    rw [dist_toLp_sum]; apply sqrt_eq_of_sq (by positivity); rw [s3]
    simp [Fin.sum_univ_two]; nlinarith
  have dx : dist x0 x1 = Real.sqrt (11 / 3) * ρ := by
    show dist (WithLp.toLp 2 ![u, w] : E2) (WithLp.toLp 2 ![u, -w]) = _
    rw [dist_toLp_sum]; apply sqrt_eq_of_sq (by positivity); rw [s11]
    simp [Fin.sum_univ_two]; nlinarith
  have hxx : ∀ i, dist x0 (a i) = dist x1 (a i) := by
    intro i; fin_cases i
    · simp only [Fin.zero_eta]; rw [d00, d10]
    · simp only [Fin.mk_one]; rw [d01, d11]
  have haa : ∀ i j, Pres f (dist (a i) (a j)) := by
    intro i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, dist_self]; exact pres_zero f
    · simp only [Fin.zero_eta, Fin.mk_one]; rw [da]; exact h3
    · simp only [Fin.zero_eta, Fin.mk_one]; rw [dist_comm, da]; exact h3
    · simp only [Fin.mk_one, dist_self]; exact pres_zero f
  have hc : LinearIndependent ℝ (fun i : Fin 1 => a i.succ - a 0) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    have := congrArg (fun v : E2 => v 0) hg
    simp [a, Fin.sum_univ_one] at this
    simp only [Fin.zero_eta]
    rcases this with h | h
    · exact h
    · exact absurd h hu0.ne'
  have hdich := dich_of_config (by simp) f a hc x0 x1 hxx haa (fun i => by
    fin_cases i
    · simp only [Fin.zero_eta]; rw [d00]; exact h1
    · simp only [Fin.mk_one]; rw [d01]; exact h3)
  rw [dx] at hdich
  have hgt : 1 < Real.sqrt (11 / 3) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact pres_of_dich (by simp) (by positivity) hdich h1 hρ (by nlinarith)
    (by intro h'; nlinarith)

/-- Isosceles flip in the plane: `ρ, √(11/3) ρ ↦ √(1/3) ρ`. -/
lemma rule_C (f : E2 → E2) {ρ : ℝ} (hρ : 0 < ρ) (h1 : Pres f ρ)
    (h11 : Pres f (Real.sqrt (11 / 3) * ρ)) : Pres f (Real.sqrt (1 / 3) * ρ) := by
  have s11 : (Real.sqrt (11 / 3) * ρ) ^ 2 = 11 / 3 * ρ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have s1 : (Real.sqrt (1 / 3) * ρ) ^ 2 = 1 / 3 * ρ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hlt : Real.sqrt (1 / 3) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hgt : 1 / 2 < Real.sqrt (1 / 3) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine pres_regular (m := 1) le_rfl f (by positivity) hρ ?_ h11 h1 (by positivity) ?_ h1 hρ
    (by nlinarith) (by intro h'; nlinarith)
  · push_cast; nlinarith [sq_pos_of_pos hρ]
  · push_cast; rw [s11, s1]; ring

end TuriMath.BeckmanQuarles
