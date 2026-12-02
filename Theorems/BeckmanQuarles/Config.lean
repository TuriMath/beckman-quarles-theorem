import Theorems.BeckmanQuarles.Metric

/-!
# Beckman–Quarles: explicit flip configurations in `ℝ^d`
-/

namespace TuriMath.BeckmanQuarles

open Module

lemma dist_toLp_sum {n : ℕ} (u v : Fin n → ℝ) :
    dist (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 v) =
      Real.sqrt (∑ k, (u k - v k) ^ 2) := by
  rw [EuclideanSpace.dist_eq]; simp [Real.dist_eq, sq_abs]

/-- **Regular flip.** In `ℝ^(m+1)`, `m ≥ 1`: base = regular simplex with `m + 1` vertices and
side `s`, apex pair at distance `ρ` from every base vertex. If `f` preserves `s` and `ρ`,
then on pairs at distance `t = √(4ρ² - 2ms²/(m+1))` it either collapses or preserves. -/
lemma regular_dich {m : ℕ} (f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (hdisc : (m : ℝ) * s ^ 2 < 2 * (m + 1) * ρ ^ 2)
    (hPs : Pres f s) (hPρ : Pres f ρ) :
    ∀ p q, dist p q = Real.sqrt (4 * ρ ^ 2 - 2 * m * s ^ 2 / (m + 1)) →
      f p = f q ∨ dist (f p) (f q) = Real.sqrt (4 * ρ ^ 2 - 2 * m * s ^ 2 / (m + 1)) := by
  set σ := s / Real.sqrt 2 with hσ
  have hσ2 : σ ^ 2 = s ^ 2 / 2 := by rw [hσ, div_pow, Real.sq_sqrt (by norm_num)]
  have hσ0 : 0 < σ := by positivity
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  set R := Real.sqrt ((m + 1) * ρ ^ 2 - m * σ ^ 2) with hR
  have hR2 : R ^ 2 = (m + 1) * ρ ^ 2 - m * σ ^ 2 := Real.sq_sqrt (by rw [hσ2]; nlinarith)
  set a : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun i => WithLp.toLp 2 (fun k => if k = i then σ else 0) with ha
  have hx : ∀ e : ℝ, ∀ i, dist (WithLp.toLp 2 (fun _ => (σ + e * R) / (m + 1)) :
      EuclideanSpace ℝ (Fin (m + 1))) (a i) =
        Real.sqrt (((m + 1) * ((σ + e * R) / (m + 1)) ^ 2 - 2 * ((σ + e * R) / (m + 1)) * σ
          + σ ^ 2)) := by
    intro e i
    rw [ha, dist_toLp_sum]
    congr 1
    have : ∀ k, ((σ + e * R) / (m + 1) - if k = i then σ else 0) ^ 2 =
        ((σ + e * R) / (m + 1)) ^ 2 - (if k = i then 2 * ((σ + e * R) / (m + 1)) * σ - σ ^ 2
          else 0) := by
      intro k; split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hxρ : ∀ e : ℝ, e ^ 2 = 1 → ∀ i, dist (WithLp.toLp 2 (fun _ => (σ + e * R) / (m + 1)) :
      EuclideanSpace ℝ (Fin (m + 1))) (a i) = ρ := by
    intro e he i
    rw [hx e i]
    have : (m + 1) * ((σ + e * R) / (m + 1)) ^ 2 - 2 * ((σ + e * R) / (m + 1)) * σ + σ ^ 2
        = ρ ^ 2 := by
      field_simp
      have : e ^ 2 * R ^ 2 = R ^ 2 := by rw [he, one_mul]
      nlinarith [hR2]
    rw [this, Real.sqrt_sq hρ.le]
  set x0 : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (fun _ => (σ + 1 * R) / (m + 1))
  set x1 : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (fun _ => (σ + (-1) * R) / (m + 1))
  have hd01 : dist x0 x1 = Real.sqrt (4 * ρ ^ 2 - 2 * m * s ^ 2 / (m + 1)) := by
    simp only [x0, x1]
    rw [dist_toLp_sum]
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    linear_combination 4 * hR2 - 4 * (m : ℝ) * hσ2
  have haa : ∀ i j, Pres f (dist (a i) (a j)) := by
    intro i j
    by_cases hij : i = j
    · rw [hij, dist_self]; exact pres_zero f
    · have : dist (a i) (a j) = s := by
        rw [ha, dist_toLp_sum]
        have : ∀ k : Fin (m + 1), ((if k = i then σ else 0) - if k = j then σ else 0) ^ 2 =
            (if k = i then σ ^ 2 else 0) + (if k = j then σ ^ 2 else 0) := by
          intro k
          by_cases h1 : k = i <;> by_cases h2 : k = j
          · exact absurd (h1.symm.trans h2) hij
          all_goals simp [h1, h2, hij, Ne.symm hij]
        simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [show σ ^ 2 + σ ^ 2 = s ^ 2 by rw [hσ2]; ring, Real.sqrt_sq hs.le]
      rw [this]; exact hPs
  have hc : LinearIndependent ℝ (fun i : Fin m => a i.succ - a 0) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) => v j.succ) hg
    simp only [ha] at this
    simp [Fin.succ_ne_zero, Fin.succ_inj] at this
    rcases this with h | h
    · exact h
    · exact absurd h hσ0.ne'
  have hdich := dich_of_config (by simp) f a hc x0 x1
    (fun i => by rw [hxρ 1 (by norm_num) i, hxρ (-1) (by norm_num) i]) haa
    (fun i => by rw [hxρ 1 (by norm_num) i]; exact hPρ)
  rw [hd01] at hdich
  exact hdich

end TuriMath.BeckmanQuarles
