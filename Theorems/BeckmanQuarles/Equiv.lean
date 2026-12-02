import Mathlib
import Theorems.BeckmanQuarles.A
import Theorems.BeckmanQuarles.B

namespace TuriMath.BeckmanQuarles

open EuclideanSpace

/-- Distance in `ℝ^d` is the square root of the coordinate sum of squares. -/
lemma dist_toLp {d : ℕ} (p q : Fin d → ℝ) :
    dist (WithLp.toLp 2 p : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 q) =
      Real.sqrt (B.sqDist p q) := by
  rw [EuclideanSpace.dist_eq]; simp [B.sqDist, Real.dist_eq, sq_abs]

lemma sqDist_eq_one_iff {d : ℕ} (p q : Fin d → ℝ) :
    B.sqDist p q = 1 ↔
      dist (WithLp.toLp 2 p : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 q) = 1 := by
  rw [dist_toLp, Real.sqrt_eq_one]

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro h d hd f hf
    have hI := h d hd (fun p => WithLp.toLp 2 (f p.ofLp)) (by
      intro p q hpq
      have := hf p.ofLp q.ofLp ((sqDist_eq_one_iff _ _).2 hpq)
      exact (sqDist_eq_one_iff _ _).1 this)
    have key : ∀ p q : Fin d → ℝ, B.sqDist (f p) (f q) = B.sqDist p q := by
      intro p q
      have := hI.dist_eq (WithLp.toLp 2 p) (WithLp.toLp 2 q)
      simp only [dist_toLp] at this
      exact (Real.sqrt_inj (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)).1 this
    refine ⟨fun p q hpq => ?_, key⟩
    have := key p q
    rw [hpq] at this
    have h0 : B.sqDist p q = 0 := by
      rw [← this]; unfold B.sqDist; simp
    unfold B.sqDist at h0
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at h0
    funext i
    have := h0 i (Finset.mem_univ _)
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    linarith
  · intro h d hd f hf
    obtain ⟨_, hd2⟩ := h d hd (fun p => (f (WithLp.toLp 2 p)).ofLp) (by
      intro p q hpq
      exact (sqDist_eq_one_iff _ _).2 (hf _ _ ((sqDist_eq_one_iff _ _).1 hpq)))
    refine Isometry.of_dist_eq fun p q => ?_
    have := hd2 p.ofLp q.ofLp
    have e1 := dist_toLp (f p).ofLp (f q).ofLp
    have e2 := dist_toLp p.ofLp q.ofLp
    simp only [WithLp.toLp_ofLp] at e1 e2 
    rw [e1, e2, this]

end TuriMath.BeckmanQuarles
