import Mathlib

/-!
# Beckman–Quarles theorem — statement A (Noether)

Source (TuriMath/beckman-quarles-theorem#1, quoting Wikipedia, "Beckman–Quarles theorem";
F. S. Beckman and D. A. Quarles Jr., Proc. Amer. Math. Soc. 4 (1953) 810–815).
Scope per the issue: single-valued functions only.
-/

namespace TuriMath.BeckmanQuarles.A

/-- **Beckman–Quarles.** A map of `ℝ^d` (`d ≥ 2`) to itself that preserves unit distance
is an isometry.

Mapping from the source quote to the Lean:
* "a `d`-dimensional Euclidean space" ↦ `EuclideanSpace ℝ (Fin d)`, i.e. `ℝ^d` with the
  Euclidean (L²) distance `dist`; `d : ℕ`.
* "the Euclidean plane or a higher-dimensional Euclidean space" ↦ `2 ≤ d`
  (the source notes the theorem fails for the real line, `d = 1`).
* "Let `f` be a function … from [the space] to itself" ↦ `f : E → E`, arbitrary: no continuity,
  injectivity or surjectivity assumed. (Multivalued case out of scope, per the issue.)
* "for every pair of points `p` and `q` that are at unit distance from each other" ↦
  `∀ p q, dist p q = 1 → …`
* "… `f(p)` and `f(q)` are also at unit distance from each other" ↦ `dist (f p) (f q) = 1`.
* "Then `f` must be an isometry: it is a one-to-one function that preserves distances between
  all pairs of points" ↦ `Isometry f` (Mathlib's definition; on a metric space it is equivalent
  to `∀ p q, dist (f p) (f q) = dist p q` by `isometry_iff_dist_eq`, and one-to-one follows by
  `Isometry.injective`).
-/
def Statement : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∀ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (∀ p q : EuclideanSpace ℝ (Fin d), dist p q = 1 → dist (f p) (f q) = 1) →
        Isometry f

/-! ## Sanity section

The hypotheses are `2 ≤ d` and unit-distance preservation of `f`. They hold together,
e.g. for `d = 2` and `f = id`; and the unit-distance hypothesis is not vacuous: in `ℝ^2`
there really are points at distance `1`. -/

example : (2 : ℕ) ≤ 2 ∧
    ∀ p q : EuclideanSpace ℝ (Fin 2), dist p q = 1 → dist (id p) (id q) = 1 :=
  ⟨le_rfl, fun _ _ h => h⟩

/-- Non-vacuity of the hypothesis: `ℝ^2` contains two points at unit distance. -/
example : ∃ p q : EuclideanSpace ℝ (Fin 2), dist p q = 1 := by
  refine ⟨EuclideanSpace.single 0 1, 0, ?_⟩
  rw [dist_zero_right, EuclideanSpace.single, PiLp.norm_single, norm_one]

/-- The conclusion is the expected one: an isometry of `ℝ^d` preserves every distance. -/
example (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Isometry f ↔ ∀ p q, dist (f p) (f q) = dist p q :=
  isometry_iff_dist_eq

end TuriMath.BeckmanQuarles.A
