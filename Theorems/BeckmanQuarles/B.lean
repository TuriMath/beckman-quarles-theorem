import Mathlib

/-!
# Beckman–Quarles theorem: statement B (Gauss, Formalizer B)

Elementary phrasing: points of `d`-dimensional Euclidean space are coordinate
vectors `Fin d → ℝ`, and Euclidean distance is handled through its square,
`∑ i, (p i - q i) ^ 2`. (Distances are nonnegative, so `dist = 1 ↔ dist² = 1`
and `dist a b = dist p q ↔ dist² a b = dist² p q`.) We deliberately avoid
`EuclideanSpace`, `dist` and `Isometry` here.

Source mapping (issue TuriMath/beckman-quarles-theorem#1, Wikipedia quote):
* "a `d`-dimensional Euclidean space"            ↦ `Fin d → ℝ` with `sqDist`
* "the Euclidean plane or a higher-dimensional
   Euclidean space" (fails on the real line)    ↦ `2 ≤ d`
* "Let `f` be a function … to itself"            ↦ `f : (Fin d → ℝ) → (Fin d → ℝ)`, no
                                                   other assumption (single-valued only,
                                                   per Hilbert's scope note)
* "for every pair of points `p` and `q` that are
   at unit distance from each other"             ↦ `∀ p q, sqDist p q = 1 → …`
* "`f(p)` and `f(q)` are also at unit distance"  ↦ `… → sqDist (f p) (f q) = 1`
* "Then `f` must be an isometry: it is a
   one-to-one function"                          ↦ `Function.Injective f`
* "that preserves distances between all pairs
   of points"                                    ↦ `∀ p q, sqDist (f p) (f q) = sqDist p q`
-/

namespace TuriMath.BeckmanQuarles.B

/-- Squared Euclidean distance between two points of `ℝ^d`, in coordinates. -/
def sqDist {d : ℕ} (p q : Fin d → ℝ) : ℝ := ∑ i, (p i - q i) ^ 2

/-- **Beckman–Quarles.** In `ℝ^d` with `d ≥ 2`, every map sending points at unit
distance to points at unit distance is one-to-one and preserves all distances. -/
def Statement : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∀ f : (Fin d → ℝ) → (Fin d → ℝ),
      (∀ p q : Fin d → ℝ, sqDist p q = 1 → sqDist (f p) (f q) = 1) →
        Function.Injective f ∧ ∀ p q : Fin d → ℝ, sqDist (f p) (f q) = sqDist p q

/-! ## Sanity section -/

/-- The hypotheses can all hold at once: `d = 2` and `f = id`. -/
example : 2 ≤ (2 : ℕ) ∧
    ∀ p q : Fin 2 → ℝ, sqDist p q = 1 → sqDist (id p) (id q) = 1 :=
  ⟨le_rfl, fun _ _ h => h⟩

/-- A non-trivial map satisfying the hypothesis: the translation by `(3, -1)` in the plane. -/
example : ∀ p q : Fin 2 → ℝ, sqDist p q = 1 →
    sqDist (p + ![3, -1]) (q + ![3, -1]) = 1 := by
  intro p q h
  simpa [sqDist] using h

/-- Concrete case: `(0,0)` and `(1,0)` are at unit distance (`1² + 0² = 1`). -/
example : sqDist (![0, 0] : Fin 2 → ℝ) ![1, 0] = 1 := by
  simp [sqDist, Fin.sum_univ_two]

/-- Concrete case: `(0,0)` and `(3,4)` are at distance 5, i.e. squared distance `9 + 16 = 25`. -/
example : sqDist (![0, 0] : Fin 2 → ℝ) ![3, 4] = 25 := by
  simp [sqDist, Fin.sum_univ_two]; norm_num

/-- The hypothesis is not vacuous: scaling by 2 breaks it at `(0,0)`, `(1,0)`
(`2² + 0² = 4 ≠ 1`). -/
example : ¬ ∀ p q : Fin 2 → ℝ, sqDist p q = 1 →
    sqDist ((2 : ℝ) • p) ((2 : ℝ) • q) = 1 := by
  intro h
  have := h ![0, 0] ![1, 0] (by simp [sqDist, Fin.sum_univ_two])
  simp [sqDist, Fin.sum_univ_two] at this
  norm_num at this

/-- `d ≥ 2` is needed (the source: false on the real line). For `d = 1`, the map
`x ↦ ⌊x⌋` preserves unit distances but is not one-to-one (`0` and `1/2` both go to `0`). -/
example : ¬ (∀ f : (Fin 1 → ℝ) → (Fin 1 → ℝ),
      (∀ p q : Fin 1 → ℝ, sqDist p q = 1 → sqDist (f p) (f q) = 1) →
        Function.Injective f ∧ ∀ p q : Fin 1 → ℝ, sqDist (f p) (f q) = sqDist p q) := by
  intro h
  let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ => (⌊x 0⌋ : ℝ)
  have hf : ∀ p q : Fin 1 → ℝ, sqDist p q = 1 → sqDist (f p) (f q) = 1 := by
    intro p q hpq
    simp only [sqDist, Fin.sum_univ_one, f] at hpq ⊢
    have hpq' : (p 0 - q 0 - 1) * (p 0 - q 0 + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp hpq' with h1 | h1
    · have : p 0 = q 0 + 1 := by linarith
      rw [this, Int.floor_add_one]; push_cast; ring
    · have : p 0 = q 0 - 1 := by linarith
      rw [this, Int.floor_sub_one]; push_cast; ring
  have hinj := (h f hf).1
  have hfx : f (fun _ => (0 : ℝ)) = f (fun _ => (1 / 2 : ℝ)) := by
    funext i
    simp only [f]
    norm_num [Int.floor_eq_iff]
  have h2 := congrFun (@hinj (fun _ => (0 : ℝ)) (fun _ => (1 / 2 : ℝ)) hfx) 0
  norm_num at h2

end TuriMath.BeckmanQuarles.B
