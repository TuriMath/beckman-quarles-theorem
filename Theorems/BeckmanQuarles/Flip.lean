import Mathlib

/-!
# Beckman–Quarles: linear algebra behind the "flip" lemma
-/

namespace TuriMath.BeckmanQuarles

open Module Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma inner_sum_sum_eq {m : ℕ} (c : Fin m → E) (a b : Fin m → ℝ) :
    inner ℝ (∑ i, a i • c i) (∑ j, b j • c j) =
      ∑ i, ∑ j, a i * b j * inner ℝ (c i) (c j) := by
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A family with the same Gram matrix as a linearly independent family is independent. -/
lemma linearIndependent_of_gram {m : ℕ} {c c' : Fin m → E} (hc : LinearIndependent ℝ c)
    (hg : ∀ i j, inner ℝ (c i) (c j) = inner ℝ (c' i) (c' j)) : LinearIndependent ℝ c' := by
  rw [Fintype.linearIndependent_iff] at hc ⊢
  intro g hg0
  apply hc g
  have h1 : inner ℝ (∑ i, g i • c i) (∑ i, g i • c i) = 0 := by
    rw [inner_sum_sum_eq]
    simp_rw [hg]
    rw [← inner_sum_sum_eq, hg0, inner_zero_left]
  exact inner_self_eq_zero.mp h1

/-- If `z ∈ span c`, `z' ∈ span c'`, the Gram matrices agree and `z`, `z'` have the same inner
products with the families, then `‖z‖ = ‖z'‖`. -/
lemma norm_eq_of_gram {m : ℕ} {c c' : Fin m → E}
    (hg : ∀ i j, inner ℝ (c i) (c j) = inner ℝ (c' i) (c' j)) {z z' : E}
    (hz : z ∈ span ℝ (Set.range c)) (hz' : z' ∈ span ℝ (Set.range c'))
    (hi : ∀ i, inner ℝ z (c i) = inner ℝ z' (c' i)) : ‖z‖ = ‖z'‖ := by
  obtain ⟨α, rfl⟩ := mem_span_range_iff_exists_fun ℝ |>.mp hz
  obtain ⟨β, rfl⟩ := mem_span_range_iff_exists_fun ℝ |>.mp hz'
  set y := ∑ i, β i • c i with hy
  have hyc : ∀ j, inner ℝ y (c j) = inner ℝ (∑ i, α i • c i) (c j) := by
    intro j
    rw [hi j, hy]
    simp only [sum_inner, real_inner_smul_left, hg]
  have hyz : y = ∑ i, α i • c i := by
    have : inner ℝ (y - ∑ i, α i • c i) (y - ∑ i, α i • c i) = 0 := by
      have e : y - ∑ i, α i • c i = ∑ i, (β i - α i) • c i := by
        rw [hy, ← Finset.sum_sub_distrib]; simp [sub_smul]
      conv_lhs => arg 3; rw [e]
      simp only [inner_sum, real_inner_smul_right, inner_sub_left, hyc, sub_self,
        Finset.sum_const_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp this)
  have key : inner ℝ (∑ i, β i • c' i) (∑ i, β i • c' i) =
      inner ℝ (∑ i, α i • c i) (∑ i, α i • c i) := by
    conv_lhs => arg 3; skip
    calc inner ℝ (∑ i, β i • c' i) (∑ i, β i • c' i)
        = ∑ i, β i * inner ℝ (∑ j, α j • c j) (c i) := by
          simp only [inner_sum, real_inner_smul_right, hi]
      _ = inner ℝ (∑ j, α j • c j) y := by
          simp only [hy, inner_sum, real_inner_smul_right]
      _ = _ := by rw [hyz]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at key
  have h1 := norm_nonneg (∑ i, β i • c' i)
  have h2 := norm_nonneg (∑ i, α i • c i)
  nlinarith [sq_nonneg (‖∑ i, β i • c' i‖ - ‖∑ i, α i • c i‖),
    sq_nonneg (‖∑ i, β i • c' i‖ + ‖∑ i, α i • c i‖)]

/-- In a space of dimension `m + 1`, if `v ≠ v'` have equal norms and `v - v'` is orthogonal
to `m` independent vectors `c i`, then `v + v'` lies in their span. -/
lemma add_mem_span_of_mirror {m : ℕ} [FiniteDimensional ℝ E] (hdim : finrank ℝ E = m + 1)
    {c : Fin m → E} (hc : LinearIndependent ℝ c) {v v' : E}
    (horth : ∀ i, inner ℝ (v - v') (c i) = 0) (hn : ‖v‖ = ‖v'‖) (hne : v ≠ v') :
    v + v' ∈ span ℝ (Set.range c) := by
  set w := v - v' with hw
  have hw0 : w ≠ 0 := sub_ne_zero.mpr hne
  have hwspan : w ∉ span ℝ (Set.range c) := by
    intro hmem
    obtain ⟨a, ha⟩ := mem_span_range_iff_exists_fun ℝ |>.mp hmem
    have : inner ℝ w w = 0 := by
      conv_lhs => arg 3; rw [← ha]
      simp [inner_sum, real_inner_smul_right, horth]
    exact hw0 (inner_self_eq_zero.mp this)
  let g : Option (Fin m) → E := fun o => o.elim w c
  have hg : LinearIndependent ℝ g := by
    rw [linearIndependent_option]
    exact ⟨hc, hwspan⟩
  have htop := hg.span_eq_top_of_card_eq_finrank' (by simp [hdim])
  have hmem : v + v' ∈ span ℝ (Set.range g) := by rw [htop]; trivial
  obtain ⟨b, hb⟩ := mem_span_range_iff_exists_fun ℝ |>.mp hmem
  rw [Fintype.sum_option] at hb
  simp only [g, Option.elim] at hb
  have hinner : inner ℝ (v + v') w = 0 := by
    rw [hw, inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hn, real_inner_comm v v']
    ring
  have horth' : ∀ i, inner ℝ (c i) w = 0 := fun i => by rw [real_inner_comm]; exact horth i
  have hb0 : b none = 0 := by
    rw [← hb, inner_add_left, real_inner_smul_left, sum_inner] at hinner
    simp only [real_inner_smul_left, horth', mul_zero, Finset.sum_const_zero,
      add_zero] at hinner
    rcases mul_eq_zero.mp hinner with h | h
    · exact h
    · exact absurd (inner_self_eq_zero.mp h) hw0
  rw [← hb, hb0, zero_smul, zero_add]
  exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)

/-- `f` preserves the distance `r`: every pair at distance `r` is mapped to a pair at
distance `r`. -/
def Pres {X : Type*} [MetricSpace X] (f : X → X) (r : ℝ) : Prop :=
  ∀ p q : X, dist p q = r → dist (f p) (f q) = r

lemma pres_zero {X : Type*} [MetricSpace X] (f : X → X) : Pres f 0 := by
  intro p q h
  rw [dist_eq_zero.mp h, dist_self]

lemma inner_eq_dist (p q o : E) :
    inner ℝ (p - o) (q - o) = (dist p o ^ 2 + dist q o ^ 2 - dist p q ^ 2) / 2 := by
  have h := norm_sub_sq_real (p - o) (q - o)
  rw [show p - o - (q - o) = p - q by abel] at h
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, h]
  ring

/-- **Flip lemma.** Let `a 0, …, a m` be points of a space of dimension `m + 1` whose difference
vectors `a (i+1) - a 0` are independent, and let `x, x'` have the same distances to every `a i`.
If `f` preserves all distances among the `a i` and from `x` to the `a i`, then `f x = f x'` or
`f` preserves the distance from `x` to `x'`. -/
lemma flip [FiniteDimensional ℝ E] {m : ℕ} (hdim : finrank ℝ E = m + 1) (f : E → E)
    (a : Fin (m + 1) → E) (hc : LinearIndependent ℝ (fun i : Fin m => a i.succ - a 0))
    (x x' : E) (hxx : ∀ i, dist x (a i) = dist x' (a i))
    (hPa : ∀ i j, Pres f (dist (a i) (a j))) (hPx : ∀ i, Pres f (dist x (a i))) :
    f x = f x' ∨ dist (f x) (f x') = dist x x' := by
  by_cases hx : x = x'
  · left; rw [hx]
  by_cases hfx : f x = f x'
  · left; exact hfx
  right
  set c : Fin m → E := fun i => a i.succ - a 0 with hcdef
  set c' : Fin m → E := fun i => f (a i.succ) - f (a 0) with hc'def
  have hda : ∀ i j, dist (f (a i)) (f (a j)) = dist (a i) (a j) := fun i j => hPa i j _ _ rfl
  have hdx : ∀ i, dist (f x) (f (a i)) = dist x (a i) := fun i => hPx i _ _ rfl
  have hdx' : ∀ i, dist (f x') (f (a i)) = dist x (a i) := fun i =>
    hPx i _ _ (hxx i).symm
  have hgram : ∀ i j, inner ℝ (c i) (c j) = inner ℝ (c' i) (c' j) := by
    intro i j
    simp only [hcdef, hc'def, inner_eq_dist, hda]
  have hc' : LinearIndependent ℝ c' := linearIndependent_of_gram hc hgram
  -- domain
  have hu : ∀ i, inner ℝ (x - a 0) (c i) = inner ℝ (x' - a 0) (c i) := by
    intro i; simp only [hcdef, inner_eq_dist, hxx]
  have hdom := add_mem_span_of_mirror hdim hc (v := x - a 0) (v' := x' - a 0)
    (fun i => by rw [inner_sub_left, hu i, sub_self])
    (by rw [← dist_eq_norm, ← dist_eq_norm, hxx])
    (fun h => hx (sub_left_injective h))
  -- image
  have hv : ∀ i, inner ℝ (f x - f (a 0)) (c' i) = inner ℝ (x - a 0) (c i) := by
    intro i; simp only [hcdef, hc'def, inner_eq_dist, hdx, hda]
  have hv' : ∀ i, inner ℝ (f x' - f (a 0)) (c' i) = inner ℝ (x - a 0) (c i) := by
    intro i; simp only [hcdef, hc'def, inner_eq_dist, hdx', hda]
  have him := add_mem_span_of_mirror hdim hc' (v := f x - f (a 0)) (v' := f x' - f (a 0))
    (fun i => by rw [inner_sub_left, hv i, hv' i, sub_self])
    (by rw [← dist_eq_norm, ← dist_eq_norm, hdx, hdx'])
    (fun h => hfx (sub_left_injective h))
  have hnorm := norm_eq_of_gram hgram hdom him (fun i => by
    rw [inner_add_left, inner_add_left, hv, hv', hu])
  have e1 : dist (f x) (f x') = ‖(f x - f (a 0)) - (f x' - f (a 0))‖ := by
    rw [dist_eq_norm]; congr 1; abel
  have e2 : dist x x' = ‖(x - a 0) - (x' - a 0)‖ := by
    rw [dist_eq_norm]; congr 1; abel
  have n1 : ‖f x - f (a 0)‖ = dist x (a 0) := by rw [← dist_eq_norm, hdx]
  have n2 : ‖f x' - f (a 0)‖ = dist x (a 0) := by rw [← dist_eq_norm, hdx']
  have n3 : ‖x - a 0‖ = dist x (a 0) := by rw [← dist_eq_norm]
  have n4 : ‖x' - a 0‖ = dist x (a 0) := by rw [← dist_eq_norm, hxx]
  have p1 := parallelogram_law_with_norm ℝ (f x - f (a 0)) (f x' - f (a 0))
  have p2 := parallelogram_law_with_norm ℝ (x - a 0) (x' - a 0)
  rw [n1, n2, ← hnorm] at p1
  rw [n3, n4] at p2
  have hsq : dist (f x) (f x') ^ 2 = dist x x' ^ 2 := by
    rw [e1, e2]; nlinarith
  have := dist_nonneg (x := f x) (y := f x')
  have := dist_nonneg (x := x) (y := x')
  nlinarith [sq_nonneg (dist (f x) (f x') - dist x x'), sq_nonneg (dist (f x) (f x') + dist x x')]

end TuriMath.BeckmanQuarles
