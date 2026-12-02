import Theorems.BeckmanQuarles.Flip

/-!
# Beckman–Quarles: metric tools (transport, triangles, exclusion, density finish)
-/

namespace TuriMath.BeckmanQuarles

open Module Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Any pair can be moved onto any other pair at the same distance by an isometry. -/
lemma exists_isometry_pair (x0 x1 p q : E) (h : dist x0 x1 = dist p q) :
    ∃ T : E → E, Isometry T ∧ T x0 = p ∧ T x1 = q := by
  have hn : ‖x1 - x0‖ = ‖q - p‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm, h, dist_comm]
  let R := reflection (ℝ ∙ ((x1 - x0) - (q - p)))ᗮ
  refine ⟨fun z => p + R (z - x0), ?_, ?_, ?_⟩
  · refine Isometry.of_dist_eq fun a b => ?_
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub,
      LinearIsometryEquiv.norm_map]
    congr 1; abel
  · simp
  · simp only [R]
    rw [reflection_sub hn]; abel

lemma pres_comp {f T : E → E} (hT : Isometry T) {r : ℝ} (h : Pres f r) : Pres (f ∘ T) r :=
  fun p q hpq => h _ _ (by rw [hT.dist_eq]; exact hpq)

/-- A unit vector orthogonal to a given vector, in dimension at least 2. -/
lemma exists_unit_orth (hd : 2 ≤ finrank ℝ E) (v : E) :
    ∃ e : E, ‖e‖ = 1 ∧ inner ℝ v e = 0 := by
  have h1 : finrank ℝ (ℝ ∙ v) ≤ 1 := by
    by_cases hv : v = 0
    · rw [hv, span_singleton_eq_bot.mpr rfl, finrank_bot]; norm_num
    · rw [finrank_span_singleton hv]
  have h2 := (ℝ ∙ v).finrank_add_finrank_orthogonal
  have hpos : 0 < finrank ℝ (ℝ ∙ v)ᗮ := by omega
  have hne : (ℝ ∙ v)ᗮ ≠ ⊥ := by
    intro hb; rw [hb, finrank_bot] at hpos; exact lt_irrefl _ hpos
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨(‖u‖⁻¹) • u, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
  · rw [real_inner_smul_right]
    have := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu
    rw [this, mul_zero]

/-- Triangles exist: given `p ≠ q` and lengths satisfying the triangle inequalities. -/
lemma exists_triangle (hd : 2 ≤ finrank ℝ E) {p q : E} (hpq : p ≠ q) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : |a - b| ≤ dist p q) (h2 : dist p q ≤ a + b) :
    ∃ z, dist z p = a ∧ dist z q = b := by
  set δ := dist p q with hδ
  have hδ0 : 0 < δ := dist_pos.mpr hpq
  obtain ⟨e, he1, he0⟩ := exists_unit_orth hd (q - p)
  set α := (a ^ 2 - b ^ 2 + δ ^ 2) / (2 * δ) with hα
  have hab := abs_le.mp h1
  have hαa : α ^ 2 ≤ a ^ 2 := by
    rw [hα, div_pow, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ b - a + δ) (by linarith : 0 ≤ b + a - δ))
      (mul_nonneg (by linarith : 0 ≤ a + δ - b) (by linarith : 0 ≤ a + δ + b))]
  set β := Real.sqrt (a ^ 2 - α ^ 2) with hβ
  have hβ2 : β ^ 2 = a ^ 2 - α ^ 2 := Real.sq_sqrt (by linarith)
  have hqp : ‖q - p‖ = δ := by rw [hδ, dist_comm, dist_eq_norm]
  set z := p + (α / δ) • (q - p) + β • e
  have hnorm : ∀ s : ℝ, ‖s • (q - p) + β • e‖ ^ 2 = (s * δ) ^ 2 + β ^ 2 := by
    intro s
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, he0,
      hqp, he1, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [mul_zero, mul_one]
    rw [mul_pow, sq_abs, sq_abs]; ring
  refine ⟨z, ?_, ?_⟩
  · have e1 : z - p = (α / δ) • (q - p) + β • e := by simp only [z]; abel
    have := hnorm (α / δ)
    rw [← e1, ← dist_eq_norm] at this
    have hz : dist z p ^ 2 = a ^ 2 := by
      rw [this, hβ2]; field_simp; ring
    nlinarith [dist_nonneg (x := z) (y := p), sq_nonneg (dist z p - a), sq_nonneg (dist z p + a)]
  · have e1 : z - q = (α / δ - 1) • (q - p) + β • e := by simp only [z]; module
    have := hnorm (α / δ - 1)
    rw [← e1, ← dist_eq_norm] at this
    have hz : dist z q ^ 2 = b ^ 2 := by
      rw [this, hβ2, hα]; field_simp; ring
    nlinarith [dist_nonneg (x := z) (y := q), sq_nonneg (dist z q - b), sq_nonneg (dist z q + b)]

/-- Exclusion: a dichotomy at distance `t` becomes preservation, given a preserved
`r ∈ (0, 2t]` with `r ≠ t`. -/
lemma pres_of_dich (hd : 2 ≤ finrank ℝ E) {f : E → E} {t r : ℝ} (ht : 0 < t)
    (hdich : ∀ p q : E, dist p q = t → f p = f q ∨ dist (f p) (f q) = t)
    (hr : Pres f r) (hr0 : 0 < r) (hr2 : r ≤ 2 * t) (hrt : r ≠ t) : Pres f t := by
  intro p q hpq
  rcases hdich p q hpq with h | h
  · exfalso
    have hne : p ≠ q := by rintro rfl; rw [dist_self] at hpq; linarith
    obtain ⟨z, hz1, hz2⟩ := exists_triangle hd hne hr0.le ht.le
      (by rw [hpq, abs_le]; constructor <;> linarith) (by rw [hpq]; linarith)
    have e1 := hr z p hz1
    rcases hdich z q hz2 with h2 | h2
    · rw [h, ← h2, dist_self] at e1; linarith
    · rw [h, h2] at e1; exact hrt e1.symm
  · exact h

/-- Dichotomy at `dist x0 x1` from a flip configuration. -/
lemma dich_of_config {m : ℕ} (hdim : finrank ℝ E = m + 1) (f : E → E)
    (a : Fin (m + 1) → E) (hc : LinearIndependent ℝ (fun i : Fin m => a i.succ - a 0))
    (x0 x1 : E) (hxx : ∀ i, dist x0 (a i) = dist x1 (a i))
    (hPa : ∀ i j, Pres f (dist (a i) (a j))) (hPx : ∀ i, Pres f (dist x0 (a i))) :
    ∀ p q : E, dist p q = dist x0 x1 → f p = f q ∨ dist (f p) (f q) = dist x0 x1 := by
  intro p q hpq
  obtain ⟨T, hT, h0, h1⟩ := exists_isometry_pair x0 x1 p q hpq.symm
  have := flip hdim (f ∘ T) a hc x0 x1 hxx (fun i j => pres_comp hT (hPa i j))
    (fun i => pres_comp hT (hPx i))
  simpa [Function.comp, h0, h1] using this

/-- **Finish.** If `f` preserves a dense set of distances, it is an isometry. -/
lemma isometry_of_dense (hd : 2 ≤ finrank ℝ E) {f : E → E}
    (hdense : ∀ a b : ℝ, 0 < a → a < b → ∃ r, a < r ∧ r < b ∧ Pres f r) : Isometry f := by
  have upper : ∀ p q : E, dist (f p) (f q) ≤ dist p q := by
    intro p q
    by_cases hpq : p = q
    · rw [hpq, dist_self, dist_self]
    have hδ : 0 < dist p q := dist_pos.mpr hpq
    by_contra hlt
    push Not at hlt
    set ε := dist (f p) (f q) - dist p q
    obtain ⟨r, hr1, hr2, hr⟩ := hdense (dist p q / 2) (dist p q / 2 + ε / 4) (by linarith)
      (by linarith)
    obtain ⟨z, hz1, hz2⟩ := exists_triangle hd hpq (a := r) (b := r) (by linarith) (by linarith)
      (by rw [sub_self, abs_zero]; exact dist_nonneg) (by linarith)
    have := dist_triangle (f p) (f z) (f q)
    rw [dist_comm (f p) (f z), hr z p hz1, hr z q hz2] at this
    linarith
  refine Isometry.of_dist_eq fun p q => le_antisymm (upper p q) ?_
  by_cases hpq : p = q
  · rw [hpq, dist_self, dist_self]
  have hδ : 0 < dist p q := dist_pos.mpr hpq
  obtain ⟨r, hr1, -, hr⟩ := hdense (dist p q) (dist p q + 1) hδ (by linarith)
  have hr0 : 0 < r := by linarith
  set w := p + (r / dist p q) • (q - p)
  have hqp : ‖q - p‖ = dist p q := by rw [dist_comm, dist_eq_norm]
  have hpw : dist p w = r := by
    rw [dist_comm, dist_eq_norm, show w - p = (r / dist p q) • (q - p) by simp [w],
      norm_smul, hqp, Real.norm_eq_abs, abs_of_pos (div_pos hr0 hδ)]
    field_simp
  have hqw : dist q w = r - dist p q := by
    rw [dist_comm, dist_eq_norm,
      show w - q = (r / dist p q - 1) • (q - p) by simp only [w]; module,
      norm_smul, hqp, Real.norm_eq_abs, abs_of_pos]
    · field_simp
    · rw [sub_pos, one_lt_div hδ]; exact hr1
  have h1 := hr p w hpw
  have h2 := upper q w
  have h3 := dist_triangle (f p) (f q) (f w)
  linarith

end TuriMath.BeckmanQuarles
