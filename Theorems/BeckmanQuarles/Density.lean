import Mathlib

/-!
# Beckman–Quarles: a density lemma for multiplicatively independent ratios
-/

namespace TuriMath.BeckmanQuarles

lemma pow_closure {P : ℝ → Prop} {g : ℝ} (hg : 0 < g) (hc : ∀ r, 0 < r → P r → P (g * r)) :
    ∀ a : ℕ, ∀ r, 0 < r → P r → P (g ^ a * r) := by
  intro a
  induction a with
  | zero => intro r _ h; simpa using h
  | succ n ih =>
    intro r hr h
    rw [pow_succ, mul_assoc]
    exact ih _ (mul_pos hg hr) (hc r hr h)

/-- If `P 1` holds and `P` is closed under multiplication by `g₁ > 1` and by `g₂ ∈ (0,1)`,
where no positive power of `g₁` times a power of `g₂` is `1`, then `P` holds on a dense subset
of `(0, ∞)`. -/
lemma dense_of_gens {P : ℝ → Prop} (h1 : P 1) {g₁ g₂ : ℝ} (hg₁ : 1 < g₁) (hg₂ : 0 < g₂)
    (hg₂' : g₂ < 1) (hind : ∀ a b : ℕ, 0 < a → g₁ ^ a * g₂ ^ b ≠ 1)
    (hc₁ : ∀ r, 0 < r → P r → P (g₁ * r)) (hc₂ : ∀ r, 0 < r → P r → P (g₂ * r)) :
    ∀ x y : ℝ, 0 < x → x < y → ∃ r, x < r ∧ r < y ∧ P r := by
  intro x y hx hxy
  have hg₁0 : 0 < g₁ := by linarith
  have hP : ∀ a b : ℕ, P (g₁ ^ a * g₂ ^ b) := by
    intro a b
    have := pow_closure hg₁0 hc₁ a (g₂ ^ b) (pow_pos hg₂ b)
      (by simpa using pow_closure hg₂ hc₂ b 1 one_pos h1)
    exact this
  set α := Real.log g₁ with hα
  set β := -Real.log g₂ with hβ
  have hα0 : 0 < α := Real.log_pos hg₁
  have hβ0 : 0 < β := by rw [hβ, neg_pos]; exact Real.log_neg hg₂ hg₂'
  have hexp : ∀ a b : ℕ, Real.exp (a * α - b * β) = g₁ ^ a * g₂ ^ b := by
    intro a b
    rw [hα, hβ, sub_eq_add_neg, neg_mul_eq_mul_neg, neg_neg, Real.exp_add,
      Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hg₁0, Real.exp_log hg₂]
  -- it suffices to hit `(log x, log y)` with some `a α - b β`
  suffices H : ∃ a b : ℕ, Real.log x < a * α - b * β ∧ a * α - b * β < Real.log y by
    obtain ⟨a, b, h1, h2⟩ := H
    refine ⟨g₁ ^ a * g₂ ^ b, ?_, ?_, hP a b⟩
    · rw [← hexp, ← Real.exp_log hx]; exact Real.exp_lt_exp.mpr h1
    · rw [← hexp, ← Real.exp_log (by linarith : 0 < y)]; exact Real.exp_lt_exp.mpr h2
  set X := Real.log x
  set Y := Real.log y
  have hXY : X < Y := Real.log_lt_log hx hxy
  -- Dirichlet approximation
  obtain ⟨n, hn⟩ := exists_nat_gt (β / (Y - X))
  have hn0 : 0 < n + 1 := Nat.succ_pos n
  obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (α / β) hn0
  have hsmall : β / ((n + 1 : ℕ) + 1 : ℝ) < Y - X := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by linarith)] at hn
    push_cast; nlinarith
  have hj0 : 0 ≤ j := by
    have h1 : (1 : ℝ) / ((n + 1 : ℕ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast; linarith
    have h2 : (0 : ℝ) < k * (α / β) := mul_pos (by exact_mod_cast hk0) (div_pos hα0 hβ0)
    have h3 := (abs_le.mp hjk).2
    have : (-1 : ℝ) < j := by linarith
    exact_mod_cast (show (-1 : ℤ) < j by exact_mod_cast this)
  lift j to ℕ using hj0
  lift k to ℕ using hk0.le
  set η := (k : ℝ) * α - j * β with hη
  have hηabs : |η| < Y - X := by
    have : η = β * (k * (α / β) - j) := by rw [hη]; field_simp
    rw [this, abs_mul, abs_of_pos hβ0]
    calc β * |↑↑k * (α / β) - ↑↑j| ≤ β * (1 / ((n + 1 : ℕ) + 1)) := by
          apply mul_le_mul_of_nonneg_left _ hβ0.le
          exact_mod_cast hjk
      _ = β / ((n + 1 : ℕ) + 1) := by ring
      _ < Y - X := hsmall
  have hη0 : η ≠ 0 := by
    intro h0
    apply hind k j (by exact_mod_cast hk0)
    have : Real.exp ((k : ℝ) * α - j * β) = 1 := by rw [← hη, h0, Real.exp_zero]
    rwa [hexp] at this
  rcases lt_or_gt_of_ne hη0 with hneg | hpos
  · -- step down from above
    set η' := -η
    have hη'0 : 0 < η' := by simp [η', hneg]
    obtain ⟨P, hP⟩ := exists_nat_gt (Y / α)
    have hPα : Y < P * α := by rwa [div_lt_iff₀ hα0] at hP
    set N := ⌊(P * α - Y) / η'⌋₊ + 1
    have hN1 : P * α - Y < N * η' := by
      have := Nat.lt_floor_add_one ((P * α - Y) / η')
      rw [div_lt_iff₀ hη'0] at this; push_cast [N]; linarith
    have hN2 : (N : ℝ) * η' ≤ P * α - Y + η' := by
      have := Nat.floor_le (show 0 ≤ (P * α - Y) / η' by
        exact div_nonneg (by linarith) hη'0.le)
      rw [le_div_iff₀ hη'0] at this
      push_cast [N]; nlinarith
    refine ⟨P + N * k, N * j, ?_, ?_⟩
    · have : ((P + N * k : ℕ) : ℝ) * α - ((N * j : ℕ) : ℝ) * β = P * α - N * η' := by
        simp only [η', hη]; push_cast; ring
      rw [this]
      have : |η| = η' := by simp [η', abs_of_neg hneg]
      linarith
    · have : ((P + N * k : ℕ) : ℝ) * α - ((N * j : ℕ) : ℝ) * β = P * α - N * η' := by
        simp only [η', hη]; push_cast; ring
      rw [this]; linarith
  · -- step up from below
    obtain ⟨P, hP⟩ := exists_nat_gt (-X / β)
    have hPβ : -X < P * β := by rwa [div_lt_iff₀ hβ0] at hP
    set N := ⌊(X + P * β) / η⌋₊ + 1
    have hN1 : X + P * β < N * η := by
      have := Nat.lt_floor_add_one ((X + P * β) / η)
      rw [div_lt_iff₀ hpos] at this; push_cast [N]; linarith
    have hN2 : (N : ℝ) * η ≤ X + P * β + η := by
      have := Nat.floor_le (show 0 ≤ (X + P * β) / η by
        exact div_nonneg (by linarith) hpos.le)
      rw [le_div_iff₀ hpos] at this
      push_cast [N]; nlinarith
    refine ⟨N * k, N * j + P, ?_, ?_⟩
    · have : ((N * k : ℕ) : ℝ) * α - ((N * j + P : ℕ) : ℝ) * β = N * η - P * β := by
        simp only [hη]; push_cast; ring
      rw [this]; linarith
    · have : ((N * k : ℕ) : ℝ) * α - ((N * j + P : ℕ) : ℝ) * β = N * η - P * β := by
        simp only [hη]; push_cast; ring
      rw [this]
      have : |η| = η := abs_of_pos hpos
      linarith

end TuriMath.BeckmanQuarles
