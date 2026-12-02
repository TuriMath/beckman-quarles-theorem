# Proof plan for `main` (Euler, 2026-12-02; no Lean written yet)

Write Pres(r) := ∀ p q, dist p q = r → dist (f p) (f q) = r. Pres(1) is the hypothesis.

## 1. Finish (needs only: Pres(r) for a dense set of r > 0)
* Upper bound: for |pq| = δ and r ∈ Pres with 2r ≥ δ pick z with |pz| = |zq| = r, so
  |f p f q| ≤ 2r. Dense ⇒ |f p f q| ≤ δ.
* Lower bound: put w on the ray p→q with |pw| = r := δ+σ ∈ Pres; |f q f w| ≤ |qw| = σ, so
  |f p f q| ≥ r − σ = δ. Hence Isometry. No fixed-point argument needed.

## 2. Flip lemma (general d)
Simplex a_1..a_d (affinely independent, all pairwise distances in Pres), x with |x a_i| ∈ Pres,
x' = reflection of x in aff(a_i). Then f x, f x' both lie in the 2-point set of points with the
given distances to the f a_i (these are mirror images), so |f x f x'| ∈ {0, |x x'|}.
Exclude 0: choose z with |zx| = 1, |zx'| = t := |xx'|; if f x = f x' then
|f z f x'| = 1, but pairs at distance t are again flip pairs so |f z f x'| ∈ {0,t}; hence t = 1.
Conclusion: Pres(|xx'|) (when t ≠ 1; t = 1 is the hypothesis).
Regular base of side s, apex distance ρ: t² = 4ρ² − κ s², κ = 2(d−1)/d  (requires 4ρ² > κ s²).

## 3. Dense set, d ≥ 3 (D0² = 2(d+1)/d)
* ρ ∈ Pres ⇒ ρ·D0 ∈ Pres (s = ρ = apex).  ρ, ρD0 ∈ Pres ⇒ 2ρ/d ∈ Pres (s = ρD0, apex ρ).
* So Pres ⊇ {(2/d)^a D0^b}; log-ratio irrational since (d+1)^n 2^{2m+n} = d^{2m+n} is impossible
  (d, d+1 coprime). Multiplicatively dense ⇒ dense.

## 4. Dense set, d = 2 (D0 = √3; isosceles-only closure stays in ℤ, so one non-isosceles flip is needed)
All steps are scalings of any ρ ∈ Pres (triangle sides ρ·(…)):
* ρ → √3ρ (equilateral);  ρ, √3ρ → √(11/3)ρ (sides ρ, √3ρ, √3ρ, base √3ρ);
  ρ, √(11/3)ρ → ρ/√3 (sides ρ, ρ, √(11/3)ρ, base √(11/3)ρ);  ρ → √11 ρ (base ρ, apex √3ρ twice).
* Then Pres ⊇ {3^{a/2} 11^{b/2} : a ∈ ℤ, b ∈ ℕ}, dense since 3^a ≠ 11^b.
(Checked numerically in /tmp: 1/3 first appears from (1,1,11/3).)

## 5. Lean infrastructure still to write
(a) points with equal distance data to d affinely independent points are equal or mirror
(coordinates; images stay independent because Gram matrices agree); (b) existence of z for
given triangle (planar construction in ℝ^d, d ≥ 2); (c) existence of a regular (d−1)-simplex of
side s and apex at height h in ℝ^d (explicit coordinates); (d) density argument (Kronecker-type
for ℕ-combos of a negative and positive irrational-ratio pair, or elementary pigeonhole).
Estimated size: ≥ 1500 lines. Suggest splitting into sub-lemma PRs in Theorems/BeckmanQuarles/.
