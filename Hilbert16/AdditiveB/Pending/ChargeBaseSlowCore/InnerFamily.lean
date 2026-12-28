import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.AnchorTaylor
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerLateral
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.Pending.UniformLimitAnalytic
/-!
# Inner factors from analytic, bounded, anchor-stable families with an inner expansion

An inner factor (`AdditiveA.SlowChargeInner`) is determined by its inner function alone: analyticity on the capped domain, a uniform
bound, stability under neighbouring anchors and an optimal inner expansion give the infinite-anchor jets (limits of profile Taylor
coefficients along dyadic anchors) with all their fields. This is the content of the proved chain `exists_lateralInner`,
`innerEntry_infinite`, `innerTaylor_tendsto`, `innerJet_analytic_bound`, `innerEntry_weightedTaylor` of model (A), which uses the lateral
entries only through these four properties. Source: `06-additive.tex:978–1020`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom SlowChargeInner InnerValid)
open scoped BigOperators

/-- Cauchy's estimate for the `n`-th derivative at the centre of a disc, from a bound on its boundary circle. -/
private lemma inf_cauchy {g : ℂ → ℂ} {s M : ℝ} (n : ℕ) (hs : 0 < s)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 (2 * s)))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) s, ‖g z‖ ≤ M) :
    ‖iteratedDeriv n g 0‖ ≤ (n.factorial : ℝ) * M / s ^ n := by
  have hcl : closure (Metric.ball (0 : ℂ) s) ⊆ Metric.ball 0 (2 * s) :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hs
    ((hg.mono hcl).diffContOnCl) hM

/-- Taylor remainder of order `N` at the centre of a disc, on the half disc: the power series of a function
holomorphic on the double disc, with the coefficient bounds of `inf_cauchy`, is summed by a geometric series. -/
private lemma inf_taylor_rem {g : ℂ → ℂ} {s M : ℝ} (N : ℕ) (hs : 0 < s)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 (2 * s)))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) s, ‖g z‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ s / 2) :
    ‖g z - ∑ α ∈ Finset.range N, (iteratedDeriv α g 0 / (α.factorial : ℂ)) * z ^ α‖ ≤
      2 * M * (‖z‖ / s) ^ N := by
  have hpt : ((s : ℂ)) ∈ Metric.sphere (0 : ℂ) s := by
    simp [Metric.mem_sphere, abs_of_pos hs]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ hpt)
  have hθ0 : 0 ≤ ‖z‖ / s := div_nonneg (norm_nonneg z) hs.le
  have hθ2 : ‖z‖ / s ≤ 1 / 2 := by
    rw [div_le_iff₀ hs]; linarith
  have hzmem : z ∈ Metric.ball (0 : ℂ) (2 * s) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hsum := Complex.hasSum_taylorSeries_on_ball hg hzmem
  set a : ℕ → ℂ := fun n => ((n.factorial : ℂ))⁻¹ • (z - 0) ^ n • iteratedDeriv n g 0 with ha
  have hfin : ∑ α ∈ Finset.range N, (iteratedDeriv α g 0 / (α.factorial : ℂ)) * z ^ α =
      ∑ i ∈ Finset.range N, a i := by
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [ha, smul_eq_mul, sub_zero]
    ring
  have hterm : ∀ n : ℕ, ‖a n‖ ≤ M * (‖z‖ / s) ^ n := by
    intro n
    have hc := inf_cauchy n hs hg hM
    have hfac : (0 : ℝ) < n.factorial := by positivity
    simp only [ha, norm_smul, norm_pow, sub_zero, norm_inv, Complex.norm_natCast]
    have hnorm : ‖iteratedDeriv n g 0‖ ≤ (n.factorial : ℝ) * M / s ^ n := hc
    calc ((n.factorial : ℝ))⁻¹ * (‖z‖ ^ n * ‖iteratedDeriv n g 0‖)
        ≤ ((n.factorial : ℝ))⁻¹ * (‖z‖ ^ n * ((n.factorial : ℝ) * M / s ^ n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm (by positivity)) (by positivity)
      _ = M * (‖z‖ / s) ^ n := by
          rw [div_pow]
          field_simp
  have htail := (hasSum_nat_add_iff' N).mpr hsum
  have hgeo := (hasSum_geometric_of_lt_one hθ0 (by linarith : ‖z‖ / s < 1)).mul_left (M * (‖z‖ / s) ^ N)
  have hbd := htail.norm_le_of_bounded hgeo (fun n => by
    calc ‖a (n + N)‖ ≤ M * (‖z‖ / s) ^ (n + N) := hterm _
      _ = M * (‖z‖ / s) ^ N * (‖z‖ / s) ^ n := by ring)
  have hsub : g z - ∑ α ∈ Finset.range N, (iteratedDeriv α g 0 / (α.factorial : ℂ)) * z ^ α =
      g z - ∑ i ∈ Finset.range N, a i := by rw [hfin]
  rw [hsub]
  refine hbd.trans ?_
  have h2 : (1 - ‖z‖ / s)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hpow : 0 ≤ M * (‖z‖ / s) ^ N := mul_nonneg hM0 (pow_nonneg hθ0 N)
  calc M * (‖z‖ / s) ^ N * (1 - ‖z‖ / s)⁻¹ ≤ M * (‖z‖ / s) ^ N * 2 :=
        mul_le_mul_of_nonneg_left h2 hpow
    _ = 2 * M * (‖z‖ / s) ^ N := by ring

/-- A polynomial factor is absorbed by half of an exponential decay rate. -/
private lemma inf_poly_exp {P c : ℝ} (hP : 0 < P) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 ≤ X →
      (1 + X) ^ P * Real.exp (-c * X) ≤ C * Real.exp (-(c / 2) * X) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + 2 * P / c := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = c / (2 * P) := ⟨_, rfl⟩
  have hPne : P ≠ 0 := hP.ne'
  have hcne : c ≠ 0 := hc.ne'
  have hM1 : 1 ≤ M := by
    rw [hM]
    have : 0 ≤ 2 * P / c := by positivity
    linarith
  have hMpos : 0 < M := by linarith
  have hMε : M * ε = 1 + ε := by
    rw [hM, hε]; field_simp; ring
  refine ⟨M ^ P, Real.rpow_pos_of_pos hMpos P, fun X hX => ?_⟩
  have h1 : 1 + X ≤ M * Real.exp (ε * X) := by
    have h2 : ε * X + 1 ≤ Real.exp (ε * X) := by linarith [Real.add_one_le_exp (ε * X)]
    have hεX : 0 ≤ ε * X := mul_nonneg (by rw [hε]; positivity) hX
    have h3 : 1 + X ≤ M * (ε * X + 1) := by
      have e : M * (ε * X + 1) = (M * ε) * X + M := by ring
      rw [e, hMε]
      nlinarith
    calc 1 + X ≤ M * (ε * X + 1) := h3
      _ ≤ M * Real.exp (ε * X) := mul_le_mul_of_nonneg_left h2 hMpos.le
  have h4 : (1 + X) ^ P ≤ M ^ P * Real.exp (c / 2 * X) := by
    calc (1 + X) ^ P ≤ (M * Real.exp (ε * X)) ^ P :=
          Real.rpow_le_rpow (by linarith) h1 hP.le
      _ = M ^ P * Real.exp (c / 2 * X) := by
          rw [Real.mul_rpow hMpos.le (Real.exp_pos _).le, ← Real.exp_mul]
          congr 2
          rw [hε]
          field_simp
  calc (1 + X) ^ P * Real.exp (-c * X)
        ≤ (M ^ P * Real.exp (c / 2 * X)) * Real.exp (-c * X) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = M ^ P * Real.exp (-(c / 2) * X) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring

/-- A real power of `1 + R` against an exponential decay `e^{-c R}` is, for `R ≥ 1`, bounded by a constant times a
negative power of `R`. -/
private lemma inf_poly_exp_inv (A c P : ℝ) (N : ℕ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R → A * (1 + R) ^ P * Real.exp (-c * R) ≤ K * (R⁻¹) ^ N := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, P ≤ (n : ℝ) := ⟨⌈P⌉₊, Nat.le_ceil P⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 ^ n * ((N + n).factorial : ℝ) / c ^ (N + n) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact div_nonneg (by positivity) (pow_nonneg hc.le _)
  refine ⟨|A| * M + 1, add_pos_of_nonneg_of_pos (mul_nonneg (abs_nonneg A) hM0) one_pos, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hRnn : 0 ≤ R := hR0.le
  have hexp : 0 < Real.exp (-c * R) := Real.exp_pos _
  have hpow : R ^ (N + n) * Real.exp (-c * R) ≤ ((N + n).factorial : ℝ) / c ^ (N + n) := by
    have hx : (0 : ℝ) ≤ c * R := mul_nonneg hc.le hRnn
    have h1 := Real.pow_div_factorial_le_exp (c * R) hx (N + n)
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : (c * R) ^ (N + n) * Real.exp (-c * R) ≤ ((N + n).factorial : ℝ) := by
      have h3 := mul_le_mul_of_nonneg_right h1 hexp.le
      have h4 : Real.exp (c * R) * Real.exp (-c * R) = 1 := by
        rw [← Real.exp_add]
        simp
      calc (c * R) ^ (N + n) * Real.exp (-c * R)
          ≤ Real.exp (c * R) * ((N + n).factorial : ℝ) * Real.exp (-c * R) := h3
        _ = ((N + n).factorial : ℝ) * (Real.exp (c * R) * Real.exp (-c * R)) := by ring
        _ = ((N + n).factorial : ℝ) := by rw [h4, mul_one]
    rw [le_div_iff₀ (pow_pos hc _)]
    calc R ^ (N + n) * Real.exp (-c * R) * c ^ (N + n)
        = (c * R) ^ (N + n) * Real.exp (-c * R) := by rw [mul_pow]; ring
      _ ≤ ((N + n).factorial : ℝ) := h2
  have hA : (1 + R) ^ P ≤ 2 ^ n * R ^ n := by
    have h1 : (1 + R) ^ P ≤ (1 + R) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hn
    rw [Real.rpow_natCast] at h1
    calc (1 + R) ^ P ≤ (1 + R) ^ n := h1
      _ ≤ (2 * R) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ = 2 ^ n * R ^ n := mul_pow 2 R n
  have hX : (1 + R) ^ P * Real.exp (-c * R) * R ^ N ≤ M := by
    have h1 : (1 + R) ^ P * Real.exp (-c * R) * R ^ N ≤ (2 ^ n * R ^ n) * Real.exp (-c * R) * R ^ N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hexp.le) (pow_nonneg hRnn N)
    have h2 : (2 ^ n * R ^ n) * Real.exp (-c * R) * R ^ N = 2 ^ n * (R ^ (N + n) * Real.exp (-c * R)) := by
      rw [pow_add]
      ring
    have h3 : 2 ^ n * (R ^ (N + n) * Real.exp (-c * R)) ≤ 2 ^ n * (((N + n).factorial : ℝ) / c ^ (N + n)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    rw [hM]
    calc (1 + R) ^ P * Real.exp (-c * R) * R ^ N ≤ (2 ^ n * R ^ n) * Real.exp (-c * R) * R ^ N := h1
      _ = 2 ^ n * (R ^ (N + n) * Real.exp (-c * R)) := h2
      _ ≤ 2 ^ n * (((N + n).factorial : ℝ) / c ^ (N + n)) := h3
      _ = 2 ^ n * ((N + n).factorial : ℝ) / c ^ (N + n) := by ring
  have hinv : 0 ≤ (R⁻¹) ^ N := pow_nonneg (inv_nonneg.2 hRnn) N
  have hRN : R ^ N * (R⁻¹) ^ N = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hR0.ne', one_pow]
  have hXnn : 0 ≤ (1 + R) ^ P * Real.exp (-c * R) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) hexp.le
  have hXle : (1 + R) ^ P * Real.exp (-c * R) ≤ M * (R⁻¹) ^ N := by
    have heq : (1 + R) ^ P * Real.exp (-c * R)
        = ((1 + R) ^ P * Real.exp (-c * R) * R ^ N) * (R⁻¹) ^ N := by
      linear_combination (-((1 + R) ^ P * Real.exp (-c * R))) * hRN
    rw [heq]
    exact mul_le_mul_of_nonneg_right hX hinv
  calc A * (1 + R) ^ P * Real.exp (-c * R)
      = A * ((1 + R) ^ P * Real.exp (-c * R)) := by ring
    _ ≤ |A| * ((1 + R) ^ P * Real.exp (-c * R)) := mul_le_mul_of_nonneg_right (le_abs_self A) hXnn
    _ ≤ |A| * (M * (R⁻¹) ^ N) := mul_le_mul_of_nonneg_left hXle (abs_nonneg A)
    _ ≤ (|A| * M + 1) * (R⁻¹) ^ N := by nlinarith [abs_nonneg A, hinv]

/-- The least index `K` with `2^K ≤ R < 2^(K+1)`, for `R ≥ 1`. -/
private lemma inf_dyadic_floor {R : ℝ} (hR : 1 ≤ R) : ∃ K : ℕ, (2 : ℝ) ^ K ≤ R ∧ R < 2 * (2 : ℝ) ^ K := by
  classical
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R (one_lt_two : (1 : ℝ) < 2)
  have hex : ∃ K : ℕ, R < (2 : ℝ) ^ (K + 1) :=
    ⟨n, lt_of_lt_of_le hn (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))⟩
  have hspec := Nat.find_spec hex
  refine ⟨Nat.find hex, ?_, by rw [pow_succ] at hspec; linarith⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; norm_num; exact hR
  · obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hmin : ¬ R < (2 : ℝ) ^ (j + 1) := Nat.find_min hex (show j < Nat.find hex by omega)
    rw [not_lt] at hmin
    rw [hj]
    exact hmin

/-- The cap radius at the anchor `R` for the inner clock norm `x`: `u ^ d = 64 x / R`. -/
private noncomputable def infU (d : ℕ) (x R : ℝ) : ℝ := (64 * x / R) ^ ((d : ℝ)⁻¹)

/-- The working radius at the anchor `R`: half the least of the outer radius `r` and the cap radius. -/
private noncomputable def infS (d : ℕ) (r x R : ℝ) : ℝ := min r (infU d x R) / 2

private lemma infU_pos {d : ℕ} {x R : ℝ} (hx : 0 < x) (hR : 0 < R) : 0 < infU d x R := by
  unfold infU
  apply Real.rpow_pos_of_pos
  positivity

private lemma infU_pow {d : ℕ} (hd : 0 < d) {x R : ℝ} (hx : 0 ≤ x) (hR : 0 < R) :
    infU d x R ^ d = 64 * x / R := by
  unfold infU
  exact Real.rpow_inv_natCast_pow (by positivity) hd.ne'

private lemma infS_pos {d : ℕ} {r x R : ℝ} (hr : 0 < r) (hx : 0 < x) (hR : 0 < R) :
    0 < infS d r x R := by
  unfold infS
  exact div_pos (lt_min hr (infU_pos hx hR)) two_pos

private lemma infS_le {d : ℕ} {r x R : ℝ} (hr : 0 < r) (hx : 0 < x) (hR : 0 < R) :
    infS d r x R ≤ r / 2 ∧ 2 * infS d r x R ≤ infU d x R := by
  unfold infS
  have h1 := min_le_left r (infU d x R)
  have h2 := min_le_right r (infU d x R)
  constructor
  · linarith
  · linarith

/-- Inside the cap radius the cap inequality holds at the anchor `R`. -/
private lemma inf_cap_of_lt {d : ℕ} (hd : 0 < d) {x R : ℝ} (hx : 0 < x) (hR : 0 < R) {ζ : ℂ}
    (hζ : ‖ζ‖ < infU d x R) : ‖ζ‖ ^ d * R < 128 * x := by
  have hu := infU_pow hd hx.le hR
  have h1 : ‖ζ‖ ^ d < infU d x R ^ d := pow_lt_pow_left₀ hζ (norm_nonneg ζ) hd.ne'
  have h2 : ‖ζ‖ ^ d * R < infU d x R ^ d * R := mul_lt_mul_of_pos_right h1 hR
  rw [hu] at h2
  have h3 : 64 * x / R * R = 64 * x := div_mul_cancel₀ _ hR.ne'
  linarith

/-- The inner-clock cap of the anchor `R` holds on the disc of radius `2 · infS`, with the outer radius. -/
private lemma inf_disc_cap {d : ℕ} (hd : 0 < d) {r x R : ℝ} (hr : 0 < r) (hx : 0 < x) (hR : 0 < R) {ζ : ℂ}
    (hζ : ‖ζ‖ < 2 * infS d r x R) : ‖ζ‖ < 2 * r ∧ ‖ζ‖ ^ d * R < 128 * x := by
  obtain ⟨h1, h2⟩ := infS_le (d := d) hr hx hR
  constructor
  · linarith
  · exact inf_cap_of_lt hd hx hR (by linarith)

/-- Reading the Cauchy estimate for the increment at the dyadic anchors `2^j`, `2^(j+1)`:
the increment is analytic on the disc of radius `2 · infS` and bounded by `M` on the circle of radius `infS`. -/
private lemma inf_increment {d : ℕ} (hd : 0 < d) {r G A c P : ℝ} (hr : 0 < r) (hc : 0 < c)
    {Qs : ℂ → Prop} {F : ℝ → ℂ → ℂ → ℂ}
    (hFan : ∀ (R : ℝ) (q : ℂ), 1 ≤ R → Qs q → ‖q‖ < 2 * R → ∀ ρ : ℝ,
      (∀ ζ : ℂ, ‖ζ‖ < ρ → ‖ζ‖ < 2 * r ∧ ‖ζ‖ ^ d * R < 128 * ‖q‖) →
      DifferentiableOn ℂ (F R q) (Metric.ball 0 ρ))
    (hFst : ∀ (R R' : ℝ) (q ζ : ℂ), 1 ≤ R → R ≤ R' → R' ≤ 2 * R → Qs q → ‖q‖ < 2 * R →
      ‖ζ‖ < 2 * r → ‖ζ‖ ^ d * R' < 128 * ‖q‖ →
      ‖F R q ζ - F R' q ζ‖ ≤ A * (1 + R) ^ P * Real.exp (-c * R))
    {q : ℂ} (hq : Qs q) (hq2 : 2 ≤ ‖q‖) (j : ℕ) (hj : ‖q‖ < 2 * 2 ^ j) :
    DifferentiableOn ℂ (fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ)
        (Metric.ball 0 (2 * infS d r ‖q‖ (2 ^ (j + 1)))) ∧
      (∀ ζ : ℂ, ‖ζ‖ < 2 * r → ‖ζ‖ ^ d * (2 : ℝ) ^ (j + 1) < 128 * ‖q‖ →
        ‖F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ‖ ≤ A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j)) := by
  have hx : (0 : ℝ) < ‖q‖ := by linarith
  have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hpos1 : (0 : ℝ) < 2 ^ (j + 1) := by positivity
  have hpos0 : (0 : ℝ) < 2 ^ j := by positivity
  have hle1 : (2 : ℝ) ^ j ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
  have hle2 : (2 : ℝ) ^ (j + 1) ≤ 2 * 2 ^ j := by rw [pow_succ]; linarith
  have hq1 : ‖q‖ < 2 * (2 : ℝ) ^ (j + 1) := by linarith
  have hdiff : DifferentiableOn ℂ (fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ)
      (Metric.ball 0 (2 * infS d r ‖q‖ (2 ^ (j + 1)))) := by
    have hA := hFan (2 ^ (j + 1)) q (by nlinarith) hq hq1 (2 * infS d r ‖q‖ (2 ^ (j + 1)))
      (fun ζ hζ => inf_disc_cap hd hr hx hpos1 hζ)
    have hB := hFan (2 ^ j) q h2j hq hj (2 * infS d r ‖q‖ (2 ^ (j + 1)))
      (fun ζ hζ => by
        obtain ⟨h1, h2⟩ := inf_disc_cap hd hr hx hpos1 hζ
        refine ⟨h1, ?_⟩
        have hζ0 : 0 ≤ ‖ζ‖ ^ d := pow_nonneg (norm_nonneg ζ) d
        nlinarith)
    exact hA.sub hB
  refine ⟨hdiff, fun ζ hζ2 hζc => ?_⟩
  rw [norm_sub_rev]
  exact hFst (2 ^ j) (2 ^ (j + 1)) q ζ h2j hle1 hle2 hq hj hζ2 hζc

/-- The inverse working radius at the dyadic anchor `2^(j+1)` is at most `(2/r + 4) (1 + 2^j)`. -/
private lemma inf_sigma_inv_le {d : ℕ} (hd : 0 < d) {r x : ℝ} (hr : 0 < r) (hx : 2 ≤ x) (j : ℕ) :
    1 / infS d r x (2 ^ (j + 1)) ≤ (2 / r + 4) * (1 + (2 : ℝ) ^ j) := by
  have hx0 : 0 < x := by linarith
  have hR : (0 : ℝ) < 2 ^ (j + 1) := by positivity
  have hu0 := infU_pos (d := d) hx0 hR
  have hupow := infU_pow hd hx0.le hR
  have hy : 1 / infU d x (2 ^ (j + 1)) ≤ (2 : ℝ) ^ (j + 1) := by
    have hypow : (1 / infU d x (2 ^ (j + 1))) ^ d = (2 : ℝ) ^ (j + 1) / (64 * x) := by
      rw [div_pow, one_pow, hupow]
      field_simp
    have hbound : (1 / infU d x (2 ^ (j + 1))) ^ d ≤ (2 : ℝ) ^ (j + 1) := by
      rw [hypow, div_le_iff₀ (by positivity)]
      nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (j + 1)]
    by_cases h1 : 1 / infU d x (2 ^ (j + 1)) ≤ 1
    · exact h1.trans (one_le_pow₀ (by norm_num))
    · push_neg at h1
      exact (le_self_pow₀ h1.le hd.ne').trans hbound
  have hsig : 1 / infS d r x (2 ^ (j + 1)) ≤ 2 / r + 2 / infU d x (2 ^ (j + 1)) := by
    unfold infS
    rcases min_choice r (infU d x (2 ^ (j + 1))) with h | h
    · rw [h]
      have : 0 ≤ 2 / infU d x (2 ^ (j + 1)) := by positivity
      rw [one_div_div]
      have : 2 / r ≤ 2 / r + 2 / infU d x (2 ^ (j + 1)) := by linarith
      linarith [show 2 / r = 2 / r from rfl]
    · rw [h]
      have : 0 ≤ 2 / r := by positivity
      rw [one_div_div]
      linarith
  have h2 : 2 / infU d x (2 ^ (j + 1)) = 2 * (1 / infU d x (2 ^ (j + 1))) := by ring
  have h4 : (0 : ℝ) ≤ 2 ^ j := by positivity
  have h5 : (0 : ℝ) ≤ 2 / r := by positivity
  calc 1 / infS d r x (2 ^ (j + 1)) ≤ 2 / r + 2 / infU d x (2 ^ (j + 1)) := hsig
    _ = 2 / r + 2 * (1 / infU d x (2 ^ (j + 1))) := by rw [h2]
    _ ≤ 2 / r + 2 * (2 : ℝ) ^ (j + 1) := by linarith
    _ = 2 / r + 4 * 2 ^ j := by rw [pow_succ]; ring
    _ ≤ (2 / r + 4) * (1 + 2 ^ j) := by nlinarith

/-- The `α`-th Taylor coefficient at `0` of the family at the anchor `R` and the inner clock `q`. -/
private noncomputable def infTc (F : ℝ → ℂ → ℂ → ℂ) (R : ℝ) (q : ℂ) (α : ℕ) : ℂ :=
  iteratedDeriv α (F R q) 0 / (α.factorial : ℂ)

/-- At an anchor `R` with `‖q‖ < 2 R` the family is analytic on the disc of radius `2 · infS` and bounded by `G`
on its circle of radius `infS`. -/
private lemma inf_base_on {d : ℕ} (hd : 0 < d) {r G : ℝ} (hr : 0 < r)
    {Qs : ℂ → Prop} {F : ℝ → ℂ → ℂ → ℂ}
    (hFan : ∀ (R : ℝ) (q : ℂ), 1 ≤ R → Qs q → ‖q‖ < 2 * R → ∀ ρ : ℝ,
      (∀ ζ : ℂ, ‖ζ‖ < ρ → ‖ζ‖ < 2 * r ∧ ‖ζ‖ ^ d * R < 128 * ‖q‖) →
      DifferentiableOn ℂ (F R q) (Metric.ball 0 ρ))
    (hFbd : ∀ (R : ℝ) (q ζ : ℂ), 1 ≤ R → Qs q → ‖q‖ < 2 * R → ‖ζ‖ < 2 * r →
      ‖ζ‖ ^ d * R < 128 * ‖q‖ → ‖F R q ζ‖ ≤ G)
    {q : ℂ} (hq : Qs q) (hqpos : 0 < ‖q‖) {R : ℝ} (hR : 1 ≤ R) (hqR : ‖q‖ < 2 * R) :
    DifferentiableOn ℂ (F R q) (Metric.ball 0 (2 * infS d r ‖q‖ R)) ∧
      ∀ ζ ∈ Metric.sphere (0 : ℂ) (infS d r ‖q‖ R), ‖F R q ζ‖ ≤ G := by
  have hR0 : 0 < R := by linarith
  have hσ := infS_pos (d := d) hr hqpos hR0
  refine ⟨hFan R q hR hq hqR _ (fun ζ hζ => inf_disc_cap hd hr hqpos hR0 hζ), fun ζ hζ => ?_⟩
  rw [Metric.mem_sphere, dist_zero_right] at hζ
  have hlt : ‖ζ‖ < 2 * infS d r ‖q‖ R := by linarith
  obtain ⟨hz1, hz2⟩ := inf_disc_cap hd hr hqpos hR0 hlt
  exact hFbd R q ζ hR hq hqR hz1 hz2

/-- The Taylor remainder of order `N` of the base family, on the half disc of its working radius. -/
private lemma inf_base_taylor {d : ℕ} (hd : 0 < d) {r G : ℝ} (hr : 0 < r)
    {Qs : ℂ → Prop} {F : ℝ → ℂ → ℂ → ℂ}
    (hFan : ∀ (R : ℝ) (q : ℂ), 1 ≤ R → Qs q → ‖q‖ < 2 * R → ∀ ρ : ℝ,
      (∀ ζ : ℂ, ‖ζ‖ < ρ → ‖ζ‖ < 2 * r ∧ ‖ζ‖ ^ d * R < 128 * ‖q‖) →
      DifferentiableOn ℂ (F R q) (Metric.ball 0 ρ))
    (hFbd : ∀ (R : ℝ) (q ζ : ℂ), 1 ≤ R → Qs q → ‖q‖ < 2 * R → ‖ζ‖ < 2 * r →
      ‖ζ‖ ^ d * R < 128 * ‖q‖ → ‖F R q ζ‖ ≤ G)
    {q : ℂ} (hq : Qs q) (hqpos : 0 < ‖q‖) {R : ℝ} (hR : 1 ≤ R) (hqR : ‖q‖ < 2 * R) (N : ℕ) {z : ℂ}
    (hz : ‖z‖ ≤ infS d r ‖q‖ R / 2) :
    ‖F R q z - ∑ α ∈ Finset.range N, infTc F R q α * z ^ α‖ ≤
      2 * G * (‖z‖ / infS d r ‖q‖ R) ^ N := by
  obtain ⟨hdiff, hM⟩ := inf_base_on hd hr hFan hFbd hq hqpos hR hqR
  have hσ := infS_pos (d := d) hr hqpos (by linarith : (0 : ℝ) < R)
  have h := inf_taylor_rem (g := F R q) N hσ hdiff hM hz
  simpa only [infTc] using h

/-- The base Taylor coefficients are bounded by `G` over the working radius to the power `α`. -/
private lemma inf_base_coef {d : ℕ} (hd : 0 < d) {r G : ℝ} (hr : 0 < r)
    {Qs : ℂ → Prop} {F : ℝ → ℂ → ℂ → ℂ}
    (hFan : ∀ (R : ℝ) (q : ℂ), 1 ≤ R → Qs q → ‖q‖ < 2 * R → ∀ ρ : ℝ,
      (∀ ζ : ℂ, ‖ζ‖ < ρ → ‖ζ‖ < 2 * r ∧ ‖ζ‖ ^ d * R < 128 * ‖q‖) →
      DifferentiableOn ℂ (F R q) (Metric.ball 0 ρ))
    (hFbd : ∀ (R : ℝ) (q ζ : ℂ), 1 ≤ R → Qs q → ‖q‖ < 2 * R → ‖ζ‖ < 2 * r →
      ‖ζ‖ ^ d * R < 128 * ‖q‖ → ‖F R q ζ‖ ≤ G)
    {q : ℂ} (hq : Qs q) (hqpos : 0 < ‖q‖) {R : ℝ} (hR : 1 ≤ R) (hqR : ‖q‖ < 2 * R) (α : ℕ) :
    ‖infTc F R q α‖ ≤ G / infS d r ‖q‖ R ^ α := by
  obtain ⟨hdiff, hM⟩ := inf_base_on hd hr hFan hFbd hq hqpos hR hqR
  have hσ := infS_pos (d := d) hr hqpos (by linarith : (0 : ℝ) < R)
  have hc := inf_cauchy (g := F R q) α hσ hdiff hM
  unfold infTc
  have hfac : (0 : ℝ) < (α.factorial : ℝ) := by positivity
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hfac]
  calc ‖iteratedDeriv α (F R q) 0‖ ≤ (α.factorial : ℝ) * G / infS d r ‖q‖ R ^ α := hc
    _ = G / infS d r ‖q‖ R ^ α * (α.factorial : ℝ) := by ring

/-- The difference of two Taylor coefficients is the Taylor coefficient of the difference. -/
private lemma inf_increment_eq (F : ℝ → ℂ → ℂ → ℂ) (q : ℂ) (R R' : ℝ) (α : ℕ)
    (hA : AnalyticAt ℂ (F R q) 0) (hB : AnalyticAt ℂ (F R' q) 0) :
    infTc F R' q α - infTc F R q α =
      iteratedDeriv α (fun ζ => F R' q ζ - F R q ζ) 0 / (α.factorial : ℂ) := by
  have hA' : ContDiffAt ℂ α (F R q) 0 := hA.contDiffAt
  have hB' : ContDiffAt ℂ α (F R' q) 0 := hB.contDiffAt
  unfold infTc
  rw [iteratedDeriv_fun_sub hB' hA', sub_div]

/-- The increment of the Taylor coefficients between the anchors `2^j` and `2^(j+1)` is bounded by the
sphere bound of the increment over the `α`-th power of the working radius. -/
private lemma inf_increment_coef {d : ℕ} (hd : 0 < d) {r A c P : ℝ} (hr : 0 < r)
    {Qs : ℂ → Prop} {F : ℝ → ℂ → ℂ → ℂ}
    (hFan : ∀ (R : ℝ) (q : ℂ), 1 ≤ R → Qs q → ‖q‖ < 2 * R → ∀ ρ : ℝ,
      (∀ ζ : ℂ, ‖ζ‖ < ρ → ‖ζ‖ < 2 * r ∧ ‖ζ‖ ^ d * R < 128 * ‖q‖) →
      DifferentiableOn ℂ (F R q) (Metric.ball 0 ρ))
    (hFst : ∀ (R R' : ℝ) (q ζ : ℂ), 1 ≤ R → R ≤ R' → R' ≤ 2 * R → Qs q → ‖q‖ < 2 * R →
      ‖ζ‖ < 2 * r → ‖ζ‖ ^ d * R' < 128 * ‖q‖ →
      ‖F R q ζ - F R' q ζ‖ ≤ A * (1 + R) ^ P * Real.exp (-c * R))
    {q : ℂ} (hq : Qs q) (hq2 : 2 ≤ ‖q‖) (j : ℕ) (hj : ‖q‖ < 2 * 2 ^ j) (α : ℕ) :
    ‖infTc F (2 ^ (j + 1)) q α - infTc F (2 ^ j) q α‖ ≤
      A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j) / infS d r ‖q‖ (2 ^ (j + 1)) ^ α := by
  have hqpos : (0 : ℝ) < ‖q‖ := by linarith
  have hpos1 : (0 : ℝ) < 2 ^ (j + 1) := by positivity
  have hle1 : (2 : ℝ) ^ j ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
  have hle2 : (2 : ℝ) ^ (j + 1) ≤ 2 * 2 ^ j := by rw [pow_succ]; linarith
  have hq1 : ‖q‖ < 2 * (2 : ℝ) ^ (j + 1) := by linarith
  have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h2j1 : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
  have hσ := infS_pos (d := d) hr hqpos hpos1
  have hcond : ∀ ζ : ℂ, ‖ζ‖ < 2 * infS d r ‖q‖ (2 ^ (j + 1)) →
      ‖ζ‖ < 2 * r ∧ ‖ζ‖ ^ d * (2 : ℝ) ^ (j + 1) < 128 * ‖q‖ :=
    fun ζ hζ => inf_disc_cap hd hr hqpos hpos1 hζ
  have hA : DifferentiableOn ℂ (F (2 ^ (j + 1)) q)
      (Metric.ball 0 (2 * infS d r ‖q‖ (2 ^ (j + 1)))) :=
    hFan _ q h2j1 hq hq1 _ hcond
  have hB : DifferentiableOn ℂ (F (2 ^ j) q)
      (Metric.ball 0 (2 * infS d r ‖q‖ (2 ^ (j + 1)))) :=
    hFan _ q h2j hq hj _ (fun ζ hζ => by
      obtain ⟨h1, h2⟩ := hcond ζ hζ
      refine ⟨h1, ?_⟩
      have hζ0 : 0 ≤ ‖ζ‖ ^ d := pow_nonneg (norm_nonneg ζ) d
      nlinarith)
  have hball : (0 : ℝ) < 2 * infS d r ‖q‖ (2 ^ (j + 1)) := by linarith
  have hAa : AnalyticAt ℂ (F (2 ^ (j + 1)) q) 0 := hA.analyticAt (Metric.ball_mem_nhds 0 hball)
  have hBa : AnalyticAt ℂ (F (2 ^ j) q) 0 := hB.analyticAt (Metric.ball_mem_nhds 0 hball)
  have hdiffg : DifferentiableOn ℂ (fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ)
      (Metric.ball 0 (2 * infS d r ‖q‖ (2 ^ (j + 1)))) := hA.sub hB
  have hsph : ∀ ζ ∈ Metric.sphere (0 : ℂ) (infS d r ‖q‖ (2 ^ (j + 1))),
      ‖(fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ) ζ‖ ≤
        A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j) := by
    intro ζ hζ
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    have hlt : ‖ζ‖ < 2 * infS d r ‖q‖ (2 ^ (j + 1)) := by linarith
    obtain ⟨hz1, hz2⟩ := hcond ζ hlt
    show ‖F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ‖ ≤ _
    rw [norm_sub_rev]
    exact hFst (2 ^ j) (2 ^ (j + 1)) q ζ h2j hle1 hle2 hq hj hz1 hz2
  have hcauchy := inf_cauchy (g := fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ) α hσ hdiffg hsph
  have hEq := inf_increment_eq F q (2 ^ j) (2 ^ (j + 1)) α hBa hAa
  rw [hEq, norm_div, Complex.norm_natCast]
  have hfac : (0 : ℝ) < (α.factorial : ℝ) := by positivity
  rw [div_le_iff₀ hfac]
  calc ‖iteratedDeriv α (fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ) 0‖
      ≤ (α.factorial : ℝ) * (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j)) /
          infS d r ‖q‖ (2 ^ (j + 1)) ^ α := hcauchy
    _ = A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j) / infS d r ‖q‖ (2 ^ (j + 1)) ^ α *
          (α.factorial : ℝ) := by ring

/-- The inverse working radius bounds: the increment coefficients have the uniform bound `K e^{-(c/2) 2^j}`. -/
private lemma inf_increment_le {d : ℕ} (hd : 0 < d) {r A c P : ℝ} (hr : 0 < r) (hc : 0 < c) (hA : 0 ≤ A)
    (hP : 0 < P) (α : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x → ∀ j : ℕ,
      A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j) / infS d r x (2 ^ (j + 1)) ^ α ≤
        K * Real.exp (-(c / 2) * 2 ^ j) := by
  obtain ⟨C, hC0, hC⟩ := inf_poly_exp (P := P + α) (c := c) (by positivity) hc
  have hL0 : (0 : ℝ) ≤ 2 / r + 4 := by positivity
  refine ⟨A * (2 / r + 4) ^ α * C, by positivity, fun x hx j => ?_⟩
  have hX0 : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
  have hσ0 : 0 < infS d r x (2 ^ (j + 1)) := infS_pos (d := d) hr (by linarith) (by positivity)
  have hinv := inf_sigma_inv_le (d := d) hd hr hx j
  have hinvα : (1 / infS d r x (2 ^ (j + 1))) ^ α ≤ ((2 / r + 4) * (1 + (2 : ℝ) ^ j)) ^ α :=
    pow_le_pow_left₀ (by positivity) hinv α
  have hdiv : A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j) / infS d r x (2 ^ (j + 1)) ^ α =
      A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j) * (1 / infS d r x (2 ^ (j + 1))) ^ α := by
    rw [one_div_pow]
    ring
  rw [hdiv]
  have hpoly := hC ((2 : ℝ) ^ j) hX0
  have hpow : (1 + (2 : ℝ) ^ j) ^ (P + α) = (1 + (2 : ℝ) ^ j) ^ P * (1 + (2 : ℝ) ^ j) ^ α := by
    rw [Real.rpow_add (by positivity), Real.rpow_natCast]
  calc A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j) * (1 / infS d r x (2 ^ (j + 1))) ^ α
      ≤ A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j) * ((2 / r + 4) * (1 + (2 : ℝ) ^ j)) ^ α :=
        mul_le_mul_of_nonneg_left hinvα (by positivity)
    _ = A * (2 / r + 4) ^ α * ((1 + (2 : ℝ) ^ j) ^ (P + α) * Real.exp (-c * 2 ^ j)) := by
        rw [mul_pow, hpow]
        ring
    _ ≤ A * (2 / r + 4) ^ α * (C * Real.exp (-(c / 2) * 2 ^ j)) := by
        apply mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = A * (2 / r + 4) ^ α * C * Real.exp (-(c / 2) * 2 ^ j) := by ring

/-- Geometric decay of the exponential weights along the dyadic anchors. -/
private lemma inf_exp_geom {κ : ℝ} (hκ : 0 < κ) (m t : ℕ) :
    Real.exp (-κ * 2 ^ (m + t)) ≤ Real.exp (-κ * 2 ^ m) * Real.exp (-κ) ^ t := by
  have ht : (t : ℝ) + 1 ≤ 2 ^ t := by
    have := Nat.lt_two_pow_self (n := t)
    exact_mod_cast this
  have hm : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ m + t ≤ 2 ^ (m + t) := by
    rw [pow_add]
    nlinarith
  have h3 : Real.exp (-κ * 2 ^ (m + t)) ≤ Real.exp (-κ * ((2 : ℝ) ^ m + t)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have h4 : Real.exp (-κ * ((2 : ℝ) ^ m + t)) = Real.exp (-κ * 2 ^ m) * Real.exp (-κ) ^ t := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [h4] at h3
  exact h3

/-- A sequence whose consecutive increments decay like `K e^{-κ 2^j}` converges, with the limit within
`K (1 - e^{-κ})⁻¹ e^{-κ 2^m}` of its term at index `m`. -/
private lemma inf_seq_limit (s : ℕ → ℂ) {κ K : ℝ} (hκ : 0 < κ) (hK : 0 ≤ K) (m : ℕ)
    (hs : ∀ j, m ≤ j → ‖s (j + 1) - s j‖ ≤ K * Real.exp (-κ * 2 ^ j)) :
    ∃ L : ℂ, Filter.Tendsto s Filter.atTop (nhds L) ∧
      ‖L - s m‖ ≤ K * Real.exp (-κ * 2 ^ m) * (1 - Real.exp (-κ))⁻¹ := by
  have hρ0 : 0 < Real.exp (-κ) := Real.exp_pos _
  have hρ1 : Real.exp (-κ) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  set ρ : ℝ := Real.exp (-κ) with hρ
  have hE0 : 0 ≤ K * Real.exp (-κ * 2 ^ m) := mul_nonneg hK (Real.exp_pos _).le
  have hgeo : ∀ t : ℕ, ‖s (m + t + 1) - s (m + t)‖ ≤ K * Real.exp (-κ * 2 ^ m) * ρ ^ t := by
    intro t
    have h := hs (m + t) (Nat.le_add_right m t)
    calc ‖s (m + t + 1) - s (m + t)‖ ≤ K * Real.exp (-κ * 2 ^ (m + t)) := h
      _ ≤ K * (Real.exp (-κ * 2 ^ m) * ρ ^ t) := mul_le_mul_of_nonneg_left (inf_exp_geom hκ m t) hK
      _ = K * Real.exp (-κ * 2 ^ m) * ρ ^ t := by ring
  have hsum_geo : Summable (fun t : ℕ => ρ ^ t) := summable_geometric_of_lt_one hρ0.le hρ1
  have hpart : ∀ i : ℕ, ‖s (m + i) - s m‖ ≤ K * Real.exp (-κ * 2 ^ m) * (1 - ρ)⁻¹ := by
    intro i
    have htel := Finset.sum_range_sub (fun t => s (m + t)) i
    simp only [add_zero] at htel
    have hrw : s (m + i) - s m = ∑ t ∈ Finset.range i, (s (m + t + 1) - s (m + t)) := by
      rw [← htel]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [show m + (t + 1) = m + t + 1 from by ring]
    rw [hrw]
    calc ‖∑ t ∈ Finset.range i, (s (m + t + 1) - s (m + t))‖
        ≤ ∑ t ∈ Finset.range i, ‖s (m + t + 1) - s (m + t)‖ := norm_sum_le _ _
      _ ≤ ∑ t ∈ Finset.range i, K * Real.exp (-κ * 2 ^ m) * ρ ^ t :=
          Finset.sum_le_sum fun t _ => hgeo t
      _ = K * Real.exp (-κ * 2 ^ m) * ∑ t ∈ Finset.range i, ρ ^ t := by rw [Finset.mul_sum]
      _ ≤ K * Real.exp (-κ * 2 ^ m) * (1 - ρ)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ hE0
          rw [← tsum_geometric_of_lt_one hρ0.le hρ1]
          exact hsum_geo.sum_le_tsum _ (fun t _ => pow_nonneg hρ0.le t)
  -- the shifted sequence is Cauchy
  set s' : ℕ → ℂ := fun n => s (n + m) with hs'
  have hsum : Summable (fun n => dist (s' n) (s' (n + 1))) := by
    refine Summable.of_nonneg_of_le (fun n => dist_nonneg) (fun n => ?_)
      ((hsum_geo.mul_left (K * Real.exp (-κ * 2 ^ m))))
    have e : dist (s' n) (s' (n + 1)) = ‖s (m + n + 1) - s (m + n)‖ := by
      simp only [hs']
      rw [dist_eq_norm, norm_sub_rev, show n + 1 + m = m + n + 1 by ring, show n + m = m + n by ring]
    rw [e]
    exact hgeo n
  have hcs : CauchySeq s' := cauchySeq_of_summable_dist hsum
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  have hTend : Filter.Tendsto s Filter.atTop (nhds L) := by
    have := (Filter.tendsto_add_atTop_iff_nat m).mp (by simpa [hs'] using hL)
    exact this
  refine ⟨L, hTend, ?_⟩
  have hlim : Filter.Tendsto (fun n => ‖s (n + m) - s m‖) Filter.atTop (nhds ‖L - s m‖) :=
    ((hL.sub_const (s m)).norm)
  exact le_of_tendsto hlim (Filter.Eventually.of_forall fun n => by
    rw [Nat.add_comm n m]
    exact hpart n)

/-- The inverse working radius at an anchor `R ≤ x` is at most `2/r + 2`. -/
private lemma inf_sigma_inv_base {d : ℕ} (hd : 0 < d) {r x R : ℝ} (hr : 0 < r) (hx : 0 < x) (hR : 0 < R)
    (hRx : R ≤ x) : 1 / infS d r x R ≤ 2 / r + 2 := by
  have hu0 := infU_pos (d := d) hx hR
  have hupow := infU_pow hd hx.le hR
  have hy : 1 / infU d x R ≤ 1 := by
    have hypow : (1 / infU d x R) ^ d = R / (64 * x) := by
      rw [div_pow, one_pow, hupow]
      field_simp
    have hbound : (1 / infU d x R) ^ d ≤ 1 := by
      rw [hypow, div_le_one (by positivity)]
      linarith
    by_cases h1 : 1 / infU d x R ≤ 1
    · exact h1
    · exfalso
      push_neg at h1
      have h3 : 1 / infU d x R ≤ (1 / infU d x R) ^ d := le_self_pow₀ h1.le hd.ne'
      linarith
  have hsig : 1 / infS d r x R ≤ 2 / r + 2 / infU d x R := by
    unfold infS
    rcases min_choice r (infU d x R) with h | h
    · rw [h, one_div_div]
      have : 0 ≤ 2 / infU d x R := by positivity
      have : 2 / r ≤ 2 / r + 2 / infU d x R := by linarith
      linarith
    · rw [h, one_div_div]
      have : 0 ≤ 2 / r := by positivity
      linarith
  have h2 : 2 / infU d x R = 2 * (1 / infU d x R) := by ring
  linarith

/-- The coefficient difference between two anchors `R ≤ R' ≤ 2R` is bounded by the stability constant over the
`α`-th power of the working radius at `R'`. -/
private lemma inf_pair_coef {d : ℕ} (hd : 0 < d) {r A c P : ℝ} (hr : 0 < r)
    {Qs : ℂ → Prop} {F : ℝ → ℂ → ℂ → ℂ}
    (hFan : ∀ (R : ℝ) (q : ℂ), 1 ≤ R → Qs q → ‖q‖ < 2 * R → ∀ ρ : ℝ,
      (∀ ζ : ℂ, ‖ζ‖ < ρ → ‖ζ‖ < 2 * r ∧ ‖ζ‖ ^ d * R < 128 * ‖q‖) →
      DifferentiableOn ℂ (F R q) (Metric.ball 0 ρ))
    (hFst : ∀ (R R' : ℝ) (q ζ : ℂ), 1 ≤ R → R ≤ R' → R' ≤ 2 * R → Qs q → ‖q‖ < 2 * R →
      ‖ζ‖ < 2 * r → ‖ζ‖ ^ d * R' < 128 * ‖q‖ →
      ‖F R q ζ - F R' q ζ‖ ≤ A * (1 + R) ^ P * Real.exp (-c * R))
    {q : ℂ} (hq : Qs q) (hqpos : 0 < ‖q‖) {R R' : ℝ} (hR : 1 ≤ R) (hRR' : R ≤ R') (hR'R : R' ≤ 2 * R)
    (hqR : ‖q‖ < 2 * R) (α : ℕ) :
    ‖infTc F R' q α - infTc F R q α‖ ≤
      A * (1 + R) ^ P * Real.exp (-c * R) / infS d r ‖q‖ R' ^ α := by
  have hR0 : 0 < R := by linarith
  have hR'0 : 0 < R' := by linarith
  have hσ := infS_pos (d := d) hr hqpos hR'0
  have hcond : ∀ ζ : ℂ, ‖ζ‖ < 2 * infS d r ‖q‖ R' →
      ‖ζ‖ < 2 * r ∧ ‖ζ‖ ^ d * R' < 128 * ‖q‖ :=
    fun ζ hζ => inf_disc_cap hd hr hqpos hR'0 hζ
  have hA : DifferentiableOn ℂ (F R' q) (Metric.ball 0 (2 * infS d r ‖q‖ R')) :=
    hFan R' q (by linarith) hq (by linarith) _ hcond
  have hB : DifferentiableOn ℂ (F R q) (Metric.ball 0 (2 * infS d r ‖q‖ R')) :=
    hFan R q hR hq hqR _ (fun ζ hζ => by
      obtain ⟨h1, h2⟩ := hcond ζ hζ
      refine ⟨h1, ?_⟩
      have hζ0 : 0 ≤ ‖ζ‖ ^ d := pow_nonneg (norm_nonneg ζ) d
      nlinarith)
  have hball : (0 : ℝ) < 2 * infS d r ‖q‖ R' := by linarith
  have hAa : AnalyticAt ℂ (F R' q) 0 := hA.analyticAt (Metric.ball_mem_nhds 0 hball)
  have hBa : AnalyticAt ℂ (F R q) 0 := hB.analyticAt (Metric.ball_mem_nhds 0 hball)
  have hdiffg : DifferentiableOn ℂ (fun ζ => F R' q ζ - F R q ζ)
      (Metric.ball 0 (2 * infS d r ‖q‖ R')) := hA.sub hB
  have hsph : ∀ ζ ∈ Metric.sphere (0 : ℂ) (infS d r ‖q‖ R'),
      ‖(fun ζ => F R' q ζ - F R q ζ) ζ‖ ≤ A * (1 + R) ^ P * Real.exp (-c * R) := by
    intro ζ hζ
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    have hlt : ‖ζ‖ < 2 * infS d r ‖q‖ R' := by linarith
    obtain ⟨hz1, hz2⟩ := hcond ζ hlt
    show ‖F R' q ζ - F R q ζ‖ ≤ _
    rw [norm_sub_rev]
    exact hFst R R' q ζ hR hRR' hR'R hq hqR hz1 hz2
  have hcauchy := inf_cauchy (g := fun ζ => F R' q ζ - F R q ζ) α hσ hdiffg hsph
  have hEq := inf_increment_eq F q R R' α hBa hAa
  rw [hEq, norm_div, Complex.norm_natCast]
  have hfac : (0 : ℝ) < (α.factorial : ℝ) := by positivity
  rw [div_le_iff₀ hfac]
  calc ‖iteratedDeriv α (fun ζ => F R' q ζ - F R q ζ) 0‖
      ≤ (α.factorial : ℝ) * (A * (1 + R) ^ P * Real.exp (-c * R)) / infS d r ‖q‖ R' ^ α := hcauchy
    _ = A * (1 + R) ^ P * Real.exp (-c * R) / infS d r ‖q‖ R' ^ α * (α.factorial : ℝ) := by ring

/-- The infinite-anchor Taylor coefficient: the limit of the Taylor coefficients at the anchors `2^k`. -/
private noncomputable def infJet (F : ℝ → ℂ → ℂ → ℂ) (q : ℂ) (α : ℕ) : ℂ :=
  limUnder Filter.atTop (fun k : ℕ => infTc F ((2 : ℝ) ^ k) q α)

/-- The infinite-anchor coefficients are limits of the dyadic Taylor coefficients, within
`K (1 - e^{-c/2})⁻¹ e^{-(c/2) 2^m}` of every term from an index `m` with `‖q‖ < 2 · 2^m` on. -/
private lemma inf_jet_bound {d : ℕ} (hd : 0 < d) {r A c P : ℝ} (hr : 0 < r) (hc : 0 < c) (hA : 0 ≤ A)
    (hP : 0 < P)
    {Qs : ℂ → Prop} {F : ℝ → ℂ → ℂ → ℂ}
    (hFan : ∀ (R : ℝ) (q : ℂ), 1 ≤ R → Qs q → ‖q‖ < 2 * R → ∀ ρ : ℝ,
      (∀ ζ : ℂ, ‖ζ‖ < ρ → ‖ζ‖ < 2 * r ∧ ‖ζ‖ ^ d * R < 128 * ‖q‖) →
      DifferentiableOn ℂ (F R q) (Metric.ball 0 ρ))
    (hFst : ∀ (R R' : ℝ) (q ζ : ℂ), 1 ≤ R → R ≤ R' → R' ≤ 2 * R → Qs q → ‖q‖ < 2 * R →
      ‖ζ‖ < 2 * r → ‖ζ‖ ^ d * R' < 128 * ‖q‖ →
      ‖F R q ζ - F R' q ζ‖ ≤ A * (1 + R) ^ P * Real.exp (-c * R))
    {q : ℂ} (hq : Qs q) (hq2 : 2 ≤ ‖q‖) (α : ℕ)
    (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ x : ℝ, 2 ≤ x → ∀ j : ℕ,
      A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j) / infS d r x (2 ^ (j + 1)) ^ α ≤
        K * Real.exp (-(c / 2) * 2 ^ j)) (m : ℕ) (hm : ‖q‖ < 2 * 2 ^ m) :
    Filter.Tendsto (fun k : ℕ => infTc F ((2 : ℝ) ^ k) q α) Filter.atTop (nhds (infJet F q α)) ∧
      ‖infJet F q α - infTc F ((2 : ℝ) ^ m) q α‖ ≤
        K * Real.exp (-(c / 2) * 2 ^ m) * (1 - Real.exp (-(c / 2)))⁻¹ := by
  have hqpos : (0 : ℝ) < ‖q‖ := by linarith
  have hs : ∀ j, m ≤ j → ‖(fun k : ℕ => infTc F ((2 : ℝ) ^ k) q α) (j + 1) -
      (fun k : ℕ => infTc F ((2 : ℝ) ^ k) q α) j‖ ≤ K * Real.exp (-(c / 2) * 2 ^ j) := by
    intro j hj
    have hjq : ‖q‖ < 2 * 2 ^ j := by
      have : (2 : ℝ) ^ m ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
      linarith
    have h1 := inf_increment_coef (d := d) hd hr (F := F) hFan hFst hq hq2 j hjq α
    have h2 := hK ‖q‖ hq2 j
    exact le_trans h1 h2
  obtain ⟨L, hL, hLb⟩ := inf_seq_limit (fun k : ℕ => infTc F ((2 : ℝ) ^ k) q α)
    (κ := c / 2) (by positivity) hK0 m hs
  have hlim : infJet F q α = L := by
    unfold infJet
    exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨L, hL⟩) hL
  refine ⟨?_, ?_⟩
  · rw [hlim]
    exact hL
  · rw [hlim]
    exact hLb

/-- The sharp inverse radius bound: `1 / infS ≤ 2/r + 2/u`. -/
private lemma inf_sigma_inv_sharp {d : ℕ} {r x R : ℝ} (hr : 0 < r) (hx : 0 < x) (hR : 0 < R) :
    1 / infS d r x R ≤ 2 / r + 2 / infU d x R := by
  have hu0 := infU_pos (d := d) hx hR
  unfold infS
  rcases min_choice r (infU d x R) with h | h
  · rw [h, one_div_div]
    have : 0 ≤ 2 / infU d x R := by positivity
    have : 2 / r ≤ 2 / r + 2 / infU d x R := by linarith
    linarith
  · rw [h, one_div_div]
    have : 0 ≤ 2 / r := by positivity
    linarith

/-- The inverse cap radius is at most the anchor when the anchor is at least one and the clock is at least `1/64`. -/
private lemma inf_inv_u_le {d : ℕ} (hd : 0 < d) {x R : ℝ} (hx : 1 ≤ x) (hR : 1 ≤ R) :
    1 / infU d x R ≤ R := by
  have hR0 : 0 < R := by linarith
  have hu0 := infU_pos (d := d) (by linarith : (0 : ℝ) < x) hR0
  have hupow := infU_pow hd (by linarith : (0 : ℝ) ≤ x) hR0
  have hypow : (1 / infU d x R) ^ d = R / (64 * x) := by
    rw [div_pow, one_pow, hupow]
    field_simp
  have hbound : (1 / infU d x R) ^ d ≤ R := by
    rw [hypow, div_le_iff₀ (by positivity)]
    nlinarith
  by_cases h1 : 1 / infU d x R ≤ 1
  · linarith
  · push_neg at h1
    have h3 : 1 / infU d x R ≤ (1 / infU d x R) ^ d := le_self_pow₀ h1.le hd.ne'
    linarith

/-- Far from the cap: if the anchor `R` dominates `2 · 4^d · R'` then every `‖z‖` in the cap satisfies the working
radius bound at `R'`. -/
private lemma inf_far {d : ℕ} (hd : 0 < d) {r x R R' : ℝ} (hr : 0 < r) (hx : 0 < x) (hR' : 0 < R')
    (hRR' : 2 * 4 ^ d * R' ≤ R) {z : ℂ} (hz : ‖z‖ < r / 4) (hcap : ‖z‖ ^ d * R < 128 * x) :
    ‖z‖ ≤ infS d r x R' / 2 := by
  have hupow := infU_pow hd hx.le hR'
  have hu4 : ‖z‖ * 4 ≤ infU d x R' := by
    by_contra hcon
    push_neg at hcon
    have hu0 := infU_pos (d := d) hx hR'
    have h1 : (infU d x R' / 4) ^ d < ‖z‖ ^ d :=
      pow_lt_pow_left₀ (by linarith) (by positivity) hd.ne'
    have h2 : (infU d x R' / 4) ^ d = 64 * x / R' / 4 ^ d := by
      rw [div_pow, hupow]
    rw [h2, div_div] at h1
    have hpos : 0 < R' * 4 ^ d := by positivity
    have h3 : 64 * x < ‖z‖ ^ d * (R' * 4 ^ d) := (div_lt_iff₀ hpos).mp h1
    have hz0 : 0 ≤ ‖z‖ ^ d := pow_nonneg (norm_nonneg z) d
    nlinarith [mul_le_mul_of_nonneg_left hRR' hz0, show (0 : ℝ) < 4 ^ d from by positivity]
  unfold infS
  rw [div_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2 * 2)]
  exact le_min (by linarith) (by norm_num; linarith)

/-- The increment remainder at a single dyadic level: a Taylor bound when `z` is inside the half working radius,
and otherwise a crude bound which only occurs for anchors `R < 2^(j+2) 4^d`. -/
private lemma inf_inc_remainder {d : ℕ} (hd : 0 < d) {r A c P : ℝ} (hr : 0 < r) (hc : 0 < c) (hA : 0 ≤ A)
    {Qs : ℂ → Prop} {F : ℝ → ℂ → ℂ → ℂ}
    (hFan : ∀ (R : ℝ) (q : ℂ), 1 ≤ R → Qs q → ‖q‖ < 2 * R → ∀ ρ : ℝ,
      (∀ ζ : ℂ, ‖ζ‖ < ρ → ‖ζ‖ < 2 * r ∧ ‖ζ‖ ^ d * R < 128 * ‖q‖) →
      DifferentiableOn ℂ (F R q) (Metric.ball 0 ρ))
    (hFst : ∀ (R R' : ℝ) (q ζ : ℂ), 1 ≤ R → R ≤ R' → R' ≤ 2 * R → Qs q → ‖q‖ < 2 * R →
      ‖ζ‖ < 2 * r → ‖ζ‖ ^ d * R' < 128 * ‖q‖ →
      ‖F R q ζ - F R' q ζ‖ ≤ A * (1 + R) ^ P * Real.exp (-c * R))
    {q : ℂ} (hq : Qs q) (hq2 : 2 ≤ ‖q‖) (N j : ℕ) (hj : ‖q‖ < 2 * 2 ^ j)
    {R : ℝ} (hRj : (2 : ℝ) ^ (j + 1) ≤ R) {z : ℂ} (hzr : ‖z‖ < r / 4) (hz2 : ‖z‖ < 2 * r)
    (hcap : ‖z‖ ^ d * R < 128 * ‖q‖) :
    ‖(F (2 ^ (j + 1)) q z - F (2 ^ j) q z) -
        ∑ α ∈ Finset.range N, (infTc F (2 ^ (j + 1)) q α - infTc F (2 ^ j) q α) * z ^ α‖ ≤
      2 * (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j)) * (2 / r + 4 * 2 ^ j) ^ N * ‖z‖ ^ N +
        (if R < 2 ^ (j + 2) * 4 ^ d then (1 + N * 5 ^ N) * (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j))
          else 0) := by
  have hqpos : (0 : ℝ) < ‖q‖ := by linarith
  have hpos1 : (0 : ℝ) < 2 ^ (j + 1) := by positivity
  have hle1 : (2 : ℝ) ^ j ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
  have hle2 : (2 : ℝ) ^ (j + 1) ≤ 2 * 2 ^ j := by rw [pow_succ]; linarith
  have hq1 : ‖q‖ < 2 * (2 : ℝ) ^ (j + 1) := by linarith
  have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h2j1 : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
  have hσ := infS_pos (d := d) hr hqpos hpos1
  have hcond : ∀ ζ : ℂ, ‖ζ‖ < 2 * infS d r ‖q‖ (2 ^ (j + 1)) →
      ‖ζ‖ < 2 * r ∧ ‖ζ‖ ^ d * (2 : ℝ) ^ (j + 1) < 128 * ‖q‖ :=
    fun ζ hζ => inf_disc_cap hd hr hqpos hpos1 hζ
  have hA' : DifferentiableOn ℂ (F (2 ^ (j + 1)) q)
      (Metric.ball 0 (2 * infS d r ‖q‖ (2 ^ (j + 1)))) :=
    hFan _ q h2j1 hq hq1 _ hcond
  have hB' : DifferentiableOn ℂ (F (2 ^ j) q)
      (Metric.ball 0 (2 * infS d r ‖q‖ (2 ^ (j + 1)))) :=
    hFan _ q h2j hq hj _ (fun ζ hζ => by
      obtain ⟨h1, h2⟩ := hcond ζ hζ
      refine ⟨h1, ?_⟩
      have hζ0 : 0 ≤ ‖ζ‖ ^ d := pow_nonneg (norm_nonneg ζ) d
      nlinarith)
  have hball : (0 : ℝ) < 2 * infS d r ‖q‖ (2 ^ (j + 1)) := by linarith
  have hAa : AnalyticAt ℂ (F (2 ^ (j + 1)) q) 0 := hA'.analyticAt (Metric.ball_mem_nhds 0 hball)
  have hBa : AnalyticAt ℂ (F (2 ^ j) q) 0 := hB'.analyticAt (Metric.ball_mem_nhds 0 hball)
  have hdiffg : DifferentiableOn ℂ (fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ)
      (Metric.ball 0 (2 * infS d r ‖q‖ (2 ^ (j + 1)))) := hA'.sub hB'
  have hsph : ∀ ζ ∈ Metric.sphere (0 : ℂ) (infS d r ‖q‖ (2 ^ (j + 1))),
      ‖(fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ) ζ‖ ≤
        A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j) := by
    intro ζ hζ
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    have hlt : ‖ζ‖ < 2 * infS d r ‖q‖ (2 ^ (j + 1)) := by linarith
    obtain ⟨hz1, hz2'⟩ := hcond ζ hlt
    show ‖F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ‖ ≤ _
    rw [norm_sub_rev]
    exact hFst (2 ^ j) (2 ^ (j + 1)) q ζ h2j hle1 hle2 hq hj hz1 hz2'
  have hcoef : ∀ α : ℕ, infTc F (2 ^ (j + 1)) q α - infTc F (2 ^ j) q α =
      iteratedDeriv α (fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ) 0 / (α.factorial : ℂ) :=
    fun α => inf_increment_eq F q (2 ^ j) (2 ^ (j + 1)) α hBa hAa
  rw [Finset.sum_congr rfl (fun α _ => by rw [hcoef α])]
  have hcapz : ‖z‖ ^ d * (2 : ℝ) ^ (j + 1) < 128 * ‖q‖ := by
    have hz0 : 0 ≤ ‖z‖ ^ d := pow_nonneg (norm_nonneg z) d
    nlinarith
  have hM0 : 0 ≤ A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j) := by positivity
  have hgz : ‖(fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ) z‖ ≤
      A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j) := by
    show ‖F (2 ^ (j + 1)) q z - F (2 ^ j) q z‖ ≤ _
    rw [norm_sub_rev]
    exact hFst (2 ^ j) (2 ^ (j + 1)) q z h2j hle1 hle2 hq hj hz2 hcapz
  have hinv_sharp := inf_sigma_inv_sharp (d := d) (r := r) (x := ‖q‖) (R := 2 ^ (j + 1)) hr hqpos hpos1
  have hinv_u := inf_inv_u_le (d := d) hd (x := ‖q‖) (R := 2 ^ (j + 1)) (by linarith) (by linarith)
  have hinv : 1 / infS d r ‖q‖ (2 ^ (j + 1)) ≤ 2 / r + 4 * 2 ^ j := by
    have : 2 / infU d ‖q‖ (2 ^ (j + 1)) = 2 * (1 / infU d ‖q‖ (2 ^ (j + 1))) := by ring
    have h4 : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    linarith
  by_cases hfar : ‖z‖ ≤ infS d r ‖q‖ (2 ^ (j + 1)) / 2
  · -- Taylor bound inside the half working radius
    have hT := inf_taylor_rem (g := fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ) N hσ hdiffg hsph hfar
    have hθ : ‖z‖ / infS d r ‖q‖ (2 ^ (j + 1)) ≤ (2 / r + 4 * 2 ^ j) * ‖z‖ := by
      rw [div_eq_mul_one_div]
      nlinarith [norm_nonneg z]
    have hθN : (‖z‖ / infS d r ‖q‖ (2 ^ (j + 1))) ^ N ≤ ((2 / r + 4 * 2 ^ j) * ‖z‖) ^ N :=
      pow_le_pow_left₀ (by positivity) hθ N
    have hmain : 2 * (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j)) *
        (‖z‖ / infS d r ‖q‖ (2 ^ (j + 1))) ^ N ≤
        2 * (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j)) * (2 / r + 4 * 2 ^ j) ^ N * ‖z‖ ^ N := by
      calc 2 * (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j)) *
            (‖z‖ / infS d r ‖q‖ (2 ^ (j + 1))) ^ N
          ≤ 2 * (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j)) *
            ((2 / r + 4 * 2 ^ j) * ‖z‖) ^ N := mul_le_mul_of_nonneg_left hθN (by positivity)
        _ = 2 * (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j)) * (2 / r + 4 * 2 ^ j) ^ N * ‖z‖ ^ N := by
          rw [mul_pow]
          ring
    have hif : (0 : ℝ) ≤ (if R < 2 ^ (j + 2) * 4 ^ d then (1 + N * 5 ^ N) *
        (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j)) else 0) := by
      split_ifs
      · positivity
      · exact le_rfl
    have hT' : ‖(fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ) z -
        ∑ α ∈ Finset.range N, (iteratedDeriv α (fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ) 0 /
          (α.factorial : ℂ)) * z ^ α‖ ≤
        2 * (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j)) * (‖z‖ / infS d r ‖q‖ (2 ^ (j + 1))) ^ N := hT
    have hfin := hT'.trans hmain
    show ‖(fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ) z -
        ∑ α ∈ Finset.range N, (iteratedDeriv α (fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ) 0 /
          (α.factorial : ℂ)) * z ^ α‖ ≤ _
    linarith [hif]
  · -- crude bound: the anchor is below `2^(j+2) 4^d`
    push_neg at hfar
    have hRlt : R < 2 ^ (j + 2) * 4 ^ d := by
      by_contra hcon
      push_neg at hcon
      have hRR' : 2 * 4 ^ d * (2 : ℝ) ^ (j + 1) ≤ R := by
        have : (2 : ℝ) ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [pow_succ]; ring
        rw [this] at hcon
        linarith
      exact absurd (inf_far hd hr hqpos hpos1 hRR' hzr hcap) (not_le.mpr hfar)
    rw [if_pos hRlt]
    -- the working ratio `‖z‖ / infS` is at most five
    have hzu : ‖z‖ < 2 * infU d ‖q‖ (2 ^ (j + 1)) := by
      have hu := infU_pow hd hqpos.le hpos1
      by_contra hcon
      push_neg at hcon
      have h1 : (2 * infU d ‖q‖ (2 ^ (j + 1))) ^ d ≤ ‖z‖ ^ d :=
        pow_le_pow_left₀ (mul_nonneg (by norm_num) (infU_pos (d := d) hqpos hpos1).le) hcon d
      have h2 : (2 * infU d ‖q‖ (2 ^ (j + 1))) ^ d = 2 ^ d * infU d ‖q‖ (2 ^ (j + 1)) ^ d := mul_pow _ _ _
      have h3 : (2 : ℝ) ≤ 2 ^ d := le_self_pow₀ (by norm_num) hd.ne'
      have h4 : ‖z‖ ^ d * (2 : ℝ) ^ (j + 1) < 128 * ‖q‖ := by
        have hz0 : 0 ≤ ‖z‖ ^ d := pow_nonneg (norm_nonneg z) d
        nlinarith
      have h5 : (2 : ℝ) ^ d * infU d ‖q‖ (2 ^ (j + 1)) ^ d * 2 ^ (j + 1) ≤ ‖z‖ ^ d * 2 ^ (j + 1) :=
        mul_le_mul_of_nonneg_right (by rw [← h2]; exact h1) (by positivity)
      have h6 : infU d ‖q‖ (2 ^ (j + 1)) ^ d * (2 : ℝ) ^ (j + 1) = 64 * ‖q‖ := by
        rw [hu]
        field_simp
      nlinarith
    have hθ5 : ‖z‖ / infS d r ‖q‖ (2 ^ (j + 1)) ≤ 5 := by
      rw [div_eq_mul_one_div]
      have hu0 := infU_pos (d := d) hqpos hpos1
      have hA1 : ‖z‖ * (1 / infS d r ‖q‖ (2 ^ (j + 1))) ≤ ‖z‖ * (2 / r + 2 / infU d ‖q‖ (2 ^ (j + 1))) :=
        mul_le_mul_of_nonneg_left (inf_sigma_inv_sharp (d := d) hr hqpos hpos1) (norm_nonneg z)
      have e1 : ‖z‖ * (2 / r) ≤ 1 / 2 := by
        have : ‖z‖ * (2 / r) ≤ (r / 4) * (2 / r) := mul_le_mul_of_nonneg_right hzr.le (by positivity)
        have e : (r / 4) * (2 / r) = 1 / 2 := by field_simp; norm_num
        linarith
      have e2 : ‖z‖ * (2 / infU d ‖q‖ (2 ^ (j + 1))) ≤ 4 := by
        have : ‖z‖ * (2 / infU d ‖q‖ (2 ^ (j + 1))) ≤ (2 * infU d ‖q‖ (2 ^ (j + 1))) * (2 / infU d ‖q‖ (2 ^ (j + 1))) :=
          mul_le_mul_of_nonneg_right hzu.le (by positivity)
        have e : (2 * infU d ‖q‖ (2 ^ (j + 1))) * (2 / infU d ‖q‖ (2 ^ (j + 1))) = 4 := by
          have hu0 := (infU_pos (d := d) hqpos hpos1).ne'
          field_simp
          norm_num
        linarith
      nlinarith
    -- each coefficient is bounded by `M (‖z‖/σ)^α`
    have hcoefb : ∀ α ∈ Finset.range N,
        ‖(iteratedDeriv α (fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ) 0 / (α.factorial : ℂ)) * z ^ α‖ ≤
          (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j)) * 5 ^ N := by
      intro α hα
      have hα' : ‖iteratedDeriv α (fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ) 0 / (α.factorial : ℂ)‖ ≤
          (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j)) / infS d r ‖q‖ (2 ^ (j + 1)) ^ α := by
        rw [← hcoef α]
        exact inf_increment_coef (d := d) hd hr (F := F) hFan hFst hq hq2 j hj α
      rw [norm_mul, norm_pow]
      have hσα : (0 : ℝ) < infS d r ‖q‖ (2 ^ (j + 1)) ^ α := pow_pos hσ α
      have hθα : ‖z‖ ^ α / infS d r ‖q‖ (2 ^ (j + 1)) ^ α ≤ 5 ^ N := by
        rw [← div_pow]
        have : (‖z‖ / infS d r ‖q‖ (2 ^ (j + 1))) ^ α ≤ 5 ^ α :=
          pow_le_pow_left₀ (by positivity) (by simpa using hθ5) α
        have h5 : (5 : ℝ) ^ α ≤ 5 ^ N := pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hα).le
        linarith
      calc ‖iteratedDeriv α (fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ) 0 / (α.factorial : ℂ)‖ * ‖z‖ ^ α
          ≤ (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j)) / infS d r ‖q‖ (2 ^ (j + 1)) ^ α * ‖z‖ ^ α :=
            mul_le_mul_of_nonneg_right hα' (by positivity)
        _ = (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j)) * (‖z‖ ^ α / infS d r ‖q‖ (2 ^ (j + 1)) ^ α) := by
            ring
        _ ≤ (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j)) * 5 ^ N :=
            mul_le_mul_of_nonneg_left hθα hM0
    have hsum_le := Finset.sum_le_sum hcoefb
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
    have hgz' : ‖(fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ) z‖ ≤
        A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j) := hgz
    have htri := norm_sub_le ((fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ) z)
      (∑ α ∈ Finset.range N, (iteratedDeriv α (fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ) 0 /
          (α.factorial : ℂ)) * z ^ α)
    have hsn := norm_sum_le (Finset.range N)
      (fun α => (iteratedDeriv α (fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ) 0 / (α.factorial : ℂ)) * z ^ α)
    show ‖(fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ) z -
        ∑ α ∈ Finset.range N, (iteratedDeriv α (fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ) 0 /
          (α.factorial : ℂ)) * z ^ α‖ ≤ _
    have hnn : (0 : ℝ) ≤ 2 * (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j)) *
        (2 / r + 4 * 2 ^ j) ^ N * ‖z‖ ^ N := by positivity
    have hcr : ‖(fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ) z -
        ∑ α ∈ Finset.range N, (iteratedDeriv α (fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ) 0 /
          (α.factorial : ℂ)) * z ^ α‖ ≤ (1 + N * 5 ^ N) * (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j)) := by
      have hsn' : ‖∑ α ∈ Finset.range N, (iteratedDeriv α (fun ζ => F (2 ^ (j + 1)) q ζ - F (2 ^ j) q ζ) 0 /
          (α.factorial : ℂ)) * z ^ α‖ ≤ N * ((A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j)) * 5 ^ N) :=
        hsn.trans hsum_le
      nlinarith
    linarith [hcr, hnn]

/-- The cap radius is at least one when the anchor is below the inner clock. -/
private lemma inf_u_ge_one {d : ℕ} (hd : 0 < d) {x R : ℝ} (hx : 0 < x) (hR : 0 < R) (hRx : R ≤ x) :
    1 ≤ infU d x R := by
  have hupow := infU_pow hd hx.le hR
  have hu0 := infU_pos (d := d) hx hR
  by_contra hcon
  push_neg at hcon
  have h1 : infU d x R ^ d < 1 := pow_lt_one₀ hu0.le hcon hd.ne'
  have h2 : 1 ≤ 64 * x / R := by
    rw [le_div_iff₀ hR]
    linarith
  linarith

/-- The Taylor remainder of the family below the inner clock, uniform in the anchor, and its coefficients differ from
the infinite-anchor jets by a factor `R⁻¹^N`. -/
private lemma inf_rem_small {d : ℕ} (hd : 0 < d) {r G A c P : ℝ} (hr : 0 < r) (hc : 0 < c) (hA : 0 ≤ A)
    (hP : 0 < P) (hG : 0 ≤ G)
    {Qs : ℂ → Prop} {F : ℝ → ℂ → ℂ → ℂ}
    (hFan : ∀ (R : ℝ) (q : ℂ), 1 ≤ R → Qs q → ‖q‖ < 2 * R → ∀ ρ : ℝ,
      (∀ ζ : ℂ, ‖ζ‖ < ρ → ‖ζ‖ < 2 * r ∧ ‖ζ‖ ^ d * R < 128 * ‖q‖) →
      DifferentiableOn ℂ (F R q) (Metric.ball 0 ρ))
    (hFbd : ∀ (R : ℝ) (q ζ : ℂ), 1 ≤ R → Qs q → ‖q‖ < 2 * R → ‖ζ‖ < 2 * r →
      ‖ζ‖ ^ d * R < 128 * ‖q‖ → ‖F R q ζ‖ ≤ G)
    (hFst : ∀ (R R' : ℝ) (q ζ : ℂ), 1 ≤ R → R ≤ R' → R' ≤ 2 * R → Qs q → ‖q‖ < 2 * R →
      ‖ζ‖ < 2 * r → ‖ζ‖ ^ d * R' < 128 * ‖q‖ →
      ‖F R q ζ - F R' q ζ‖ ≤ A * (1 + R) ^ P * Real.exp (-c * R))
    (hQ2 : ∀ q, Qs q → 2 ≤ ‖q‖) (N : ℕ) (KJ : ℕ → ℝ) (hKJ0 : ∀ α, 0 ≤ KJ α)
    (hKJ : ∀ α : ℕ, ∀ q : ℂ, Qs q → ∀ m : ℕ, ‖q‖ < 2 * 2 ^ m →
      ‖infJet F q α - infTc F ((2 : ℝ) ^ m) q α‖ ≤ KJ α * Real.exp (-(c / 2) * 2 ^ m))
    (K1 K2 : ℝ) (hK1pos : 0 < K1) (hK2pos : 0 < K2)
    (hK1 : ∀ R : ℝ, 1 ≤ R → A * (1 + R) ^ P * Real.exp (-c * R) ≤ K1 * (R⁻¹) ^ N)
    (hK2 : ∀ R : ℝ, 1 ≤ R → 1 * (1 + R) ^ (0 : ℝ) * Real.exp (-(c / 2) * R) ≤ K2 * (R⁻¹) ^ N) :
    ∀ q : ℂ, Qs q → ∀ k0 : ℕ, (2 : ℝ) ^ k0 ≤ ‖q‖ → ‖q‖ < 2 * 2 ^ k0 →
      ∀ (R : ℝ) (z : ℂ), 1 ≤ R → R ≤ 2 ^ k0 → ‖q‖ < 2 * R → ‖z‖ < min r 1 / 4 → ‖z‖ < r →
        ‖F R q z - ∑ α ∈ Finset.range N, infJet F q α * z ^ α‖ ≤
          2 * G * (2 / r + 2) ^ N * ‖z‖ ^ N +
            (∑ α ∈ Finset.range N, ((2 / r + 2) ^ α * K1 + KJ α * K2) * r ^ α) * (R⁻¹) ^ N := by
  set Lb : ℝ := 2 / r + 2 with hLb
  have hLb0 : 0 ≤ Lb := by rw [hLb]; positivity
  intro q hq k0 hk0 hk0' R z hR hRB hqR hz hzr
  have hqpos : (0 : ℝ) < ‖q‖ := by linarith [hQ2 q hq]
  have hRx : R ≤ ‖q‖ := le_trans hRB hk0
  have hR0 : (0 : ℝ) < R := by linarith
  have hB0 : (0 : ℝ) < 2 ^ k0 := by positivity
  -- Taylor remainder of the family at the anchor `R`
  have hσ1 : 1 ≤ infU d ‖q‖ R := inf_u_ge_one hd hqpos hR0 hRx
  have hzσ : ‖z‖ ≤ infS d r ‖q‖ R / 2 := by
    have h1 : min r 1 ≤ min r (infU d ‖q‖ R) := min_le_min le_rfl hσ1
    unfold infS
    linarith
  have hT := inf_base_taylor hd hr hFan hFbd hq hqpos hR hqR N hzσ
  have hinvR : 1 / infS d r ‖q‖ R ≤ Lb := inf_sigma_inv_base hd hr hqpos hR0 hRx
  have hθ : ‖z‖ / infS d r ‖q‖ R ≤ Lb * ‖z‖ := by
    rw [div_eq_mul_one_div]
    nlinarith [norm_nonneg z]
  have hθN : (‖z‖ / infS d r ‖q‖ R) ^ N ≤ (Lb * ‖z‖) ^ N :=
    pow_le_pow_left₀ (div_nonneg (norm_nonneg z) (infS_pos (d := d) hr hqpos hR0).le) hθ N
  have hTbound : ‖F R q z - ∑ α ∈ Finset.range N, infTc F R q α * z ^ α‖ ≤ 2 * G * Lb ^ N * ‖z‖ ^ N := by
    refine hT.trans ?_
    have h2 : 2 * G * (Lb * ‖z‖) ^ N = 2 * G * Lb ^ N * ‖z‖ ^ N := by rw [mul_pow]; ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_left hθN (by positivity)
  -- coefficients at `R` against the jets
  have hB2R : (2 : ℝ) ^ k0 ≤ 2 * R := by linarith
  have hinvB : 1 / infS d r ‖q‖ ((2 : ℝ) ^ k0) ≤ Lb := inf_sigma_inv_base hd hr hqpos hB0 hk0
  have hcoef : ∀ α : ℕ, ‖infJet F q α - infTc F R q α‖ ≤ (Lb ^ α * K1 + KJ α * K2) * (R⁻¹) ^ N := by
    intro α
    have hp := inf_pair_coef hd hr hFan hFst hq hqpos hR hRB hB2R hqR α
    have hJ := hKJ α q hq k0 hk0'
    have hσα : 1 / infS d r ‖q‖ ((2 : ℝ) ^ k0) ^ α ≤ Lb ^ α := by
      rw [← one_div_pow]
      exact pow_le_pow_left₀ (one_div_nonneg.2 (infS_pos (d := d) hr hqpos hB0).le) hinvB α
    have hpair' : A * (1 + R) ^ P * Real.exp (-c * R) / infS d r ‖q‖ ((2 : ℝ) ^ k0) ^ α ≤
        A * (1 + R) ^ P * Real.exp (-c * R) * Lb ^ α := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hσα (by positivity)
    have hK1' : A * (1 + R) ^ P * Real.exp (-c * R) ≤ K1 * (R⁻¹) ^ N := hK1 R hR
    have hexpR : Real.exp (-(c / 2) * (2 : ℝ) ^ k0) ≤ Real.exp (-(c / 2) * R) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hK2' : Real.exp (-(c / 2) * R) ≤ K2 * (R⁻¹) ^ N := by
      have := hK2 R hR
      simpa [Real.rpow_zero] using this
    have hJ' : ‖infJet F q α - infTc F R q α‖ ≤
        KJ α * Real.exp (-(c / 2) * (2 : ℝ) ^ k0) + A * (1 + R) ^ P * Real.exp (-c * R) * Lb ^ α := by
      have e : infJet F q α - infTc F R q α =
          (infJet F q α - infTc F ((2 : ℝ) ^ k0) q α) + (infTc F ((2 : ℝ) ^ k0) q α - infTc F R q α) := by ring
      rw [e]
      have hp' : ‖infTc F ((2 : ℝ) ^ k0) q α - infTc F R q α‖ ≤
          A * (1 + R) ^ P * Real.exp (-c * R) * Lb ^ α := hp.trans hpair'
      have htri := norm_add_le (infJet F q α - infTc F ((2 : ℝ) ^ k0) q α)
        (infTc F ((2 : ℝ) ^ k0) q α - infTc F R q α)
      linarith
    have hKJe : KJ α * Real.exp (-(c / 2) * (2 : ℝ) ^ k0) ≤ KJ α * (K2 * (R⁻¹) ^ N) :=
      mul_le_mul_of_nonneg_left (hexpR.trans hK2') (hKJ0 α)
    have hK1L : A * (1 + R) ^ P * Real.exp (-c * R) * Lb ^ α ≤ K1 * (R⁻¹) ^ N * Lb ^ α :=
      mul_le_mul_of_nonneg_right hK1' (by positivity)
    have e1 : (Lb ^ α * K1 + KJ α * K2) * (R⁻¹) ^ N = K1 * (R⁻¹) ^ N * Lb ^ α + KJ α * (K2 * (R⁻¹) ^ N) := by
      ring
    rw [e1]
    linarith
  -- assemble the remainder
  have hsplit : F R q z - ∑ α ∈ Finset.range N, infJet F q α * z ^ α =
      (F R q z - ∑ α ∈ Finset.range N, infTc F R q α * z ^ α) -
        ∑ α ∈ Finset.range N, (infJet F q α - infTc F R q α) * z ^ α := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  have hsum : ‖∑ α ∈ Finset.range N, (infJet F q α - infTc F R q α) * z ^ α‖ ≤
      ∑ α ∈ Finset.range N, (Lb ^ α * K1 + KJ α * K2) * r ^ α * (R⁻¹) ^ N := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α hα => ?_)
    rw [norm_mul, norm_pow]
    have hzα : ‖z‖ ^ α ≤ r ^ α := pow_le_pow_left₀ (norm_nonneg z) hzr.le α
    have hc' := hcoef α
    calc ‖infJet F q α - infTc F R q α‖ * ‖z‖ ^ α
        ≤ (Lb ^ α * K1 + KJ α * K2) * (R⁻¹) ^ N * r ^ α :=
          mul_le_mul hc' hzα (pow_nonneg (norm_nonneg z) α)
            (mul_nonneg (add_nonneg (mul_nonneg (pow_nonneg hLb0 α) hK1pos.le)
              (mul_nonneg (hKJ0 α) hK2pos.le)) (pow_nonneg (inv_nonneg.2 hR0.le) N))
      _ = (Lb ^ α * K1 + KJ α * K2) * r ^ α * (R⁻¹) ^ N := by ring
  have hsum' : ∑ α ∈ Finset.range N, (Lb ^ α * K1 + KJ α * K2) * r ^ α * (R⁻¹) ^ N =
      (∑ α ∈ Finset.range N, (Lb ^ α * K1 + KJ α * K2) * r ^ α) * (R⁻¹) ^ N := by
    rw [Finset.sum_mul]
  have htri := norm_sub_le (F R q z - ∑ α ∈ Finset.range N, infTc F R q α * z ^ α)
    (∑ α ∈ Finset.range N, (infJet F q α - infTc F R q α) * z ^ α)
  linarith [hTbound, hsum, hsum', htri]

/-- Summability of the dyadic exponential weights. -/
private lemma inf_summable_exp {κ : ℝ} (hκ : 0 < κ) :
    Summable (fun j : ℕ => Real.exp (-κ * 2 ^ j)) := by
  have hρ0 : 0 < Real.exp (-κ) := Real.exp_pos _
  have hρ1 : Real.exp (-κ) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  refine Summable.of_nonneg_of_le (fun j => (Real.exp_pos _).le) (fun j => ?_)
    ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left (Real.exp (-κ * 2 ^ 0)))
  have h := inf_exp_geom hκ 0 j
  simpa [mul_comm] using h

/-- Telescoping of a complex sequence. -/
private lemma inf_tele (T : ℕ → ℂ) (k0 K : ℕ) (h : k0 ≤ K) :
    T K = T k0 + ∑ j ∈ Finset.Ico k0 K, (T (j + 1) - T j) := by
  induction K, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    ring

/-- The near-anchor part of the dyadic telescoping sum is bounded by the first excluded weight. -/
private lemma inf_near_sum {κ Ks : ℝ} (hκ : 0 < κ) (hKs : 0 ≤ Ks) (k0 K J0 : ℕ) :
    ∑ j ∈ Finset.Ico k0 K, (if J0 ≤ j then Ks * Real.exp (-κ * 2 ^ j) else 0) ≤
      Ks * Real.exp (-κ * 2 ^ J0) * (1 - Real.exp (-κ))⁻¹ := by
  have hρ0 : 0 < Real.exp (-κ) := Real.exp_pos _
  have hρ1 : Real.exp (-κ) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  rw [← Finset.sum_filter]
  have hsub : (Finset.Ico k0 K).filter (fun j => J0 ≤ j) ⊆ (Finset.range K).image (fun t => J0 + t) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_Ico] at hj
    rw [Finset.mem_image]
    exact ⟨j - J0, Finset.mem_range.2 (by omega), by omega⟩
  calc ∑ j ∈ (Finset.Ico k0 K).filter (fun j => J0 ≤ j), Ks * Real.exp (-κ * 2 ^ j)
      ≤ ∑ j ∈ (Finset.range K).image (fun t => J0 + t), Ks * Real.exp (-κ * 2 ^ j) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => mul_nonneg hKs (Real.exp_pos _).le)
    _ = ∑ t ∈ Finset.range K, Ks * Real.exp (-κ * 2 ^ (J0 + t)) :=
        Finset.sum_image (fun a _ b _ h => by simpa using h)
    _ ≤ ∑ t ∈ Finset.range K, Ks * (Real.exp (-κ * 2 ^ J0) * Real.exp (-κ) ^ t) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (inf_exp_geom hκ J0 t) hKs
    _ = Ks * Real.exp (-κ * 2 ^ J0) * ∑ t ∈ Finset.range K, Real.exp (-κ) ^ t := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
    _ ≤ Ks * Real.exp (-κ * 2 ^ J0) * (1 - Real.exp (-κ))⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hKs (Real.exp_pos _).le)
        rw [← tsum_geometric_of_lt_one hρ0.le hρ1]
        exact (summable_geometric_of_lt_one hρ0.le hρ1).sum_le_tsum _ (fun t _ => pow_nonneg hρ0.le t)

/-- The remainder above the inner clock: the dyadic telescoping from the base anchor `2^k0` up to the anchor `R`. -/
private lemma inf_rem_big {d : ℕ} (hd : 0 < d) {r G A c P : ℝ} (hr : 0 < r) (hc : 0 < c) (hA : 0 ≤ A)
    (hP : 0 < P) (hG : 0 ≤ G)
    {Qs : ℂ → Prop} {F : ℝ → ℂ → ℂ → ℂ}
    (hFan : ∀ (R : ℝ) (q : ℂ), 1 ≤ R → Qs q → ‖q‖ < 2 * R → ∀ ρ : ℝ,
      (∀ ζ : ℂ, ‖ζ‖ < ρ → ‖ζ‖ < 2 * r ∧ ‖ζ‖ ^ d * R < 128 * ‖q‖) →
      DifferentiableOn ℂ (F R q) (Metric.ball 0 ρ))
    (hFbd : ∀ (R : ℝ) (q ζ : ℂ), 1 ≤ R → Qs q → ‖q‖ < 2 * R → ‖ζ‖ < 2 * r →
      ‖ζ‖ ^ d * R < 128 * ‖q‖ → ‖F R q ζ‖ ≤ G)
    (hFst : ∀ (R R' : ℝ) (q ζ : ℂ), 1 ≤ R → R ≤ R' → R' ≤ 2 * R → Qs q → ‖q‖ < 2 * R →
      ‖ζ‖ < 2 * r → ‖ζ‖ ^ d * R' < 128 * ‖q‖ →
      ‖F R q ζ - F R' q ζ‖ ≤ A * (1 + R) ^ P * Real.exp (-c * R))
    (hQ2 : ∀ q, Qs q → 2 ≤ ‖q‖) (N : ℕ) (KJ : ℕ → ℝ) (hKJ0 : ∀ α, 0 ≤ KJ α)
    (hKJ : ∀ α : ℕ, ∀ q : ℂ, Qs q → ∀ m : ℕ, ‖q‖ < 2 * 2 ^ m →
      ‖infJet F q α - infTc F ((2 : ℝ) ^ m) q α‖ ≤ KJ α * Real.exp (-(c / 2) * 2 ^ m))
    (Cp Cq K1 K2 : ℝ) (hCp0 : 0 ≤ Cp) (hCq0 : 0 ≤ Cq) (hK1pos : 0 < K1) (hK2pos : 0 < K2)
    (hCpb : ∀ X : ℝ, 0 ≤ X → (1 + X) ^ P * Real.exp (-c * X) ≤ Cp * Real.exp (-(c / 2) * X))
    (hCqb : ∀ X : ℝ, 0 ≤ X → (1 + X) ^ (P + N) * Real.exp (-c * X) ≤ Cq * Real.exp (-(c / 2) * X))
    (hK1 : ∀ R : ℝ, 1 ≤ R → A * (1 + R) ^ P * Real.exp (-c * R) ≤ K1 * (R⁻¹) ^ N)
    (hK2 : ∀ R : ℝ, 1 ≤ R → 1 * (1 + R) ^ (0 : ℝ) * Real.exp (-(c / 2) * R) ≤ K2 * (R⁻¹) ^ N) :
    ∀ q : ℂ, Qs q → ∀ k0 : ℕ, (2 : ℝ) ^ k0 ≤ ‖q‖ → ‖q‖ < 2 * 2 ^ k0 →
      ∀ (R : ℝ) (z : ℂ), (2 : ℝ) ^ k0 ≤ R → ‖q‖ < 2 * R → ‖z‖ < min r 1 / 4 → ‖z‖ < r →
        ‖z‖ ^ d * R < 128 * ‖q‖ →
        ‖F R q z - ∑ α ∈ Finset.range N, infJet F q α * z ^ α‖ ≤
          (2 * G * (2 / r + 2) ^ N + 2 * ∑' j : ℕ, A * (2 / r + 4) ^ N * Cq * Real.exp (-(c / 2) * 2 ^ j)) * ‖z‖ ^ N +
            (K1 * 2 ^ N + (1 + N * 5 ^ N) * (A * Cp) * K2 * (4 * 4 ^ d) ^ N * (1 - Real.exp (-(c / 2)))⁻¹ +
              ∑ α ∈ Finset.range N, KJ α * K2 * 2 ^ N * r ^ α) * (R⁻¹) ^ N := by
  set ρ : ℝ := Real.exp (-(c / 2)) with hρdef
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := by
    rw [hρdef, Real.exp_lt_one_iff]
    linarith
  set Ks : ℝ := A * (2 / r + 4) ^ N * Cq with hKsdef
  set Kn : ℝ := A * Cp with hKndef
  set S0 : ℝ := ∑' j : ℕ, Ks * Real.exp (-(c / 2) * 2 ^ j) with hS0def
  have hKs0 : 0 ≤ Ks := by rw [hKsdef]; positivity
  have hKn0 : 0 ≤ Kn := by rw [hKndef]; positivity
  have hsumS : Summable (fun j : ℕ => Ks * Real.exp (-(c / 2) * 2 ^ j)) :=
    (inf_summable_exp (by linarith : 0 < c / 2)).mul_left Ks
  -- the far weights: `M_j (2/r + 4 2^j)^N ≤ Ks e^{-(c/2) 2^j}`
  have hfar_w : ∀ j : ℕ, A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j) * (2 / r + 4 * 2 ^ j) ^ N ≤
      Ks * Real.exp (-(c / 2) * 2 ^ j) := by
    intro j
    have hX0 : (0 : ℝ) ≤ 2 ^ j := by positivity
    have hlin : (2 / r + 4 * 2 ^ j) ≤ (2 / r + 4) * (1 + 2 ^ j) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 / r by positivity) hX0]
    have hpowN : (2 / r + 4 * 2 ^ j) ^ N ≤ ((2 / r + 4) * (1 + 2 ^ j)) ^ N :=
      pow_le_pow_left₀ (by positivity) hlin N
    have hcomb : A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j) * ((2 / r + 4) * (1 + 2 ^ j)) ^ N =
        A * (2 / r + 4) ^ N * ((1 + (2 : ℝ) ^ j) ^ (P + N) * Real.exp (-c * 2 ^ j)) := by
      rw [mul_pow, Real.rpow_add (by positivity), Real.rpow_natCast]
      ring
    have hq := hCqb (2 ^ j) hX0
    calc A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j) * (2 / r + 4 * 2 ^ j) ^ N
        ≤ A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j) * ((2 / r + 4) * (1 + 2 ^ j)) ^ N :=
          mul_le_mul_of_nonneg_left hpowN (by positivity)
      _ = A * (2 / r + 4) ^ N * ((1 + (2 : ℝ) ^ j) ^ (P + N) * Real.exp (-c * 2 ^ j)) := hcomb
      _ ≤ A * (2 / r + 4) ^ N * (Cq * Real.exp (-(c / 2) * 2 ^ j)) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = Ks * Real.exp (-(c / 2) * 2 ^ j) := by rw [hKsdef]; ring
  -- the near weights: `M_j ≤ Kn e^{-(c/2) 2^j}`
  have hnear_w : ∀ j : ℕ, A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j) ≤
      Kn * Real.exp (-(c / 2) * 2 ^ j) := by
    intro j
    have hX0 : (0 : ℝ) ≤ 2 ^ j := by positivity
    have hp := hCpb (2 ^ j) hX0
    calc A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j)
        = A * ((1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j)) := by ring
      _ ≤ A * (Cp * Real.exp (-(c / 2) * 2 ^ j)) := mul_le_mul_of_nonneg_left hp hA
      _ = Kn * Real.exp (-(c / 2) * 2 ^ j) := by rw [hKndef]; ring
  intro q hq k0 hk0 hk0' R z hRk hqR hz hzr hcap
  have hq2 := hQ2 q hq
  have hqpos : (0 : ℝ) < ‖q‖ := by linarith
  have hR1 : (1 : ℝ) ≤ R := le_trans (one_le_pow₀ (by norm_num)) hRk
  have hR0 : (0 : ℝ) < R := by linarith
  have hB0 : (0 : ℝ) < 2 ^ k0 := by positivity
  have hzr' : ‖z‖ < r / 4 := by
    have : min r 1 ≤ r := min_le_left _ _
    linarith
  obtain ⟨K, hK2le, hKlt⟩ := inf_dyadic_floor hR1
  have hKk0 : k0 ≤ K := by
    by_contra h
    push_neg at h
    have h1 : (2 : ℝ) ^ (K + 1) ≤ 2 ^ k0 := pow_le_pow_right₀ (by norm_num) h
    rw [pow_succ] at h1
    linarith
  have hKq : ‖q‖ < 2 * 2 ^ K := by
    have : (2 : ℝ) ^ k0 ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hKk0
    linarith
  -- the first index at which the far condition fails
  have hex : ∃ j : ℕ, R < (2 : ℝ) ^ (j + 2) * 4 ^ d := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R (one_lt_two : (1 : ℝ) < 2)
    refine ⟨n, lt_of_lt_of_le hn ?_⟩
    have h4 : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ n ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ (n + 2) ≤ 2 ^ (n + 2) * 4 ^ d := le_mul_of_one_le_right (by positivity) h4
    linarith
  classical
  set J0 := Nat.find hex with hJ0
  have hJ0spec : R < (2 : ℝ) ^ (J0 + 2) * 4 ^ d := Nat.find_spec hex
  have hX0 : (1 : ℝ) ≤ 2 ^ J0 := one_le_pow₀ (by norm_num)
  have hJinv : ((2 : ℝ) ^ J0)⁻¹ ≤ (4 * 4 ^ d) * R⁻¹ := by
    have hX : (0 : ℝ) < 2 ^ J0 := by positivity
    rw [inv_eq_one_div, show (4 * 4 ^ d) * R⁻¹ = (4 * 4 ^ d) / R by ring, div_le_div_iff₀ hX hR0]
    have h4 : (2 : ℝ) ^ (J0 + 2) = 4 * 2 ^ J0 := by rw [pow_add]; ring
    rw [h4] at hJ0spec
    nlinarith
  have hexpJ0 : Real.exp (-(c / 2) * 2 ^ J0) ≤ K2 * (4 * 4 ^ d) ^ N * (R⁻¹) ^ N := by
    have h := hK2 (2 ^ J0) hX0
    simp only [Real.rpow_zero, one_mul] at h
    have hpow : ((2 : ℝ) ^ J0)⁻¹ ^ N ≤ ((4 * 4 ^ d) * R⁻¹) ^ N :=
      pow_le_pow_left₀ (by positivity) hJinv N
    rw [mul_pow] at hpow
    calc Real.exp (-(c / 2) * 2 ^ J0) ≤ K2 * ((2 : ℝ) ^ J0)⁻¹ ^ N := h
      _ ≤ K2 * ((4 * 4 ^ d) ^ N * (R⁻¹) ^ N) := mul_le_mul_of_nonneg_left hpow hK2pos.le
      _ = K2 * (4 * 4 ^ d) ^ N * (R⁻¹) ^ N := by ring
  have hK2inv : ((2 : ℝ) ^ K)⁻¹ ≤ 2 * R⁻¹ := by
    have hX : (0 : ℝ) < 2 ^ K := by positivity
    rw [inv_eq_one_div, show 2 * R⁻¹ = 2 / R by ring, div_le_div_iff₀ hX hR0]
    linarith
  have hexpK : Real.exp (-(c / 2) * 2 ^ K) ≤ K2 * 2 ^ N * (R⁻¹) ^ N := by
    have h := hK2 (2 ^ K) (one_le_pow₀ (by norm_num))
    simp only [Real.rpow_zero, one_mul] at h
    have hpow : ((2 : ℝ) ^ K)⁻¹ ^ N ≤ (2 * R⁻¹) ^ N := pow_le_pow_left₀ (by positivity) hK2inv N
    rw [mul_pow] at hpow
    calc Real.exp (-(c / 2) * 2 ^ K) ≤ K2 * ((2 : ℝ) ^ K)⁻¹ ^ N := h
      _ ≤ K2 * (2 ^ N * (R⁻¹) ^ N) := mul_le_mul_of_nonneg_left hpow hK2pos.le
      _ = K2 * 2 ^ N * (R⁻¹) ^ N := by ring
  -- the base anchor `2^k0`
  have hu1 : 1 ≤ infU d ‖q‖ (2 ^ k0) := inf_u_ge_one hd hqpos hB0 hk0
  have hzB : ‖z‖ ≤ infS d r ‖q‖ (2 ^ k0) / 2 := by
    have h1 : min r 1 ≤ min r (infU d ‖q‖ (2 ^ k0)) := min_le_min le_rfl hu1
    unfold infS
    linarith
  have hBtay := inf_base_taylor hd hr hFan hFbd hq hqpos (R := (2 : ℝ) ^ k0) (one_le_pow₀ (by norm_num)) hk0' N hzB
  have hinvB : 1 / infS d r ‖q‖ ((2 : ℝ) ^ k0) ≤ 2 / r + 2 := inf_sigma_inv_base hd hr hqpos hB0 hk0
  have hθB : ‖z‖ / infS d r ‖q‖ ((2 : ℝ) ^ k0) ≤ (2 / r + 2) * ‖z‖ := by
    rw [div_eq_mul_one_div]
    nlinarith [norm_nonneg z]
  have hBbound : ‖F ((2 : ℝ) ^ k0) q z - ∑ α ∈ Finset.range N, infTc F ((2 : ℝ) ^ k0) q α * z ^ α‖ ≤
      2 * G * (2 / r + 2) ^ N * ‖z‖ ^ N := by
    refine hBtay.trans ?_
    have h2 : 2 * G * ((2 / r + 2) * ‖z‖) ^ N = 2 * G * (2 / r + 2) ^ N * ‖z‖ ^ N := by
      rw [mul_pow]; ring
    rw [← h2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (div_nonneg (norm_nonneg z) (infS_pos (d := d) hr hqpos hB0).le) hθB N
  -- the telescoped remainder
  set T : ℕ → ℂ := fun k => F ((2 : ℝ) ^ k) q z - ∑ α ∈ Finset.range N, infTc F ((2 : ℝ) ^ k) q α * z ^ α
    with hTdef
  have htele := inf_tele T k0 K hKk0
  have hterm : ∀ j ∈ Finset.Ico k0 K, ‖T (j + 1) - T j‖ ≤
      2 * (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j)) * (2 / r + 4 * 2 ^ j) ^ N * ‖z‖ ^ N +
        (if R < 2 ^ (j + 2) * 4 ^ d then (1 + N * 5 ^ N) * (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j))
          else 0) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hjq : ‖q‖ < 2 * 2 ^ j := by
      have : (2 : ℝ) ^ k0 ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj.1
      linarith
    have hRj : (2 : ℝ) ^ (j + 1) ≤ R :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by omega : j + 1 ≤ K)) hK2le
    have hkey := inf_inc_remainder hd hr hc hA hFan hFst hq hq2 N j hjq hRj hzr' (by linarith) hcap
    have heq : T (j + 1) - T j =
        (F (2 ^ (j + 1)) q z - F (2 ^ j) q z) -
          ∑ α ∈ Finset.range N, (infTc F (2 ^ (j + 1)) q α - infTc F (2 ^ j) q α) * z ^ α := by
      simp only [hTdef, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [heq]
    exact hkey
  -- the far part of the increments
  have hfarsum : ∑ j ∈ Finset.Ico k0 K,
      2 * (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j)) * (2 / r + 4 * 2 ^ j) ^ N * ‖z‖ ^ N ≤
        2 * ‖z‖ ^ N * S0 := by
    have h1 : ∀ j ∈ Finset.Ico k0 K,
        2 * (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j)) * (2 / r + 4 * 2 ^ j) ^ N * ‖z‖ ^ N ≤
          2 * ‖z‖ ^ N * (Ks * Real.exp (-(c / 2) * 2 ^ j)) := by
      intro j _
      have h2 := mul_le_mul_of_nonneg_left (hfar_w j) (by positivity : (0 : ℝ) ≤ 2 * ‖z‖ ^ N)
      calc 2 * (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j)) * (2 / r + 4 * 2 ^ j) ^ N * ‖z‖ ^ N
          = 2 * ‖z‖ ^ N * (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j) * (2 / r + 4 * 2 ^ j) ^ N) := by
            ring
        _ ≤ 2 * ‖z‖ ^ N * (Ks * Real.exp (-(c / 2) * 2 ^ j)) := h2
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsumS.sum_le_tsum _ (fun j _ => by positivity)) (by positivity)
  -- the near part of the increments
  have hb1 : ∀ j ∈ Finset.Ico k0 K,
      (if R < 2 ^ (j + 2) * 4 ^ d then (1 + N * 5 ^ N) * (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j))
        else 0) ≤ (1 + N * 5 ^ N) * (if J0 ≤ j then Kn * Real.exp (-(c / 2) * 2 ^ j) else 0) := by
    intro j _
    by_cases h : R < (2 : ℝ) ^ (j + 2) * 4 ^ d
    · have hJ : J0 ≤ j := Nat.find_min' hex h
      rw [if_pos h, if_pos hJ]
      exact mul_le_mul_of_nonneg_left (hnear_w j) (by positivity)
    · rw [if_neg h]
      split_ifs
      · exact mul_nonneg (by positivity) (mul_nonneg hKn0 (Real.exp_pos _).le)
      · simp
  have hnear2 := inf_near_sum (k0 := k0) (K := K) (J0 := J0) (by linarith : (0 : ℝ) < c / 2) hKn0
  have hnear3 : ∑ j ∈ Finset.Ico k0 K,
      (if R < (2 : ℝ) ^ (j + 2) * 4 ^ d then (1 + N * 5 ^ N) * (A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j))
        else 0) ≤ (1 + N * 5 ^ N) * Kn * K2 * (4 * 4 ^ d) ^ N * (1 - ρ)⁻¹ * (R⁻¹) ^ N := by
    have h0 := Finset.sum_le_sum hb1
    rw [← Finset.mul_sum] at h0
    have h1 := mul_le_mul_of_nonneg_left hnear2 (by positivity : (0 : ℝ) ≤ 1 + N * 5 ^ N)
    have h2 : Kn * Real.exp (-(c / 2) * 2 ^ J0) * (1 - ρ)⁻¹ ≤ Kn * (K2 * (4 * 4 ^ d) ^ N * (R⁻¹) ^ N) * (1 - ρ)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexpJ0 hKn0) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 + N * 5 ^ N)
    calc _ ≤ (1 + N * 5 ^ N) * ∑ j ∈ Finset.Ico k0 K, (if J0 ≤ j then Kn * Real.exp (-(c / 2) * 2 ^ j) else 0) :=
          h0
      _ ≤ (1 + N * 5 ^ N) * (Kn * Real.exp (-(c / 2) * 2 ^ J0) * (1 - ρ)⁻¹) := h1
      _ ≤ (1 + N * 5 ^ N) * (Kn * (K2 * (4 * 4 ^ d) ^ N * (R⁻¹) ^ N) * (1 - ρ)⁻¹) := h3
      _ = (1 + N * 5 ^ N) * Kn * K2 * (4 * 4 ^ d) ^ N * (1 - ρ)⁻¹ * (R⁻¹) ^ N := by ring
  -- the increments of the telescoped remainder
  have hTK : ‖T K‖ ≤ 2 * G * (2 / r + 2) ^ N * ‖z‖ ^ N + 2 * ‖z‖ ^ N * S0 +
      (1 + N * 5 ^ N) * Kn * K2 * (4 * 4 ^ d) ^ N * (1 - ρ)⁻¹ * (R⁻¹) ^ N := by
    rw [htele]
    have hT0 : ‖T k0‖ ≤ 2 * G * (2 / r + 2) ^ N * ‖z‖ ^ N := hBbound
    have hsumterms : ‖∑ j ∈ Finset.Ico k0 K, (T (j + 1) - T j)‖ ≤
        2 * ‖z‖ ^ N * S0 + (1 + N * 5 ^ N) * Kn * K2 * (4 * 4 ^ d) ^ N * (1 - ρ)⁻¹ * (R⁻¹) ^ N := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_add_distrib]
      linarith [hfarsum, hnear3]
    have htri := norm_add_le (T k0) (∑ j ∈ Finset.Ico k0 K, (T (j + 1) - T j))
    linarith [hT0, hsumterms, htri]
  -- the tails: the coefficients of order below `N` at the anchor `K`
  have htail : ‖∑ α ∈ Finset.range N, (infJet F q α - infTc F ((2 : ℝ) ^ K) q α) * z ^ α‖ ≤
      (∑ α ∈ Finset.range N, KJ α * K2 * 2 ^ N * r ^ α) * (R⁻¹) ^ N := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun α hα => ?_
    rw [norm_mul, norm_pow]
    have hJK := hKJ α q hq K hKq
    have hzα : ‖z‖ ^ α ≤ r ^ α := pow_le_pow_left₀ (norm_nonneg z) hzr.le α
    have hexpα : KJ α * Real.exp (-(c / 2) * 2 ^ K) ≤ KJ α * (K2 * 2 ^ N * (R⁻¹) ^ N) :=
      mul_le_mul_of_nonneg_left (hexpK) (hKJ0 α)
    calc ‖infJet F q α - infTc F ((2 : ℝ) ^ K) q α‖ * ‖z‖ ^ α
        ≤ KJ α * (K2 * 2 ^ N * (R⁻¹) ^ N) * r ^ α :=
          mul_le_mul (hJK.trans hexpα) hzα (pow_nonneg (norm_nonneg z) α)
            (mul_nonneg (hKJ0 α) (by positivity))
      _ = KJ α * K2 * 2 ^ N * r ^ α * (R⁻¹) ^ N := by ring
  -- the top increment from `2^K` to `R`
  have hi : ‖F R q z - F ((2 : ℝ) ^ K) q z‖ ≤ K1 * 2 ^ N * (R⁻¹) ^ N := by
    have h := hFst ((2 : ℝ) ^ K) R q z (one_le_pow₀ (by norm_num)) hK2le hKlt.le hq hKq
      (by linarith) hcap
    rw [norm_sub_rev]
    have hK1' := hK1 ((2 : ℝ) ^ K) (one_le_pow₀ (by norm_num))
    have hpowK : ((2 : ℝ) ^ K)⁻¹ ^ N ≤ (2 * R⁻¹) ^ N := pow_le_pow_left₀ (by positivity) hK2inv N
    rw [mul_pow] at hpowK
    calc ‖F ((2 : ℝ) ^ K) q z - F R q z‖ ≤ A * (1 + (2 : ℝ) ^ K) ^ P * Real.exp (-c * 2 ^ K) := h
      _ ≤ K1 * ((2 : ℝ) ^ K)⁻¹ ^ N := hK1'
      _ ≤ K1 * (2 ^ N * (R⁻¹) ^ N) := mul_le_mul_of_nonneg_left hpowK hK1pos.le
      _ = K1 * 2 ^ N * (R⁻¹) ^ N := by ring
  -- decomposition of the remainder
  have hdec : F R q z - ∑ α ∈ Finset.range N, infJet F q α * z ^ α =
      (F R q z - F ((2 : ℝ) ^ K) q z) + T K -
        ∑ α ∈ Finset.range N, (infJet F q α - infTc F ((2 : ℝ) ^ K) q α) * z ^ α := by
    simp only [hTdef, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hdec]
  have htri1 := norm_sub_le ((F R q z - F ((2 : ℝ) ^ K) q z) + T K)
    (∑ α ∈ Finset.range N, (infJet F q α - infTc F ((2 : ℝ) ^ K) q α) * z ^ α)
  have htri2 := norm_add_le (F R q z - F ((2 : ℝ) ^ K) q z) (T K)
  have e1 : (2 * G * (2 / r + 2) ^ N + 2 * S0) * ‖z‖ ^ N =
      2 * G * (2 / r + 2) ^ N * ‖z‖ ^ N + 2 * ‖z‖ ^ N * S0 := by ring
  have e2 : (K1 * 2 ^ N + (1 + N * 5 ^ N) * Kn * K2 * (4 * 4 ^ d) ^ N * (1 - ρ)⁻¹ +
      ∑ α ∈ Finset.range N, KJ α * K2 * 2 ^ N * r ^ α) * (R⁻¹) ^ N =
      K1 * 2 ^ N * (R⁻¹) ^ N + (1 + N * 5 ^ N) * Kn * K2 * (4 * 4 ^ d) ^ N * (1 - ρ)⁻¹ * (R⁻¹) ^ N +
        (∑ α ∈ Finset.range N, KJ α * K2 * 2 ^ N * r ^ α) * (R⁻¹) ^ N := by ring
  rw [e1, e2]
  linarith [htri1, htri2, hi, hTK, htail, hBbound]


/-- The infinite-anchor coefficients are bounded uniformly in the clock. -/
private lemma inf_jet_norm_le {d : ℕ} (hd : 0 < d) {r G A c P : ℝ} (hr : 0 < r) (hc : 0 < c) (hG : 0 ≤ G)
    {Qs : ℂ → Prop} {F : ℝ → ℂ → ℂ → ℂ}
    (hFan : ∀ (R : ℝ) (q : ℂ), 1 ≤ R → Qs q → ‖q‖ < 2 * R → ∀ ρ : ℝ,
      (∀ ζ : ℂ, ‖ζ‖ < ρ → ‖ζ‖ < 2 * r ∧ ‖ζ‖ ^ d * R < 128 * ‖q‖) →
      DifferentiableOn ℂ (F R q) (Metric.ball 0 ρ))
    (hFbd : ∀ (R : ℝ) (q ζ : ℂ), 1 ≤ R → Qs q → ‖q‖ < 2 * R → ‖ζ‖ < 2 * r →
      ‖ζ‖ ^ d * R < 128 * ‖q‖ → ‖F R q ζ‖ ≤ G)
    (hQ2 : ∀ q, Qs q → 2 ≤ ‖q‖) (KJ : ℕ → ℝ) (hKJ0 : ∀ α, 0 ≤ KJ α)
    (hKJ : ∀ α : ℕ, ∀ q : ℂ, Qs q → ∀ m : ℕ, ‖q‖ < 2 * 2 ^ m →
      ‖infJet F q α - infTc F ((2 : ℝ) ^ m) q α‖ ≤ KJ α * Real.exp (-(c / 2) * 2 ^ m))
    (α : ℕ) {q : ℂ} (hq : Qs q) :
    ‖infJet F q α‖ ≤ G * (2 / r + 2) ^ α + KJ α := by
  have hq2 := hQ2 q hq
  have hqpos : (0 : ℝ) < ‖q‖ := by linarith
  obtain ⟨k0, hk0, hk0'⟩ := inf_dyadic_floor (R := ‖q‖) (by linarith)
  have hB0 : (0 : ℝ) < 2 ^ k0 := by positivity
  have hbase := inf_base_coef hd hr hFan hFbd hq hqpos (R := (2 : ℝ) ^ k0)
    (one_le_pow₀ (by norm_num)) hk0' α
  have hinv : 1 / infS d r ‖q‖ ((2 : ℝ) ^ k0) ≤ 2 / r + 2 := inf_sigma_inv_base hd hr hqpos hB0 hk0
  have hσ : (0 : ℝ) < infS d r ‖q‖ ((2 : ℝ) ^ k0) := infS_pos (d := d) hr hqpos hB0
  have hG' : G / infS d r ‖q‖ ((2 : ℝ) ^ k0) ^ α ≤ G * (2 / r + 2) ^ α := by
    have hpow : (1 / infS d r ‖q‖ ((2 : ℝ) ^ k0)) ^ α ≤ (2 / r + 2) ^ α :=
      pow_le_pow_left₀ (one_div_nonneg.2 hσ.le) hinv α
    have h1 : G / infS d r ‖q‖ ((2 : ℝ) ^ k0) ^ α = G * (1 / infS d r ‖q‖ ((2 : ℝ) ^ k0)) ^ α := by
      rw [one_div_pow]
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hpow hG
  have hJ := hKJ α q hq k0 hk0'
  have hexp : Real.exp (-(c / 2) * 2 ^ k0) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : (0 : ℝ) ≤ 2 ^ k0 := by positivity
    nlinarith
  have hKJ' : KJ α * Real.exp (-(c / 2) * 2 ^ k0) ≤ KJ α := by
    have := mul_le_mul_of_nonneg_left hexp (hKJ0 α)
    linarith
  have htri := norm_add_le (infJet F q α - infTc F ((2 : ℝ) ^ k0) q α) (infTc F ((2 : ℝ) ^ k0) q α)
  rw [sub_add_cancel] at htri
  have hbase' : ‖infTc F ((2 : ℝ) ^ k0) q α‖ ≤ G * (2 / r + 2) ^ α := hbase.trans hG'
  linarith

/-- The infinite-anchor coefficients are approximated by the formal coefficients, with a rate in the clock `q`. -/
private lemma inf_formal_part {d : ℕ} (hd : 0 < d) {r G c : ℝ} (hr : 0 < r) (hc : 0 < c) (hG : 0 ≤ G)
    {Qs : ℂ → Prop} {F : ℝ → ℂ → ℂ → ℂ} {f : ℕ → ℂ → ℂ} {ρ0 : ℝ} (hρ0 : r ≤ ρ0)
    (hFan : ∀ (R : ℝ) (q : ℂ), 1 ≤ R → Qs q → ‖q‖ < 2 * R → ∀ ρ : ℝ,
      (∀ ζ : ℂ, ‖ζ‖ < ρ → ‖ζ‖ < 2 * r ∧ ‖ζ‖ ^ d * R < 128 * ‖q‖) →
      DifferentiableOn ℂ (F R q) (Metric.ball 0 ρ))
    (hFbd : ∀ (R : ℝ) (q ζ : ℂ), 1 ≤ R → Qs q → ‖q‖ < 2 * R → ‖ζ‖ < 2 * r →
      ‖ζ‖ ^ d * R < 128 * ‖q‖ → ‖F R q ζ‖ ≤ G)
    (hQ2 : ∀ q, Qs q → 2 ≤ ‖q‖) (hf : ∀ k, DifferentiableOn ℂ (f k) (Metric.ball 0 ρ0))
    (p decay constant : ℝ) (hdec : 0 < decay) (hconst : 0 ≤ constant)
    (hFrem : ∀ (R : ℝ) (q ζ : ℂ), Qs q → 1 ≤ R → ‖q‖ < 2 * R → ‖ζ‖ < 2 * r →
      ‖ζ‖ ^ d * R < 128 * ‖q‖ → ∀ J : ℕ, p * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ p * ‖q‖ →
        ‖F R q ζ - ∑ k ∈ Finset.range J, f k ζ * q⁻¹ ^ k‖ ≤ constant * Real.exp (-(decay * ‖q‖)))
    (KJ : ℝ) (hKJ0 : 0 ≤ KJ) (α : ℕ)
    (hKJ : ∀ q : ℂ, Qs q → ∀ m : ℕ, ‖q‖ < 2 * 2 ^ m →
      ‖infJet F q α - infTc F ((2 : ℝ) ^ m) q α‖ ≤ KJ * Real.exp (-(c / 2) * 2 ^ m)) :
    ∀ q : ℂ, Qs q → ∀ J : ℕ, p * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ p * ‖q‖ →
      ‖infJet F q α - ∑ k ∈ Finset.range J, (iteratedDeriv α (fun ζ => f k ζ) 0 / (α.factorial : ℂ)) * q⁻¹ ^ k‖ ≤
        (KJ + constant * (2 / r + 2) ^ α) * Real.exp (-(min decay (c / 4) * ‖q‖)) := by
  intro q hq J hJ1 hJ2
  have hq2 := hQ2 q hq
  have hqpos : (0 : ℝ) < ‖q‖ := by linarith
  obtain ⟨k0, hk0, hk0'⟩ := inf_dyadic_floor (R := ‖q‖) (by linarith)
  have hB0 : (0 : ℝ) < 2 ^ k0 := by positivity
  have hσ := infS_pos (d := d) hr hqpos hB0
  have hσ2 : 2 * infS d r ‖q‖ ((2 : ℝ) ^ k0) ≤ r := by
    have := (infS_le (d := d) hr hqpos hB0).1
    linarith
  have hsubρ : Metric.ball (0 : ℂ) (2 * infS d r ‖q‖ ((2 : ℝ) ^ k0)) ⊆ Metric.ball 0 ρ0 :=
    Metric.ball_subset_ball (by linarith)
  have hBdiff := (inf_base_on hd hr hFan hFbd hq hqpos (R := (2 : ℝ) ^ k0)
    (one_le_pow₀ (by norm_num)) hk0').1
  have hEdiff : DifferentiableOn ℂ (fun ζ => F ((2 : ℝ) ^ k0) q ζ - ∑ k ∈ Finset.range J, f k ζ * q⁻¹ ^ k)
      (Metric.ball 0 (2 * infS d r ‖q‖ ((2 : ℝ) ^ k0))) := by
    exact hBdiff.sub (DifferentiableOn.fun_sum fun k _ => ((hf k).mono hsubρ).mul_const _)
  have hEsph : ∀ ζ ∈ Metric.sphere (0 : ℂ) (infS d r ‖q‖ ((2 : ℝ) ^ k0)),
      ‖(fun ζ => F ((2 : ℝ) ^ k0) q ζ - ∑ k ∈ Finset.range J, f k ζ * q⁻¹ ^ k) ζ‖ ≤
        constant * Real.exp (-(decay * ‖q‖)) := by
    intro ζ hζ
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    have hlt : ‖ζ‖ < 2 * infS d r ‖q‖ ((2 : ℝ) ^ k0) := by
      have := infS_pos (d := d) hr hqpos hB0
      linarith
    obtain ⟨hz1, hz2⟩ := inf_disc_cap hd hr hqpos hB0 hlt
    exact hFrem ((2 : ℝ) ^ k0) q ζ hq (one_le_pow₀ (by norm_num)) hk0' hz1 hz2 J hJ1 hJ2
  have hcauchy := inf_cauchy (g := fun ζ => F ((2 : ℝ) ^ k0) q ζ - ∑ k ∈ Finset.range J, f k ζ * q⁻¹ ^ k)
    α hσ hEdiff hEsph
  -- the coefficient of the formal error is the difference of the Taylor coefficients
  have hBa : AnalyticAt ℂ (F ((2 : ℝ) ^ k0) q) 0 :=
    hBdiff.analyticAt (Metric.ball_mem_nhds 0 (by have := hσ; linarith))
  have hFc : ContDiffAt ℂ α (F ((2 : ℝ) ^ k0) q) 0 := hBa.contDiffAt
  have hfa : ∀ k, AnalyticAt ℂ (f k) 0 := fun k => (hf k).analyticAt (Metric.ball_mem_nhds 0 (by
    have : (0 : ℝ) < r := hr
    linarith))
  have hTerm : ∀ k ∈ Finset.range J, ContDiffAt ℂ α (fun ζ => f k ζ * q⁻¹ ^ k) 0 :=
    fun k _ => ((hfa k).contDiffAt).mul contDiffAt_const
  have hSc : ContDiffAt ℂ α (fun ζ => ∑ k ∈ Finset.range J, f k ζ * q⁻¹ ^ k) 0 := ContDiffAt.sum hTerm
  have hlin : iteratedDeriv α (fun ζ => F ((2 : ℝ) ^ k0) q ζ - ∑ k ∈ Finset.range J, f k ζ * q⁻¹ ^ k) 0 =
      iteratedDeriv α (F ((2 : ℝ) ^ k0) q) 0 -
        ∑ k ∈ Finset.range J, iteratedDeriv α (fun ζ => f k ζ) 0 * q⁻¹ ^ k := by
    rw [iteratedDeriv_fun_sub hFc hSc, iteratedDeriv_fun_sum hTerm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    exact iteratedDeriv_mul_const_field _ _
  have hfac : (0 : ℝ) < (α.factorial : ℝ) := by positivity
  have hcoef : infTc F ((2 : ℝ) ^ k0) q α - ∑ k ∈ Finset.range J,
      (iteratedDeriv α (fun ζ => f k ζ) 0 / (α.factorial : ℂ)) * q⁻¹ ^ k =
      iteratedDeriv α (fun ζ => F ((2 : ℝ) ^ k0) q ζ - ∑ k ∈ Finset.range J, f k ζ * q⁻¹ ^ k) 0 /
        (α.factorial : ℂ) := by
    rw [hlin]
    unfold infTc
    rw [sub_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hcoefnorm : ‖infTc F ((2 : ℝ) ^ k0) q α - ∑ k ∈ Finset.range J,
      (iteratedDeriv α (fun ζ => f k ζ) 0 / (α.factorial : ℂ)) * q⁻¹ ^ k‖ ≤
      constant * Real.exp (-(decay * ‖q‖)) * (2 / r + 2) ^ α := by
    rw [hcoef, norm_div, Complex.norm_natCast, div_le_iff₀ hfac]
    have hsig : 1 / infS d r ‖q‖ ((2 : ℝ) ^ k0) ≤ 2 / r + 2 := inf_sigma_inv_base hd hr hqpos hB0 hk0
    have hpow : (1 / infS d r ‖q‖ ((2 : ℝ) ^ k0)) ^ α ≤ (2 / r + 2) ^ α :=
      pow_le_pow_left₀ (one_div_nonneg.2 hσ.le) hsig α
    have hM : ‖iteratedDeriv α (fun ζ => F ((2 : ℝ) ^ k0) q ζ - ∑ k ∈ Finset.range J, f k ζ * q⁻¹ ^ k) 0‖ ≤
        (α.factorial : ℝ) * (constant * Real.exp (-(decay * ‖q‖))) / infS d r ‖q‖ ((2 : ℝ) ^ k0) ^ α :=
      hcauchy
    calc ‖iteratedDeriv α (fun ζ => F ((2 : ℝ) ^ k0) q ζ - ∑ k ∈ Finset.range J, f k ζ * q⁻¹ ^ k) 0‖
        ≤ (α.factorial : ℝ) * (constant * Real.exp (-(decay * ‖q‖))) / infS d r ‖q‖ ((2 : ℝ) ^ k0) ^ α := hM
      _ = (α.factorial : ℝ) * (constant * Real.exp (-(decay * ‖q‖)) * (1 / infS d r ‖q‖ ((2 : ℝ) ^ k0)) ^ α) := by
          rw [one_div_pow]
          ring
      _ ≤ (α.factorial : ℝ) * (constant * Real.exp (-(decay * ‖q‖)) * (2 / r + 2) ^ α) := by
          apply mul_le_mul_of_nonneg_left _ hfac.le
          apply mul_le_mul_of_nonneg_left hpow
          exact mul_nonneg hconst (Real.exp_pos _).le
      _ = constant * Real.exp (-(decay * ‖q‖)) * (2 / r + 2) ^ α * (α.factorial : ℝ) := by ring
  -- the infinite-anchor coefficient against the base anchor
  have hjet := hKJ q hq k0 hk0'
  have hexp : Real.exp (-(c / 2) * 2 ^ k0) ≤ Real.exp (-(min decay (c / 4) * ‖q‖)) := by
    apply Real.exp_le_exp.2
    have h1 : min decay (c / 4) * ‖q‖ ≤ c / 4 * ‖q‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) hqpos.le
    have h2 : c / 4 * ‖q‖ ≤ (c / 2) * 2 ^ k0 := by nlinarith
    linarith
  have hexp2 : Real.exp (-(decay * ‖q‖)) ≤ Real.exp (-(min decay (c / 4) * ‖q‖)) := by
    apply Real.exp_le_exp.2
    have : min decay (c / 4) * ‖q‖ ≤ decay * ‖q‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) hqpos.le
    linarith
  have hfinal : ‖infJet F q α - ∑ k ∈ Finset.range J,
      (iteratedDeriv α (fun ζ => f k ζ) 0 / (α.factorial : ℂ)) * q⁻¹ ^ k‖ ≤
      KJ * Real.exp (-(min decay (c / 4) * ‖q‖)) + constant * (2 / r + 2) ^ α * Real.exp (-(min decay (c / 4) * ‖q‖)) := by
    have htri := norm_add_le (infJet F q α - infTc F ((2 : ℝ) ^ k0) q α)
      (infTc F ((2 : ℝ) ^ k0) q α - ∑ k ∈ Finset.range J, (iteratedDeriv α (fun ζ => f k ζ) 0 / (α.factorial : ℂ)) * q⁻¹ ^ k)
    have e : infJet F q α - ∑ k ∈ Finset.range J, (iteratedDeriv α (fun ζ => f k ζ) 0 / (α.factorial : ℂ)) * q⁻¹ ^ k =
        (infJet F q α - infTc F ((2 : ℝ) ^ k0) q α) +
          (infTc F ((2 : ℝ) ^ k0) q α - ∑ k ∈ Finset.range J, (iteratedDeriv α (fun ζ => f k ζ) 0 / (α.factorial : ℂ)) * q⁻¹ ^ k) := by
      ring
    rw [e]
    have hj' : ‖infJet F q α - infTc F ((2 : ℝ) ^ k0) q α‖ ≤ KJ * Real.exp (-(min decay (c / 4) * ‖q‖)) :=
      hjet.trans (mul_le_mul_of_nonneg_left hexp hKJ0)
    have hc' : ‖infTc F ((2 : ℝ) ^ k0) q α - ∑ k ∈ Finset.range J,
        (iteratedDeriv α (fun ζ => f k ζ) 0 / (α.factorial : ℂ)) * q⁻¹ ^ k‖ ≤
        constant * (2 / r + 2) ^ α * Real.exp (-(min decay (c / 4) * ‖q‖)) := by
      refine hcoefnorm.trans ?_
      have h3 : constant * Real.exp (-(decay * ‖q‖)) * (2 / r + 2) ^ α ≤
          constant * Real.exp (-(min decay (c / 4) * ‖q‖)) * (2 / r + 2) ^ α := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hexp2 hconst
      linarith [h3]
    linarith [htri, hj', hc']
  have hfinal2 : KJ * Real.exp (-(min decay (c / 4) * ‖q‖)) + constant * (2 / r + 2) ^ α *
      Real.exp (-(min decay (c / 4) * ‖q‖)) = (KJ + constant * (2 / r + 2) ^ α) *
      Real.exp (-(min decay (c / 4) * ‖q‖)) := by ring
  linarith [hfinal, hfinal2]

/-- The open inner room. -/
private lemma inf_an_isOpen_inner (threshold angle : ℝ) (upper : Bool) :
    IsOpen (additiveInnerRoom threshold angle upper) := by
  have h1 : IsOpen {q : ℂ | threshold < q.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {q : ℂ | -(angle * q.re) < (if upper then q.im else -q.im)} := by
    cases upper
    · exact isOpen_lt (continuous_const.mul Complex.continuous_re).neg Complex.continuous_im.neg
    · exact isOpen_lt (continuous_const.mul Complex.continuous_re).neg Complex.continuous_im
  exact h1.inter h2

/-- The inner entry is a jointly analytic function of `(q, z, w)` on an open set `O`. The
`z`-Taylor coefficient at `0` of the entry at `(q, w)` is the derivative of the entry in the
direction `(0, 1, 0)`. -/
private lemma inf_an_iteratedDeriv_eq_fderiv {a : ℕ} (G : ℂ × ℂ × ComplexSpace a → ℂ)
    {O : Set (ℂ × ℂ × ComplexSpace a)} (hO : IsOpen O) (hG : AnalyticOnNhd ℂ G O)
    (q : ℂ) (w : ComplexSpace a) (hx : ((q, 0, w) : ℂ × ℂ × ComplexSpace a) ∈ O) (α : ℕ) :
    iteratedDeriv α (fun z => G (q, z, w)) 0 =
      iteratedFDeriv ℂ α G (q, 0, w) (fun _ => ((0 : ℂ), (1 : ℂ), (0 : ComplexSpace a))) := by
  let x₀ : ℂ × ℂ × ComplexSpace a := (q, 0, w)
  let v : ℂ × ℂ × ComplexSpace a := ((0 : ℂ), (1 : ℂ), (0 : ComplexSpace a))
  let g : ℂ →L[ℂ] (ℂ × ℂ × ComplexSpace a) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
  let s : Set (ℂ × ℂ × ComplexSpace a) := (fun y => x₀ + y) ⁻¹' O
  have hs : IsOpen s := hO.preimage (continuous_const.add continuous_id)
  have hgs : IsOpen (g ⁻¹' s) := hs.preimage g.continuous
  have hx0 : (0 : ℂ × ℂ × ComplexSpace a) ∈ s := by
    show x₀ + 0 ∈ O
    rw [add_zero]
    exact hx
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = v := by simp [g]
  have hgmem0 : (0 : ℂ) ∈ g ⁻¹' s := by
    show g 0 ∈ s
    rw [hg0]
    exact hx0
  have hGc : ContDiffOn ℂ ⊤ G O := hG.contDiffOn_of_completeSpace
  have hfs : ContDiffOn ℂ ⊤ (fun y => G (x₀ + y)) s :=
    hGc.comp ((contDiff_const.add contDiff_id).contDiffOn) (fun y hy => hy)
  have hfun : (fun z => G (q, z, w)) = (fun y => G (x₀ + y)) ∘ g := by
    funext z
    simp [g, x₀, v]
  have hcomp1 : iteratedFDerivWithin ℂ α ((fun y => G (x₀ + y)) ∘ g) (g ⁻¹' s) 0 =
      (iteratedFDerivWithin ℂ α (fun y => G (x₀ + y)) s (g 0)).compContinuousLinearMap
        (fun _ => g) :=
    ContinuousLinearMap.iteratedFDerivWithin_comp_right g hfs hs.uniqueDiffOn
      hgs.uniqueDiffOn (x := 0) (by rw [hg0]; exact hx0) le_top
  have hval1 : iteratedFDerivWithin ℂ α ((fun y => G (x₀ + y)) ∘ g) (g ⁻¹' s) 0 =
      iteratedFDeriv ℂ α ((fun y => G (x₀ + y)) ∘ g) 0 :=
    iteratedFDerivWithin_of_isOpen α hgs hgmem0
  have hval2 : iteratedFDerivWithin ℂ α (fun y => G (x₀ + y)) s (g 0) =
      iteratedFDeriv ℂ α (fun y => G (x₀ + y)) (g 0) :=
    iteratedFDerivWithin_of_isOpen α hs (by rw [hg0]; exact hx0)
  have hval3 : iteratedFDeriv ℂ α (fun y => G (x₀ + y)) 0 = iteratedFDeriv ℂ α G x₀ := by
    have h := iteratedFDeriv_comp_add_left (𝕜 := ℂ) (f := G) α x₀ (0 : ℂ × ℂ × ComplexSpace a)
    rw [add_zero] at h
    exact h
  calc iteratedDeriv α (fun z => G (q, z, w)) 0
      = iteratedFDeriv ℂ α ((fun y => G (x₀ + y)) ∘ g) 0 (fun _ => 1) := by
        rw [iteratedDeriv_eq_iteratedFDeriv, hfun]
    _ = iteratedFDerivWithin ℂ α ((fun y => G (x₀ + y)) ∘ g) (g ⁻¹' s) 0 (fun _ => 1) := by
        rw [hval1]
    _ = (iteratedFDerivWithin ℂ α (fun y => G (x₀ + y)) s (g 0)).compContinuousLinearMap
        (fun _ => g) (fun _ => 1) := by
        rw [hcomp1]
    _ = iteratedFDeriv ℂ α (fun y => G (x₀ + y)) 0 (fun _ => g 1) := by
        rw [hval2, hg0]
        rfl
    _ = iteratedFDeriv ℂ α G x₀ (fun _ => v) := by
        rw [hg1, hval3]

/-- The `z`-Taylor coefficient at `0` of a jointly analytic function is analytic in `(q, w)`. -/
private lemma inf_an_taylor_analyticAt {a : ℕ} (G : ℂ × ℂ × ComplexSpace a → ℂ)
    {O : Set (ℂ × ℂ × ComplexSpace a)} (hO : IsOpen O) (hG : AnalyticOnNhd ℂ G O) (α : ℕ)
    {q : ℂ} {w : ComplexSpace a} (hx : ((q, 0, w) : ℂ × ℂ × ComplexSpace a) ∈ O) :
    AnalyticAt ℂ (fun p : ℂ × ComplexSpace a => iteratedDeriv α (fun z => G (p.1, z, p.2)) 0)
      (q, w) := by
  let Ψ : ℂ × ComplexSpace a → ℂ × ℂ × ComplexSpace a := fun p => (p.1, 0, p.2)
  have hΨa : ∀ p : ℂ × ComplexSpace a, AnalyticAt ℂ Ψ p := fun p =>
    analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
  have hΨc : Continuous Ψ := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have hΦ : AnalyticAt ℂ (iteratedFDeriv ℂ α G) ((q, 0, w) : ℂ × ℂ × ComplexSpace a) :=
    hG.iteratedFDeriv α _ hx
  have hΦΨ : AnalyticAt ℂ (fun p : ℂ × ComplexSpace a => iteratedFDeriv ℂ α G (Ψ p)) (q, w) :=
    hΦ.comp (f := Ψ) (x := (q, w)) (hΨa (q, w))
  have hA : AnalyticAt ℂ (fun p : ℂ × ComplexSpace a =>
      iteratedFDeriv ℂ α G (Ψ p) (fun _ => ((0 : ℂ), (1 : ℂ), (0 : ComplexSpace a)))) (q, w) :=
    ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin α => ℂ × ℂ × ComplexSpace a) ℂ
      (fun _ => ((0 : ℂ), (1 : ℂ), (0 : ComplexSpace a)))).analyticAt _).comp hΦΨ
  have hmem : Ψ ⁻¹' O ∈ nhds (q, w) := (hO.preimage hΨc).mem_nhds hx
  refine hA.congr ?_
  filter_upwards [hmem] with p hp
  exact (inf_an_iteratedDeriv_eq_fderiv G hO hG p.1 p.2 hp α).symm

/-- Locally uniform limits of functions analytic on an open subset of `ℂ × ℂⁿ` are analytic,
by transport to `ℂⁿ⁺¹` through `Fin.cons`. -/
private lemma inf_an_analyticOnNhd_of_tendsto {a : ℕ} {U : Set (ℂ × ComplexSpace a)}
    (hU : IsOpen U) {f : ℕ → ℂ × ComplexSpace a → ℂ} {g : ℂ × ComplexSpace a → ℂ}
    (hf : ∀ k, AnalyticOnNhd ℂ (f k) U) (hfg : TendstoUniformlyOn f g atTop U) :
    AnalyticOnNhd ℂ g U := by
  let φL : (Fin (a + 1) → ℂ) →L[ℂ] (ℂ × ComplexSpace a) :=
    (ContinuousLinearMap.proj (R := ℂ) (0 : Fin (a + 1))).prod
      (ContinuousLinearMap.pi fun j : Fin a => ContinuousLinearMap.proj (R := ℂ) j.succ)
  let φ : (Fin (a + 1) → ℂ) → ℂ × ComplexSpace a := fun x => (x 0, Fin.tail x)
  let χ : ℂ × ComplexSpace a → (Fin (a + 1) → ℂ) :=
    fun p => Fin.cons (α := fun _ : Fin (a + 1) => ℂ) p.1 p.2
  have hφa : ∀ x : Fin (a + 1) → ℂ, AnalyticAt ℂ φ x := fun x => φL.analyticAt x
  have hφc : Continuous φ := φL.continuous
  have hχa : ∀ p : ℂ × ComplexSpace a, AnalyticAt ℂ χ p := by
    intro p
    apply analyticAt_pi_iff.mpr
    intro i
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact analyticAt_fst
    | succ j =>
      simp only [Fin.cons_succ]
      exact ((ContinuousLinearMap.proj (R := ℂ) j : ComplexSpace a →L[ℂ] ℂ).analyticAt p.2).comp
        analyticAt_snd
  have hφχ : ∀ p : ℂ × ComplexSpace a, φ (χ p) = p := fun p => by
    simp [φ, χ]
  have hU' : IsOpen (φ ⁻¹' U) := hU.preimage hφc
  have hF : ∀ k, AnalyticOnNhd ℂ (f k ∘ φ) (φ ⁻¹' U) :=
    fun k x hx => (hf k (φ x) hx).comp (hφa x)
  have hfg' : TendstoUniformlyOn (fun k => f k ∘ φ) (g ∘ φ) atTop (φ ⁻¹' U) :=
    hfg.comp φ
  have hgφ : AnalyticOnNhd ℂ (g ∘ φ) (φ ⁻¹' U) :=
    Hilbert16.OneRateLayers.analyticOnNhd_of_tendstoUniformlyOn hU' hF hfg'
  intro p hp
  have key : AnalyticAt ℂ ((g ∘ φ) ∘ χ) p :=
    (hgφ (χ p) (by show φ (χ p) ∈ U; rw [hφχ]; exact hp)).comp (hχa p)
  have heq : (g ∘ φ) ∘ χ = g := funext fun p => by simp [hφχ]
  rw [heq] at key
  exact key


/-- The infinite-anchor coefficients are analytic jointly in the clock and the ordinary variable, on the inner room
times the bounded room, as locally uniform limits of analytic dyadic coefficients. -/
private lemma inf_jet_analytic {a d : ℕ} (hd : 0 < d) {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    {I : Set ℂ} (hI : IsOpen I) (hI0 : ∀ q ∈ I, 0 < ‖q‖)
    {room : Set (ComplexSpace a)} (hroom : IsOpen room)
    {F : ℝ → ℂ → ℂ → ComplexSpace a → ℂ}
    (han : ∀ R : ℝ, AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ComplexSpace a => F R p.1 p.2.1 p.2.2)
      {p | p.1 ∈ I ∧ ‖p.1‖ < 2 * R ∧ ‖p.2.1‖ < 2 * r ∧ p.2.2 ∈ room ∧ ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖})
    (α : ℕ) (K : ℝ)
    (hK : ∀ q ∈ I, ∀ w ∈ room, ∀ m : ℕ, ‖q‖ < 2 * 2 ^ m →
      ‖infJet (fun R q' z => F R q' z w) q α - infTc (fun R q' z => F R q' z w) ((2 : ℝ) ^ m) q α‖ ≤
        K * Real.exp (-(c / 2) * 2 ^ m)) :
    AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => infJet (fun R q z => F R q z p.2) p.1 α) (I ×ˢ room) := by
  -- the open pieces `U m` of the domain
  set U : ℕ → Set (ℂ × ComplexSpace a) := fun m =>
    {p | p.1 ∈ I ∧ ‖p.1‖ < 2 * 2 ^ m ∧ p.2 ∈ room} with hUdef
  have hUopen : ∀ m, IsOpen (U m) := by
    intro m
    have h1 : IsOpen {p : ℂ × ComplexSpace a | p.1 ∈ I} := hI.preimage continuous_fst
    have h2 : IsOpen {p : ℂ × ComplexSpace a | ‖p.1‖ < 2 * 2 ^ m} :=
      isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
    have h3 : IsOpen {p : ℂ × ComplexSpace a | p.2 ∈ room} := hroom.preimage continuous_snd
    exact h1.inter (h2.inter h3)
  have hmem : ∀ p : ℂ × ComplexSpace a, p ∈ I ×ˢ room → ∃ m : ℕ, p ∈ U m := by
    intro p hp
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖p.1‖ (one_lt_two : (1 : ℝ) < 2)
    refine ⟨m, hp.1, ?_, hp.2⟩
    have : (2 : ℝ) ^ m ≤ 2 * 2 ^ m := by linarith [pow_pos (two_pos : (0 : ℝ) < 2) m]
    linarith
  -- analyticity of each dyadic coefficient on `U m`
  have hanalytic : ∀ m k : ℕ, AnalyticOnNhd ℂ
      (fun p : ℂ × ComplexSpace a => infTc (fun R q z => F R q z p.2) ((2 : ℝ) ^ (k + m)) p.1 α) (U m) := by
    intro m k p hp
    obtain ⟨hp1, hp2, hp3⟩ := hp
    set R : ℝ := (2 : ℝ) ^ (k + m) with hRdef
    have hR : (2 : ℝ) ^ m ≤ R := pow_le_pow_right₀ (by norm_num) (by omega)
    set O : Set (ℂ × ℂ × ComplexSpace a) := {p | p.1 ∈ I ∧ ‖p.1‖ < 2 * R ∧ ‖p.2.1‖ < 2 * r ∧
      p.2.2 ∈ room ∧ ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖} with hOdef
    have hOopen : IsOpen O := by
      have h1 : IsOpen {x : ℂ × ℂ × ComplexSpace a | x.1 ∈ I} := hI.preimage continuous_fst
      have h2 : IsOpen {x : ℂ × ℂ × ComplexSpace a | ‖x.1‖ < 2 * R} :=
        isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
      have h3 : IsOpen {x : ℂ × ℂ × ComplexSpace a | ‖x.2.1‖ < 2 * r} :=
        isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const
      have h4 : IsOpen {x : ℂ × ℂ × ComplexSpace a | x.2.2 ∈ room} :=
        hroom.preimage (continuous_snd.comp continuous_snd)
      have h5 : IsOpen {x : ℂ × ℂ × ComplexSpace a | ‖x.2.1‖ ^ d * R < 128 * ‖x.1‖} :=
        isOpen_lt (by fun_prop) (by fun_prop)
      exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
    have hG : AnalyticOnNhd ℂ (fun x : ℂ × ℂ × ComplexSpace a => F R x.1 x.2.1 x.2.2) O := han R
    have hx : ((p.1, 0, p.2) : ℂ × ℂ × ComplexSpace a) ∈ O := by
      refine ⟨hp1, by linarith, ?_, hp3, ?_⟩
      · simp only [norm_zero]
        linarith
      · have hpos : 0 < ‖p.1‖ := hI0 p.1 hp1
        simp only [norm_zero]
        rw [zero_pow hd.ne']
        have : 0 < 128 * ‖p.1‖ := by linarith
        simpa using this
    have hT := inf_an_taylor_analyticAt (a := a) (fun x : ℂ × ℂ × ComplexSpace a => F R x.1 x.2.1 x.2.2) hOopen hG α hx
    have hfac : (α.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero α)
    exact hT.div analyticAt_const hfac
  -- the dyadic coefficients converge uniformly on `U m`
  have hunif : ∀ m : ℕ, TendstoUniformlyOn
      (fun k : ℕ => fun p : ℂ × ComplexSpace a =>
        infTc (fun R q z => F R q z p.2) ((2 : ℝ) ^ (k + m)) p.1 α)
      (fun p : ℂ × ComplexSpace a => infJet (fun R q z => F R q z p.2) p.1 α) Filter.atTop (U m) := by
    intro m
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Filter.Tendsto (fun k : ℕ => K * Real.exp (-(c / 2) * 2 ^ (k + m))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k : ℕ => (c / 2) * (2 : ℝ) ^ (k + m)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by positivity)
          ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp (Filter.tendsto_add_atTop_nat m))
      have h2 : Filter.Tendsto (fun k : ℕ => Real.exp (-(c / 2) * 2 ^ (k + m))) Filter.atTop (nhds 0) := by
        have := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
        simpa [neg_mul, Function.comp_def] using this
      simpa using h2.const_mul K
    have hev := (tendsto_order.1 hlim).2 ε hε
    refine hev.mono fun k hk p hp => ?_
    rw [dist_eq_norm]
    have hpow : (2 : ℝ) ^ m ≤ 2 ^ (k + m) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hb := hK p.1 hp.1 p.2 hp.2.2 (k + m) (by linarith [hp.2.1])
    linarith
  have hJana : ∀ m : ℕ, AnalyticOnNhd ℂ
      (fun p : ℂ × ComplexSpace a => infJet (fun R q z => F R q z p.2) p.1 α) (U m) :=
    fun m => inf_an_analyticOnNhd_of_tendsto (hUopen m) (fun k => hanalytic m k) (hunif m)
  intro p hp
  obtain ⟨m, hm⟩ := hmem p hp
  exact hJana m p hm


/-- A family `F R q z w` analytic on the capped domains, uniformly bounded, stable under neighbouring anchors and with an optimal inner
expansion is the inner function of an inner factor.
Proof sketch: as in model (A), replacing `innerEntry L inv m upper R q z (CLM w)` by `F R q z w`:
`innerTaylor_tendsto` (InnerJetConv.lean) gives the dyadic limits `innerJet` of the profile Taylor coefficients with exponential speed;
`innerJet_analytic_bound` (InnerJetAnalytic.lean) their analyticity (locally uniform limits on the open set `inner ×ˢ room`, `hroom`) and
bounds; `innerEntry_weightedTaylor` (InnerWeightedTaylor.lean, via `AdditiveA.taylor_remainder_of_anchor_family`) the profile Taylor
remainder uniformly in the anchor; `innerEntry_infinite` (InnerEntryInfinite.lean) the fields `inner_infinite` and `infinite_formal`; the
record as in `exists_lateralInner` (InnerLateral.lean). `2 ≤ θ₀` gives `‖q‖ ≥ 2` on the inner room. Source: `06-additive.tex:978–1020`. -/
theorem exists_slowChargeInner_of_family {a : ℕ} {d : ℕ} (hd : 0 < d) {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} (hr : 0 < r) (hθ₀ : 2 ≤ θ₀) (hroom : IsOpen room)
    (F : ℝ → ℂ → ℂ → ComplexSpace a → ℂ)
    (han : ∀ R : ℝ, AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ComplexSpace a => F R p.1 p.2.1 p.2.2)
      {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖p.1‖ < 2 * R ∧ ‖p.2.1‖ < 2 * r ∧
        p.2.2 ∈ room ∧ ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖})
    (hbd : ∃ G : ℝ, 1 ≤ G ∧ ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a), InnerValid θ₀ α₀ upper d r R q z →
      w ∈ room → ‖F R q z w‖ ≤ G)
    (hanc : ∃ c A P' : ℝ, 0 < c ∧ 0 < A ∧ 0 < P' ∧
      ∀ (R R' : ℝ) (q z : ℂ) (w : ComplexSpace a), 1 ≤ R → R ≤ R' → R' ≤ 2 * R →
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r → w ∈ room →
        ‖z‖ ^ d * R' < 128 * ‖q‖ → ‖F R q z w - F R' q z w‖ ≤ A * (1 + R) ^ P' * Real.exp (-c * R))
    (hformal : ∃ (innerFormal : ℕ → ℂ → ComplexSpace a → ℂ) (formalRadius g : ℝ), 4 * r < formalRadius ∧ 1 ≤ g ∧
      (∀ k, AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => innerFormal k p.1 p.2)
        (Metric.ball 0 formalRadius ×ˢ room)) ∧
      (∀ (k : ℕ) (z : ℂ) (w : ComplexSpace a), ‖z‖ < formalRadius → w ∈ room →
        ‖innerFormal k z w‖ ≤ g ^ (k + 1) * (k.factorial : ℝ)) ∧
      ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
        ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
        ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
        ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a), InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
        ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖F R q z w - ∑ k ∈ Finset.range J, innerFormal k z w * q⁻¹ ^ k‖ ≤ constant * Real.exp (-(decay * ‖q‖))) :
    ∃ I : SlowChargeInner d r θ₀ α₀ room upper, ∀ R q z w, I.inner R q z w = F R q z w := by
  -- unpack the hypotheses
  obtain ⟨G, hG1, hbd⟩ := hbd
  obtain ⟨c, A, P, hc, hA, hP, hanc⟩ := hanc
  obtain ⟨innerFormal, formalRadius, g, hρ, hg, hIan, hIbd, p₀, hp₀, hIrem⟩ := hformal
  have hG0 : (0 : ℝ) ≤ G := by linarith
  have hg0 : (0 : ℝ) ≤ g := by linarith
  have hr_le : r ≤ formalRadius := by linarith
  -- the clock domain
  have hQ2 : ∀ q ∈ additiveInnerRoom θ₀ α₀ upper, 2 ≤ ‖q‖ := by
    intro q hq
    have h1 : θ₀ < q.re := by
      unfold additiveInnerRoom at hq
      exact hq.1
    linarith [Complex.re_le_norm q]
  have hI0 : ∀ q ∈ additiveInnerRoom θ₀ α₀ upper, 0 < ‖q‖ := fun q hq => by linarith [hQ2 q hq]
  have hIopen : IsOpen (additiveInnerRoom θ₀ α₀ upper) := inf_an_isOpen_inner θ₀ α₀ upper
  -- the family for each ordinary variable
  have hFan : ∀ w ∈ room, ∀ (R : ℝ) (q : ℂ), 1 ≤ R → q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R →
      ∀ ρ : ℝ, (∀ ζ : ℂ, ‖ζ‖ < ρ → ‖ζ‖ < 2 * r ∧ ‖ζ‖ ^ d * R < 128 * ‖q‖) →
      DifferentiableOn ℂ (fun ζ => F R q ζ w) (Metric.ball 0 ρ) := by
    intro w hw R q _ hq hqR ρ hρ' ζ hζ
    rw [Metric.mem_ball, dist_zero_right] at hζ
    obtain ⟨h1, h2⟩ := hρ' ζ hζ
    have hmem : (q, ζ, w) ∈ {p : ℂ × ℂ × ComplexSpace a | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧
        ‖p.1‖ < 2 * R ∧ ‖p.2.1‖ < 2 * r ∧ p.2.2 ∈ room ∧ ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖} :=
      ⟨hq, hqR, h1, hw, h2⟩
    have hf : AnalyticAt ℂ (fun x : ℂ => ((q, x, w) : ℂ × ℂ × ComplexSpace a)) ζ :=
      analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
    exact (AnalyticAt.comp (f := fun x : ℂ => ((q, x, w) : ℂ × ℂ × ComplexSpace a)) (x := ζ)
      (han R (q, ζ, w) hmem) hf).differentiableAt.differentiableWithinAt
  have hFbd : ∀ w ∈ room, ∀ (R : ℝ) (q ζ : ℂ), 1 ≤ R → q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R →
      ‖ζ‖ < 2 * r → ‖ζ‖ ^ d * R < 128 * ‖q‖ → ‖F R q ζ w‖ ≤ G := by
    intro w hw R q ζ _ hq hqR hζ hcap
    exact hbd R q ζ w ⟨hq, hqR, hζ, hcap⟩ hw
  have hFst : ∀ w ∈ room, ∀ (R R' : ℝ) (q ζ : ℂ), 1 ≤ R → R ≤ R' → R' ≤ 2 * R →
      q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖ζ‖ < 2 * r → ‖ζ‖ ^ d * R' < 128 * ‖q‖ →
      ‖F R q ζ w - F R' q ζ w‖ ≤ A * (1 + R) ^ P * Real.exp (-c * R) := by
    intro w hw R R' q ζ h1 h2 h3 hq hqR hζ hcap
    exact hanc R R' q ζ w h1 h2 h3 hq hqR hζ hw hcap
  -- the coefficient constants of the exponential weights
  have hJK : ∀ α : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x → ∀ j : ℕ,
      A * (1 + (2 : ℝ) ^ j) ^ P * Real.exp (-c * 2 ^ j) / infS d r x (2 ^ (j + 1)) ^ α ≤
        K * Real.exp (-(c / 2) * 2 ^ j) := fun α => inf_increment_le (d := d) hd hr hc hA.le hP α
  choose KA hKA0 hKA using hJK
  have hD0 : (0 : ℝ) ≤ (1 - Real.exp (-(c / 2)))⁻¹ := by
    apply inv_nonneg.2
    have : Real.exp (-(c / 2)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  obtain ⟨KJ, hKJdef⟩ : ∃ KJ : ℕ → ℝ, ∀ α, KJ α = KA α * (1 - Real.exp (-(c / 2)))⁻¹ :=
    ⟨fun α => KA α * (1 - Real.exp (-(c / 2)))⁻¹, fun α => rfl⟩
  have hKJ0 : ∀ α, 0 ≤ KJ α := fun α => by rw [hKJdef]; exact mul_nonneg (hKA0 α) hD0
  have hKJw : ∀ w ∈ room, ∀ α : ℕ, ∀ q ∈ additiveInnerRoom θ₀ α₀ upper, ∀ m : ℕ, ‖q‖ < 2 * 2 ^ m →
      ‖infJet (fun R q' z => F R q' z w) q α - infTc (fun R q' z => F R q' z w) ((2 : ℝ) ^ m) q α‖ ≤
        KJ α * Real.exp (-(c / 2) * 2 ^ m) := by
    intro w hw α q hq m hm
    have h := (inf_jet_bound (d := d) hd hr hc hA.le hP (Qs := fun q => q ∈ additiveInnerRoom θ₀ α₀ upper)
      (hFan w hw) (hFst w hw) hq (hQ2 q hq) α (KA α) (hKA0 α) (hKA α) m hm).2
    rw [hKJdef]
    calc _ ≤ _ := h
      _ = _ := by ring
  -- analyticity and bounds of the infinite-anchor coefficients
  have hanalytic : ∀ α : ℕ, AnalyticOnNhd ℂ
      (fun p : ℂ × ComplexSpace a => infJet (fun R q z => F R q z p.2) p.1 α)
      (additiveInnerRoom θ₀ α₀ upper ×ˢ room) := fun α =>
    inf_jet_analytic (a := a) hd hr hc hIopen hI0 hroom han α (KJ α)
      (fun q hq w hw m hm => hKJw w hw α q hq m hm)
  have hjetbd : ∀ α : ℕ, ∃ C : ℝ, ∀ (q : ℂ) (w : ComplexSpace a), q ∈ additiveInnerRoom θ₀ α₀ upper →
      w ∈ room → ‖infJet (fun R q' z => F R q' z w) q α‖ ≤ C := fun α =>
    ⟨G * (2 / r + 2) ^ α + KJ α, fun q w hq hw =>
      inf_jet_norm_le (d := d) (A := A) (P := P) (c := c) hd hr hc hG0 (Qs := fun q => q ∈ additiveInnerRoom θ₀ α₀ upper)
        (hFan w hw) (hFbd w hw) hQ2 KJ hKJ0 (fun α q hq m hm => hKJw w hw α q hq m hm) α hq⟩
  -- the formal coefficients are analytic in the clock-free variable
  have hfDiff : ∀ w ∈ room, ∀ k : ℕ, DifferentiableOn ℂ (fun ζ => innerFormal k ζ w)
      (Metric.ball 0 formalRadius) := by
    intro w hw k ζ hζ
    have hmem : (ζ, w) ∈ Metric.ball (0 : ℂ) formalRadius ×ˢ room := ⟨hζ, hw⟩
    have hf : AnalyticAt ℂ (fun x : ℂ => ((x, w) : ℂ × ComplexSpace a)) ζ :=
      analyticAt_id.prod analyticAt_const
    exact (AnalyticAt.comp (f := fun x : ℂ => ((x, w) : ℂ × ComplexSpace a)) (x := ζ)
      (hIan k (ζ, w) hmem) hf).differentiableAt.differentiableWithinAt
  refine ⟨{
    inner := F
    innerFormal := innerFormal
    innerInfinite := fun α q w => infJet (fun R q' z => F R q' z w) q α
    formalRadius := formalRadius
    formalRadius_gt := hρ
    gevrey := max G g
    one_le_gevrey := le_trans hG1 (le_max_left _ _)
    inner_analytic := han
    inner_bound := fun R q z w hq hqR hz hw hcap =>
      (hbd R q z w ⟨hq, hqR, hz, hcap⟩ hw).trans (le_max_left _ _)
    inner_anchor := ⟨c, A, P, hc, hA, hP, fun R R' q z w h1 h2 h3 hq hqR hz hw hcap =>
      hanc R R' q z w h1 h2 h3 hq hqR hz hw hcap⟩
    innerFormal_analytic := hIan
    innerFormal_bound := fun k z w hz hw => by
      have h1 : g ^ (k + 1) ≤ (max G g) ^ (k + 1) :=
        pow_le_pow_left₀ hg0 (le_max_right G g) (k + 1)
      have h2 : (0 : ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
      calc ‖innerFormal k z w‖ ≤ g ^ (k + 1) * (k.factorial : ℝ) := hIbd k z w hz hw
        _ ≤ (max G g) ^ (k + 1) * (k.factorial : ℝ) := mul_le_mul_of_nonneg_right h1 h2
    inner_formal := by
      refine ⟨p₀, hp₀, fun proportion hp0 hpp0 => ?_⟩
      obtain ⟨decay, constant, hdec, hconst, hrem⟩ := hIrem proportion hp0 hpp0
      refine ⟨decay, constant, hdec, hconst, fun R q z w hq hqR hz hw hcap J hJ1 hJ2 =>
        hrem R q z w ⟨hq, hqR, hz, hcap⟩ hw J hJ1 hJ2⟩
    innerInfinite_analytic := hanalytic
    innerInfinite_bound := hjetbd
    inner_infinite := by
      intro N
      obtain ⟨Cp, hCp0, hCpb⟩ := inf_poly_exp (P := P) hP hc
      obtain ⟨Cq, hCq0, hCqb⟩ := inf_poly_exp (P := P + N)
        (add_pos_of_pos_of_nonneg hP (Nat.cast_nonneg N)) hc
      obtain ⟨K1, hK1pos, hK1⟩ := inf_poly_exp_inv A c P N hc
      obtain ⟨K2, hK2pos, hK2⟩ := inf_poly_exp_inv 1 (c / 2) 0 N (by linarith : 0 < c / 2)
      set CZ : ℝ := 2 * G * (2 / r + 2) ^ N +
        2 * ∑' j : ℕ, A * (2 / r + 4) ^ N * Cq * Real.exp (-(c / 2) * 2 ^ j) with hCZ
      set C_small_z : ℝ := 2 * G * (2 / r + 2) ^ N with hC_small_z
      set CR1 : ℝ := ∑ α ∈ Finset.range N, ((2 / r + 2) ^ α * K1 + KJ α * K2) * r ^ α with hCR1
      set CR2 : ℝ := K1 * 2 ^ N + (1 + N * 5 ^ N) * (A * Cp) * K2 * (4 * 4 ^ d) ^ N * (1 - Real.exp (-(c / 2)))⁻¹ +
        ∑ α ∈ Finset.range N, KJ α * K2 * 2 ^ N * r ^ α with hCR2
      set Z : ℝ := min r 1 / 4 with hZ
      have hZpos : 0 < Z := by
        have : 0 < min r 1 := lt_min hr one_pos
        linarith
      set S_jets : ℝ := ∑ α ∈ Finset.range N, (G * (2 / r + 2) ^ α + KJ α) * r ^ α with hS_jets
      set C_crude : ℝ := (G + S_jets) / Z ^ N with hC_crude
      set C : ℝ := |CZ| + |C_small_z| + |CR1| + |CR2| + |C_crude| + 1 with hC
      have hCpos : 0 < C := by
        have : 0 ≤ |CZ| + |C_small_z| + |CR1| + |CR2| + |C_crude| := by positivity
        linarith
      refine ⟨C, hCpos, fun R q z w hq hqR hzr hw hcap => ?_⟩
      have hQ2q := hQ2 q hq
      have hqpos : (0 : ℝ) < ‖q‖ := by linarith
      have hR1 : 1 ≤ R := by
        have : 2 < 2 * R := lt_of_le_of_lt hQ2q hqR
        linarith
      have hzN0 : 0 ≤ ‖z‖ ^ N := pow_nonneg (norm_nonneg z) N
      have hR_inv_0 : 0 ≤ (R⁻¹) ^ N := pow_nonneg (inv_nonneg.2 (by linarith : 0 ≤ R)) N
      have hCZ_le : CZ ≤ C := by
        rw [hC]
        linarith [le_abs_self CZ, abs_nonneg C_small_z, abs_nonneg CR1, abs_nonneg CR2, abs_nonneg C_crude]
      have hC_small_z_le : C_small_z ≤ C := by
        rw [hC]
        linarith [le_abs_self C_small_z, abs_nonneg CZ, abs_nonneg CR1, abs_nonneg CR2, abs_nonneg C_crude]
      have hCR1_le : CR1 ≤ C := by
        rw [hC]
        linarith [le_abs_self CR1, abs_nonneg CZ, abs_nonneg C_small_z, abs_nonneg CR2, abs_nonneg C_crude]
      have hCR2_le : CR2 ≤ C := by
        rw [hC]
        linarith [le_abs_self CR2, abs_nonneg CZ, abs_nonneg C_small_z, abs_nonneg CR1, abs_nonneg C_crude]
      have hC_crude_le : C_crude ≤ C := by
        rw [hC]
        linarith [le_abs_self C_crude, abs_nonneg CZ, abs_nonneg C_small_z, abs_nonneg CR1, abs_nonneg CR2]
      by_cases hZ : ‖z‖ < min r 1 / 4
      · obtain ⟨k0, hk0, hk0'⟩ := inf_dyadic_floor (R := ‖q‖) (by linarith)
        by_cases hRB : R ≤ (2 : ℝ) ^ k0
        · have hrem := inf_rem_small (d := d) hd hr hc hA.le hP hG0
            (hFan w hw) (hFbd w hw) (hFst w hw) hQ2 N KJ hKJ0
            (fun α q hq m hm => hKJw w hw α q hq m hm)
            K1 K2 hK1pos hK2pos hK1 hK2 q hq k0 hk0 hk0' R z hR1 hRB hqR hZ hzr
          calc ‖F R q z w - ∑ α ∈ Finset.range N, infJet (fun R q' z => F R q' z w) q α * z ^ α‖
              ≤ 2 * G * (2 / r + 2) ^ N * ‖z‖ ^ N + CR1 * (R⁻¹) ^ N := hrem
            _ = C_small_z * ‖z‖ ^ N + CR1 * (R⁻¹) ^ N := by rfl
            _ ≤ C * ‖z‖ ^ N + C * (R⁻¹) ^ N := by
                apply add_le_add
                · exact mul_le_mul_of_nonneg_right hC_small_z_le hzN0
                · exact mul_le_mul_of_nonneg_right hCR1_le hR_inv_0
            _ = C * (‖z‖ ^ N + (R⁻¹) ^ N) := by ring
        · push_neg at hRB
          have hRk : (2 : ℝ) ^ k0 ≤ R := hRB.le
          have hrem := inf_rem_big (d := d) hd hr hc hA.le hP hG0
            (hFan w hw) (hFbd w hw) (hFst w hw) hQ2 N KJ hKJ0
            (fun α q hq m hm => hKJw w hw α q hq m hm)
            Cp Cq K1 K2 hCp0.le hCq0.le hK1pos hK2pos hCpb hCqb hK1 hK2
            q hq k0 hk0 hk0' R z hRk hqR hZ hzr hcap
          calc ‖F R q z w - ∑ α ∈ Finset.range N, infJet (fun R q' z => F R q' z w) q α * z ^ α‖
              ≤ CZ * ‖z‖ ^ N + CR2 * (R⁻¹) ^ N := hrem
            _ ≤ C * ‖z‖ ^ N + C * (R⁻¹) ^ N := by
                apply add_le_add
                · exact mul_le_mul_of_nonneg_right hCZ_le hzN0
                · exact mul_le_mul_of_nonneg_right hCR2_le hR_inv_0
            _ = C * (‖z‖ ^ N + (R⁻¹) ^ N) := by ring
      · push_neg at hZ
        have hZle : Z ≤ ‖z‖ := hZ
        have hZN : Z ^ N ≤ ‖z‖ ^ N := pow_le_pow_left₀ hZpos.le hZle N
        have hZNpos : 0 < Z ^ N := pow_pos hZpos N
        have h1 : 1 ≤ ‖z‖ ^ N / Z ^ N := (one_le_div₀ hZNpos).2 hZN
        have htri := norm_sub_le (F R q z w)
          (∑ α ∈ Finset.range N, infJet (fun R q' z => F R q' z w) q α * z ^ α)
        have hz2r : ‖z‖ < 2 * r := by linarith
        have hF_le : ‖F R q z w‖ ≤ G := hFbd w hw R q z hR1 hq hqR hz2r hcap
        have hsum_le : ‖∑ α ∈ Finset.range N, infJet (fun R q' z => F R q' z w) q α * z ^ α‖ ≤ S_jets := by
          refine (norm_sum_le _ _).trans ?_
          refine Finset.sum_le_sum fun α hα => ?_
          rw [norm_mul, norm_pow]
          have hj := inf_jet_norm_le (d := d) (A := A) (P := P) (c := c) hd hr hc hG0
            (Qs := fun q => q ∈ additiveInnerRoom θ₀ α₀ upper)
            (hFan w hw) (hFbd w hw) hQ2 KJ hKJ0 (fun α q hq m hm => hKJw w hw α q hq m hm) α hq
          have hz_pow : ‖z‖ ^ α ≤ r ^ α := pow_le_pow_left₀ (norm_nonneg z) hzr.le α
          have hterm_nonneg : 0 ≤ G * (2 / r + 2) ^ α + KJ α :=
            add_nonneg (mul_nonneg hG0 (pow_nonneg (by positivity) α)) (hKJ0 α)
          exact mul_le_mul hj hz_pow (pow_nonneg (norm_nonneg z) α) hterm_nonneg
        have htot : ‖F R q z w - ∑ α ∈ Finset.range N, infJet (fun R q' z => F R q' z w) q α * z ^ α‖ ≤
            G + S_jets := by linarith
        have hS_jets_nonneg : 0 ≤ S_jets := by
          apply Finset.sum_nonneg
          intro α _
          have hterm_nonneg : 0 ≤ G * (2 / r + 2) ^ α + KJ α :=
            add_nonneg (mul_nonneg hG0 (pow_nonneg (by positivity) α)) (hKJ0 α)
          exact mul_nonneg hterm_nonneg (pow_nonneg hr.le α)
        have hG_S_pos : 0 ≤ G + S_jets := add_nonneg hG0 hS_jets_nonneg
        have hmult : G + S_jets ≤ C_crude * ‖z‖ ^ N := by
          calc G + S_jets = (G + S_jets) * 1 := by ring
            _ ≤ (G + S_jets) * (‖z‖ ^ N / Z ^ N) := mul_le_mul_of_nonneg_left h1 hG_S_pos
            _ = ((G + S_jets) / Z ^ N) * ‖z‖ ^ N := by ring
            _ = C_crude * ‖z‖ ^ N := by rfl
        calc ‖F R q z w - ∑ α ∈ Finset.range N, infJet (fun R q' z => F R q' z w) q α * z ^ α‖
            ≤ G + S_jets := htot
          _ ≤ C_crude * ‖z‖ ^ N := hmult
          _ ≤ C * ‖z‖ ^ N := mul_le_mul_of_nonneg_right hC_crude_le hzN0
          _ ≤ C * ‖z‖ ^ N + C * (R⁻¹) ^ N := by
              have : 0 ≤ C * (R⁻¹) ^ N := mul_nonneg hCpos.le hR_inv_0
              linarith
          _ = C * (‖z‖ ^ N + (R⁻¹) ^ N) := by ring
    infinite_formal := by
      intro α
      refine ⟨p₀, hp₀, fun proportion hp0 hpp0 => ?_⟩
      obtain ⟨decay, constant, hdec, hconst, hrem⟩ := hIrem proportion hp0 hpp0
      have hinf_part : ∀ w ∈ room, ∀ q : ℂ, q ∈ additiveInnerRoom θ₀ α₀ upper → ∀ J : ℕ,
          proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖infJet (fun R q' z => F R q' z w) q α -
            ∑ k ∈ Finset.range J, (iteratedDeriv α (fun ζ => innerFormal k ζ w) 0 / (α.factorial : ℂ)) * q⁻¹ ^ k‖ ≤
            (KJ α + constant * (2 / r + 2) ^ α) * Real.exp (-(min decay (c / 4) * ‖q‖)) := by
        intro w hw
        exact inf_formal_part (d := d) hd hr hc hG0 hr_le
          (hFan w hw) (hFbd w hw) hQ2 (hfDiff w hw)
          proportion decay constant hdec hconst.le
          (fun R q ζ hq h1 hqR hz hcap J hJ1 hJ2 =>
            hrem R q ζ w ⟨hq, hqR, hz, hcap⟩ hw J hJ1 hJ2)
          (KJ α) (hKJ0 α) α (fun q hq m hm => hKJw w hw α q hq m hm)
      set decay' : ℝ := min decay (c / 4) with hdecay'
      set constant' : ℝ := KJ α + constant * (2 / r + 2) ^ α + 1 with hconstant'
      have hdec' : 0 < decay' := lt_min hdec (by linarith : 0 < c / 4)
      have hconst' : 0 < constant' := by
        have : 0 ≤ KJ α := hKJ0 α
        have : 0 ≤ constant * (2 / r + 2) ^ α := mul_nonneg hconst.le (by positivity)
        linarith
      refine ⟨decay', constant', hdec', hconst', fun q w hq hw J hJ1 hJ2 => ?_⟩
      have hbound := hinf_part w hw q hq J hJ1 hJ2
      have hexp_nonneg : 0 ≤ Real.exp (-(decay' * ‖q‖)) := (Real.exp_pos _).le
      calc ‖infJet (fun R q' z => F R q' z w) q α -
            ∑ k ∈ Finset.range J, (iteratedDeriv α (fun z => innerFormal k z w) 0 / (α.factorial : ℂ)) * q⁻¹ ^ k‖
          ≤ (KJ α + constant * (2 / r + 2) ^ α) * Real.exp (-(decay' * ‖q‖)) := hbound
        _ ≤ (KJ α + constant * (2 / r + 2) ^ α + 1) * Real.exp (-(decay' * ‖q‖)) := by
            have : (KJ α + constant * (2 / r + 2) ^ α) ≤ (KJ α + constant * (2 / r + 2) ^ α + 1) := by linarith
            exact mul_le_mul_of_nonneg_right this hexp_nonneg
        _ = constant' * Real.exp (-(decay' * ‖q‖)) := by rfl }, fun R q z w => rfl⟩


end Hilbert16.AdditiveB
