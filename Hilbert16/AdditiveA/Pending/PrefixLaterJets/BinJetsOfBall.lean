import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.AnalyticBallRealDerivatives
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BinWindowJetBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RealPartBallDerivatives
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.JetsOfBall
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
/-! # Jets of binned later transitions from bounds on complex balls -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private theorem exists_pow_mul_exp_neg_bound_bins (P : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ P * Real.exp (-(c * x)) ≤ K := by
  classical
  set f : ℝ → ℝ := fun x => (1 + x) ^ P * Real.exp (-(c * x)) with hf
  have hcont : Continuous f := by
    rw [hf]; fun_prop
  have hbase := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (P : ℝ) c hc
  have hupper : Filter.Tendsto
      (fun x : ℝ => (2 : ℝ) ^ P * (x ^ (P : ℝ) * Real.exp (-(c * x))))
      Filter.atTop (nhds 0) := by
    simpa using hbase.const_mul ((2 : ℝ) ^ P)
  have htend : Filter.Tendsto f Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [hf]
      exact mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + x) P) (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : (0 : ℝ) ≤ x := by linarith
      have hle : (1 + x) ^ P ≤ (2 * x) ^ P :=
        pow_le_pow_left₀ (by linarith) (by linarith) P
      calc (1 + x) ^ P * Real.exp (-(c * x)) ≤ (2 * x) ^ P * Real.exp (-(c * x)) := by
            gcongr
        _ = (2 : ℝ) ^ P * (x ^ P * Real.exp (-(c * x))) := by rw [mul_pow]; ring
        _ = (2 : ℝ) ^ P * (x ^ (P : ℝ) * Real.exp (-(c * x))) := by rw [Real.rpow_natCast]
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ x : ℝ, R₀ ≤ x → f x ≤ 1 := by
    have hev : ∀ᶠ x : ℝ in Filter.atTop, f x ∈ Metric.closedBall (0 : ℝ) 1 :=
      htend (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num))
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.1 hev
    refine ⟨R₀, fun x hx => ?_⟩
    have h := hR₀ x hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h
    have := (abs_le.1 h).2
    linarith
  set R := max R₀ 0 with hRdef
  have hRle : ∀ x : ℝ, R ≤ x → f x ≤ 1 := fun x hx => hR₀ x ((le_max_left _ _).trans hx)
  obtain ⟨x₀, -, hx₀max⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (0 : ℝ) R).Nonempty from ⟨0, le_refl 0, le_max_right _ _⟩)
    hcont.continuousOn
  refine ⟨max 1 (f x₀), le_trans zero_le_one (le_max_left _ _), fun x hx => ?_⟩
  rcases lt_or_ge x R with h | h
  · exact (hx₀max ⟨hx, le_of_lt h⟩).trans (le_max_right _ _)
  · exact (hRle x h).trans (le_max_left _ _)

private theorem complexIndependentJet_eventuallyEq_bins {d : ℕ} {f g : ComplexSpace d → ℂ}
    {x : ComplexSpace d} (h : f =ᶠ[nhds x] g) (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word f =ᶠ[nhds x] complexIndependentJet word g := by
  induction word with
  | nil => exact h
  | cons slot word ih =>
      have hd := ih.fderiv (𝕜 := ℝ)
      filter_upwards [hd] with y hy
      simp only [complexIndependentJet, hy]

/-- If, beyond one threshold of the family, near each test input of the fringe the transition function is a
bin series `∑ᶠ p, ψ(16 Re ℓ − p) g_p` whose bin terms near the bin of the test input are holomorphic and bounded
by `A exp (-(B + δ) r)` on a complex ball of radius at least `(Cp (1 + r)^P)⁻¹`, on which `ℓ` is holomorphic and
moves by at most `1/64`, its independent jets decay at the budget `B`.
Source: `07-regular.tex:535–557`; `06-additive.tex:1436–1450`; `04-calculus.tex:90–109,280–313`. -/
theorem later_jets_of_binned_ball_bounds (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (t : TransitionRequest m) (f ℓ : ComplexSpace (n + k) → ℂ) (g : ℤ → ComplexSpace (n + k) → ℂ)
    (H₀ : RateThreshold m)
    (hH₀ : ∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1)
    (A Cp δ : ℝ) (P : ℕ) (hA : 0 ≤ A) (hCp : 0 ≤ Cp) (hδ : 0 < δ)
    (hball : ∀ i' z, z ∈ ((T.test i').geometry.room t.sign t.band).fringe →
      H₀.Ready (T.test i').path z.re →
      0 ≤ (((T.test i').geometry.determination t.sign t.band).scale t.band z).re ∧
      ∃ ρx : ℝ, 0 < ρx ∧ ρx ≤ 1 ∧
        1 / ρx ≤ Cp * (1 + (((T.test i').geometry.determination t.sign t.band).scale t.band z).re) ^ P ∧
        AnalyticOnNhd ℂ ℓ (Metric.ball ((T.test i').input z) ρx) ∧
        (∀ y ∈ Metric.ball ((T.test i').input z) ρx, ‖ℓ y - ℓ ((T.test i').input z)‖ ≤ 1 / 64) ∧
        (∀ y ∈ Metric.ball ((T.test i').input z) ρx,
          f y = ∑ᶠ p : ℤ, (binBump (16 * (ℓ y).re - p) : ℂ) * g p y) ∧
        ∀ p ∈ Finset.Icc (⌊16 * (ℓ ((T.test i').input z)).re⌋ - 1)
            (⌊16 * (ℓ ((T.test i').input z)).re⌋ + 2),
          AnalyticOnNhd ℂ (g p) (Metric.ball ((T.test i').input z) ρx) ∧
          ∀ y ∈ Metric.ball ((T.test i').input z) ρx, ‖g p y‖ ≤
            A * Real.exp (-((t.budget + δ) *
              (((T.test i').geometry.determination t.sign t.band).scale t.band z).re))) :
    EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word' f ((T.test i).input z)‖ ≤
        K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  set N : ℕ := (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives.sup
    List.length with hNdef
  obtain ⟨Cbw, hCbw0, hbw⟩ := binWindow_independentJet_bound N
  obtain ⟨Kabs, hKabs0, hKabs⟩ := exists_pow_mul_exp_neg_bound_bins (P * N) hδ
  set C₁ : ℝ := (2 * ((N : ℝ) + 1) * (Cp + 1)) ^ N with hC₁
  refine ⟨Cbw * A * C₁ * Kabs, H₀, hH₀, ?_⟩
  intro K H hK hH i' word' hword z hz hready
  have hready₀ : H₀.Ready (T.test i').path z.re := fun e he => hready e (hH e he)
  obtain ⟨hr0, ρx, hρx, hρx1, hρxC, hℓan, hℓmot, hfg, hg⟩ := hball i' z hz hready₀
  set r : ℝ := (((T.test i').geometry.determination t.sign t.band).scale t.band z).re with hrdef
  set x₀ := (T.test i').input z with hx₀
  have hlen : word'.length ≤ N := Finset.le_sup (f := List.length) hword
  set Mb : ℝ := A * Real.exp (-((t.budget + δ) * r)) with hMb
  have hMb0 : 0 ≤ Mb := mul_nonneg hA (Real.exp_pos _).le
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set D0 : ℝ := max 1 (2 * ((N : ℝ) + 1) / ρx) with hD0
  have hD01 : 1 ≤ D0 := le_max_left _ _
  -- the bin function
  set L : ComplexSpace (n + k) → ℝ := fun y => 16 * (ℓ y).re with hLdef
  have hLcd : ContDiffOn ℝ (⊤ : ℕ∞) L (Metric.ball x₀ ρx) := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) ℓ (Metric.ball x₀ ρx) :=
      (hℓan.contDiffOn Metric.isOpen_ball.uniqueDiffOn).restrict_scalars ℝ
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (ℓ y).re) (Metric.ball x₀ ρx) :=
      Complex.reCLM.contDiff.comp_contDiffOn h1
    exact contDiffOn_const.mul h2
  have hLder : ∀ r' : ℕ, 1 ≤ r' → r' ≤ N → ‖iteratedFDeriv ℝ r' L x₀‖ ≤ D0 ^ r' := by
    intro r' hr1 hrN
    set fL : ComplexSpace (n + k) → ℂ := fun y => (16 : ℂ) * ℓ y with hfL
    have hfLan : AnalyticOnNhd ℂ fL (Metric.ball x₀ ρx) := fun y hy => analyticAt_const.mul (hℓan y hy)
    have hb : ∀ y ∈ Metric.ball x₀ ρx, ‖fL y - fL x₀‖ ≤ 1 / 4 := by
      intro y hy
      have h16 : fL y - fL x₀ = (16 : ℂ) * (ℓ y - ℓ x₀) := by rw [hfL]; ring
      rw [h16, norm_mul]
      have hn : ‖(16 : ℂ)‖ = 16 := by norm_num
      rw [hn]
      have := hℓmot y hy
      linarith
    have h := realPart_iteratedFDeriv_bound_of_analytic_ball hρx (by norm_num) hfLan hb N r' hr1 hrN
    have hLeq : L = fun y => (fL y).re := by
      funext y; simp [hLdef, hfL]
    rw [hLeq]
    calc ‖iteratedFDeriv ℝ r' (fun y => (fL y).re) x₀‖
        ≤ 1 / 4 * (2 * ((N : ℝ) + 1) / ρx) ^ r' := h
      _ ≤ 1 * D0 ^ r' := mul_le_mul (by norm_num)
          (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (by positivity) (by norm_num)
      _ = D0 ^ r' := one_mul _
  have hterm : ∀ p ∈ Finset.Icc (⌊L x₀⌋ - 1) (⌊L x₀⌋ + 2),
      ContDiffOn ℝ (⊤ : ℕ∞) (g p) (Metric.ball x₀ ρx) ∧
        ∀ r' : ℕ, r' ≤ N → ‖iteratedFDeriv ℝ r' (g p) x₀‖ ≤ Mb * D0 ^ r' := by
    intro p hp
    obtain ⟨hgan, hgbd⟩ := hg p hp
    refine ⟨(hgan.contDiffOn Metric.isOpen_ball.uniqueDiffOn).restrict_scalars ℝ, fun r' hr' => ?_⟩
    have hδb : 0 < ρx / ((N : ℝ) + 1) := div_pos hρx hN1
    have hx : x₀ ∈ Metric.ball x₀ (ρx - (r' : ℝ) * (ρx / ((N : ℝ) + 1))) := by
      rw [Metric.mem_ball, dist_self, sub_pos]
      have hrN : (r' : ℝ) ≤ N := by exact_mod_cast hr'
      rw [mul_div_assoc', div_lt_iff₀ hN1]
      nlinarith
    have h := real_iteratedFDeriv_bound_of_analytic_ball hMb0 hδb hgan hgbd r' hx
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hMb0)
    apply pow_le_pow_left₀ (by positivity)
    rw [show 2 / (ρx / ((N : ℝ) + 1)) = 2 * ((N : ℝ) + 1) / ρx by field_simp]
    exact le_max_right _ _
  have hbw' := hbw (n + k) (Metric.ball x₀ ρx) L g x₀ Mb D0 Metric.isOpen_ball
    (Metric.mem_ball_self hρx) hLcd hMb0 hD01 hLder hterm word' hlen
  -- the jet of the transition is that of the bin series
  have hev : f =ᶠ[nhds x₀] (fun y => ∑ᶠ p : ℤ, (binBump (L y - p) : ℂ) * g p y) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρx)] with y hy
    exact hfg y hy
  have hjeq : complexIndependentJet word' f x₀ =
      complexIndependentJet word' (fun y => ∑ᶠ p : ℤ, (binBump (L y - p) : ℂ) * g p y) x₀ :=
    (complexIndependentJet_eventuallyEq_bins hev word').eq_of_nhds
  have hpow1 : (1 : ℝ) ≤ (1 + r) ^ P := one_le_pow₀ (by linarith)
  have hD0le : D0 ≤ 2 * ((N : ℝ) + 1) * (Cp + 1) * (1 + r) ^ P := by
    apply max_le
    · have h1 : (1 : ℝ) ≤ 2 * ((N : ℝ) + 1) := by have : (0 : ℝ) ≤ N := Nat.cast_nonneg _; linarith
      have h2 : (1 : ℝ) ≤ (Cp + 1) * (1 + r) ^ P := one_le_mul_of_one_le_of_one_le (by linarith) hpow1
      nlinarith
    · have h1 : 2 * ((N : ℝ) + 1) / ρx = 2 * ((N : ℝ) + 1) * (1 / ρx) := by ring
      rw [h1, mul_assoc (2 * ((N : ℝ) + 1))]
      have h2 : 1 / ρx ≤ (Cp + 1) * (1 + r) ^ P :=
        hρxC.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hD0pow : D0 ^ N ≤ C₁ * (1 + r) ^ (P * N) := by
    calc D0 ^ N ≤ (2 * ((N : ℝ) + 1) * (Cp + 1) * (1 + r) ^ P) ^ N :=
          pow_le_pow_left₀ (by positivity) hD0le N
      _ = C₁ * (1 + r) ^ (P * N) := by rw [hC₁, mul_pow, ← pow_mul]
  have habs := hKabs r hr0
  have hsplit : Real.exp (-((t.budget + δ) * r)) = Real.exp (-(t.budget * r)) * Real.exp (-(δ * r)) := by
    rw [← Real.exp_add]; ring_nf
  calc ‖complexIndependentJet word' f x₀‖
      = ‖complexIndependentJet word' (fun y => ∑ᶠ p : ℤ, (binBump (L y - p) : ℂ) * g p y) x₀‖ := by
        rw [hjeq]
    _ ≤ Cbw * Mb * D0 ^ N := hbw'
    _ ≤ Cbw * Mb * (C₁ * (1 + r) ^ (P * N)) :=
        mul_le_mul_of_nonneg_left hD0pow (mul_nonneg hCbw0 hMb0)
    _ = Cbw * A * C₁ * ((1 + r) ^ (P * N) * Real.exp (-(δ * r))) * Real.exp (-(t.budget * r)) := by
        rw [hMb, hsplit]; ring
    _ ≤ Cbw * A * C₁ * Kabs * Real.exp (-(t.budget * r)) := by
        have hAC : 0 ≤ Cbw * A * C₁ := by positivity
        have := mul_le_mul_of_nonneg_left habs hAC
        have he := (Real.exp_pos (-(t.budget * r))).le
        nlinarith
    _ ≤ K * Real.exp (-t.budget * r) := by
        rw [neg_mul]
        exact mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le

end Hilbert16.AdditiveA
