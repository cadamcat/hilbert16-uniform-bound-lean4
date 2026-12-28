import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.AnalyticBallRealDerivatives
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.SmoothJetNorm
import Hilbert16.AdditiveA.PrefixTransitionDefs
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
/-! # Jets of the later transitions from bounds on complex balls -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private theorem exists_pow_mul_exp_neg_bound_later (P : ℕ) {c : ℝ} (hc : 0 < c) :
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

/-- If, beyond one threshold of the family, the transition function is holomorphic and bounded by
`A exp (-(B + δ) r)` on a complex ball of radius at least `(Cp (1 + r)^P)⁻¹` about each test input of the
fringe (`r` the own real part), its independent jets of the plan's derivative words decay at the
budget `B`. Source: `07-regular.tex:535–557`; `04-calculus.tex:90–109,280–313`. -/
theorem later_jets_of_ball_bounds (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (t : TransitionRequest m) (f : ComplexSpace (n + k) → ℂ) (H₀ : RateThreshold m)
    (hH₀ : ∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1)
    (A Cp δ : ℝ) (P : ℕ) (hA : 0 ≤ A) (hCp : 0 ≤ Cp) (hδ : 0 < δ)
    (hball : ∀ i' z, z ∈ ((T.test i').geometry.room t.sign t.band).fringe →
      H₀.Ready (T.test i').path z.re →
      0 ≤ (((T.test i').geometry.determination t.sign t.band).scale t.band z).re ∧
      ∃ ρx : ℝ, 0 < ρx ∧ ρx ≤ 1 ∧
        1 / ρx ≤ Cp * (1 + (((T.test i').geometry.determination t.sign t.band).scale t.band z).re) ^ P ∧
        AnalyticOnNhd ℂ f (Metric.ball ((T.test i').input z) ρx) ∧
        ∀ y ∈ Metric.ball ((T.test i').input z) ρx, ‖f y‖ ≤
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
  obtain ⟨Kabs, hKabs0, hKabs⟩ := exists_pow_mul_exp_neg_bound_later (P * N) hδ
  set C₁ : ℝ := (2 * ((N : ℝ) + 1) * (Cp + 1)) ^ N with hC₁
  refine ⟨A * C₁ * Kabs, H₀, hH₀, ?_⟩
  intro K H hK hH i' word' hword z hz hready
  have hready₀ : H₀.Ready (T.test i').path z.re := fun e he => hready e (hH e he)
  obtain ⟨hr0, ρx, hρx, hρx1, hρxC, hfan, hfbd⟩ := hball i' z hz hready₀
  set r : ℝ := (((T.test i').geometry.determination t.sign t.band).scale t.band z).re with hrdef
  set x₀ := (T.test i').input z with hx₀
  have hlen : word'.length ≤ N := Finset.le_sup (f := List.length) hword
  set Mb : ℝ := A * Real.exp (-((t.budget + δ) * r)) with hMb
  have hMb0 : 0 ≤ Mb := mul_nonneg hA (Real.exp_pos _).le
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hδb : 0 < ρx / ((N : ℝ) + 1) := div_pos hρx hN1
  have hx₀in : x₀ ∈ Metric.ball x₀ (ρx - (word'.length : ℝ) * (ρx / ((N : ℝ) + 1))) := by
    rw [Metric.mem_ball, dist_self, sub_pos]
    have hl : (word'.length : ℝ) ≤ N := by exact_mod_cast hlen
    rw [mul_div_assoc', div_lt_iff₀ hN1]
    nlinarith
  have hiter := real_iteratedFDeriv_bound_of_analytic_ball hMb0 hδb hfan hfbd word'.length hx₀in
  have hcd : ContDiffOn ℝ (⊤ : ℕ∞) f (Metric.ball x₀ ρx) :=
    (hfan.contDiffOn Metric.isOpen_ball.uniqueDiffOn).restrict_scalars ℝ
  have hjet := complexIndependentJet_norm_le_iteratedFDeriv Metric.isOpen_ball hcd
    (Metric.mem_ball_self hρx) word'
  have hbase : 2 / (ρx / ((N : ℝ) + 1)) ≤ 2 * ((N : ℝ) + 1) * (Cp + 1) * (1 + r) ^ P := by
    have h1 : 2 / (ρx / ((N : ℝ) + 1)) = 2 * ((N : ℝ) + 1) * (1 / ρx) := by field_simp
    rw [h1]
    have h2 : 1 / ρx ≤ (Cp + 1) * (1 + r) ^ P :=
      hρxC.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * ((N : ℝ) + 1))
    linarith
  have hbase1 : 1 ≤ 2 / (ρx / ((N : ℝ) + 1)) := by
    rw [le_div_iff₀ hδb, one_mul, div_le_iff₀ hN1]
    nlinarith
  have hpow : (2 / (ρx / ((N : ℝ) + 1))) ^ word'.length ≤ C₁ * (1 + r) ^ (P * N) := by
    calc (2 / (ρx / ((N : ℝ) + 1))) ^ word'.length ≤ (2 / (ρx / ((N : ℝ) + 1))) ^ N :=
          pow_le_pow_right₀ hbase1 hlen
      _ ≤ (2 * ((N : ℝ) + 1) * (Cp + 1) * (1 + r) ^ P) ^ N :=
          pow_le_pow_left₀ (by positivity) hbase N
      _ = C₁ * (1 + r) ^ (P * N) := by rw [hC₁, mul_pow, ← pow_mul]
  have habs := hKabs r hr0
  have hsplit : Real.exp (-((t.budget + δ) * r)) = Real.exp (-(t.budget * r)) * Real.exp (-(δ * r)) := by
    rw [← Real.exp_add]; ring_nf
  calc ‖complexIndependentJet word' f x₀‖ ≤ ‖iteratedFDeriv ℝ word'.length f x₀‖ := hjet
    _ ≤ Mb * (2 / (ρx / ((N : ℝ) + 1))) ^ word'.length := hiter
    _ ≤ Mb * (C₁ * (1 + r) ^ (P * N)) := mul_le_mul_of_nonneg_left hpow hMb0
    _ = A * C₁ * ((1 + r) ^ (P * N) * Real.exp (-(δ * r))) * Real.exp (-(t.budget * r)) := by
        rw [hMb, hsplit]; ring
    _ ≤ A * C₁ * Kabs * Real.exp (-(t.budget * r)) := by
        have hAC : 0 ≤ A * C₁ := mul_nonneg hA (by positivity)
        have := mul_le_mul_of_nonneg_left habs hAC
        have he := (Real.exp_pos (-(t.budget * r))).le
        nlinarith
    _ ≤ K * Real.exp (-t.budget * r) := by
        rw [neg_mul]
        exact mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le

end Hilbert16.AdditiveA
