import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.LogPassage
import Hilbert16.BoxKernels.LogSegment
import Hilbert16.BoxKernels.PowerPassage
import Hilbert16.Flows.ODEDependence
import Hilbert16.TerminalModels.AnalyticKernels
import Hilbert16.TerminalModels.ScalarDependence
/-!
# Ordinary kernel of a clock-power passage at equal endpoint logarithms

The normalized field is
`z_s = b (v - u) (exp (logSegment u v s))^λ f(X(s), z)`.
At `v = u` the coefficient vanishes, so every constant state is a solution.
Analytic dependence supplies an ordinary kernel on a ball about that
reference point. Nearby unequal endpoints keep the moving clock power.
Source: 10-terminal.tex:180–195.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Set Metric Filter
open scoped Topology

variable {r : ℕ}

/-- Equal endpoint logarithms make the constant state a reference solution of
the clock-power passage field. The ball contains nearby amplitudes, profile
coefficients, endpoint logarithms and initial states. -/
theorem exists_power_equal_end_ordinary_kernel
    (lam : ℝ) (exponent : Fin r → ℝ) (g : Space r × ℝ → ℝ)
    (Dg : Set (Space r × ℝ)) (hDg : IsOpen Dg)
    (hg : AnalyticOnNhd ℝ g Dg)
    (c₀ : Space r) (b₀ u₀ z₀ : ℝ)
    (hbase : (fun j => c₀ j * Real.exp (exponent j * u₀), z₀) ∈ Dg) :
    ∃ (center : Space (r + 4)) (ρ : ℝ) (_hρ : 0 < ρ)
      (K : ScalarKernel (r + 4)) (E : OrdinaryKernelExtension K),
      center = Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc c₀ b₀) u₀) u₀) z₀ ∧
      K.domain = ball center ρ ∧
      closedBall center ρ ⊆ E.domain ∧
      K.kind = KernelKind.ordinary ∧
      K.role = (fun j => if j = Fin.last (r + 3) then ArgumentRole.inputState
        else ArgumentRole.fieldParameter) ∧
      K.input = (fun x => x (Fin.last (r + 3))) ∧
      K.field = (fun x =>
        passageSlope (Fin.init x.1) *
          (passageFinish (Fin.init x.1) - passageStart (Fin.init x.1)) *
          Real.rpow (Real.exp (logSegment
            (passageStart (Fin.init x.1))
            (passageFinish (Fin.init x.1))
            x.2.1)) lam *
          g (logSegmentProfile exponent
            (passageCoeff (Fin.init x.1))
            (passageStart (Fin.init x.1))
            (passageFinish (Fin.init x.1))
            x.2.1,
            x.2.2)) := by
  let a := r + 3
  let D := logPassageDomain (r := r) exponent Dg
  have hD : IsOpen D := isOpen_logPassageDomain exponent hDg
  let f := powerPassageField (r := r) lam exponent g
  have hf : AnalyticOnNhd ℝ f D :=
    fun x hx => powerPassageField_analytic lam exponent g hg hx
  let p₀ : Space a := Fin.snoc (Fin.snoc (Fin.snoc c₀ b₀) u₀) u₀
  let z : ℝ → ℝ := fun _ => z₀
  have hroom : ∀ t ∈ Icc (0 : ℝ) 1, (p₀, t, fun _ : Fin 1 => z t) ∈ D := by
    intro t _ht
    change logPassageRead exponent (p₀, t, fun _ : Fin 1 => z t) ∈ Dg
    have hprof : logSegmentProfile exponent (passageCoeff p₀) (passageStart p₀)
        (passageFinish p₀) t = fun j => c₀ j * Real.exp (exponent j * u₀) := by
      have hc : passageCoeff p₀ = c₀ := by
        funext j
        simp [p₀]
      have hu : passageStart p₀ = u₀ := by
        simp [p₀]
      have hv : passageFinish p₀ = u₀ := by
        simp [p₀]
      rw [hc, hu, hv]
      exact logSegmentProfile_equal_ends exponent c₀ u₀ t
    have hread : logPassageRead exponent (p₀, t, fun _ : Fin 1 => z t) =
        (fun j => c₀ j * Real.exp (exponent j * u₀), z₀) := by
      simp [logPassageRead, hprof, z]
    exact hread ▸ hbase
  have hz : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt z (f (p₀, t, fun _ : Fin 1 => z t) 0) t := by
    intro t _ht
    have hzero : f (p₀, t, fun _ : Fin 1 => z t) 0 = 0 := by
      simp [f, powerPassageField, p₀]
    simpa [hzero] using hasDerivAt_const t z₀
  have hpath : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun (s : ℝ) (_ : Fin 1) => z s)
        (f (p₀, t, fun _ : Fin 1 => z t)) t := by
    intro t ht
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    exact hz t ht
  obtain ⟨U, Φ, hU, hbaseU, hΦ, hinitial, hode⟩ :=
    Hilbert16.Blueprint.Packages.analytic_ode_dependence_proof a 1 D hD f hf p₀
      (fun t _ => z t) hroom hpath
  have hone (y : Space 1) : (fun _ : Fin 1 => y 0) = y := by
    funext j
    fin_cases j
    rfl
  let F : AnalyticScalarFlow (a + 1) := {
    domain := scalarInput a ⁻¹' U
    domain_open := hU.preimage (continuous_iff_continuousAt.mpr
      (fun x => (scalarInput_analytic x).continuousAt))
    stateDomain := scalarState a ⁻¹' D
    stateDomain_open := hD.preimage (continuous_iff_continuousAt.mpr
      (fun x => (scalarState_analytic x).continuousAt))
    field := fun x => f (scalarState a x) 0
    field_analytic := by
      intro x hx
      exact analyticAt_pi_iff.mp ((hf _ hx).comp (scalarState_analytic x)) 0
    input := fun x => x (Fin.last a)
    input_analytic :=
      (ContinuousLinearMap.proj (Fin.last a) : Space (a + 1) →L[ℝ] ℝ).analyticOnNhd _
    solution := fun x t => Φ (scalarInput a x, t) 0
    initial := by
      intro x hx
      exact congrFun (hinitial _ _ hx) 0
    room := by
      intro x hx t ht
      change (Fin.init x, t, fun _ : Fin 1 => Φ (scalarInput a x, t) 0) ∈ D
      rw [hone]
      exact (hode _ _ hx t ht).1
    derivative := by
      intro x hx t ht
      have h := hasDerivAt_pi.mp (hode _ _ hx t ht).2 0
      simpa only [scalarInput, scalarState, hone] using h
    endpoint_analytic := by
      intro x hx
      have hmap : AnalyticAt ℝ (fun y => (scalarInput a y, (1 : ℝ))) x :=
        (scalarInput_analytic x).prod analyticAt_const
      have hcomp : AnalyticAt ℝ (fun y : Space (a + 1) => Φ (scalarInput a y, 1)) x :=
        AnalyticAt.comp (g := Φ) (f := fun y : Space (a + 1) => (scalarInput a y, (1 : ℝ)))
          (hΦ (scalarInput a x, 1) ⟨hx, by norm_num⟩) hmap
      exact analyticAt_pi_iff.mp hcomp 0 }
  have hcenter : Fin.snoc p₀ (z 0) ∈ F.domain := by
    change scalarInput a (Fin.snoc p₀ (z 0)) ∈ U
    simpa [scalarInput] using hbaseU
  obtain ⟨ρ, hρ, hinside⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (F.domain_open.mem_nhds hcenter)
  let center : Space (r + 4) := Fin.snoc p₀ (z 0)
  let role : Fin (r + 4) → ArgumentRole :=
    fun j => if j = Fin.last (r + 3) then .inputState else .fieldParameter
  let K := F.kernelOnBall role center ρ hρ hinside
  let E := F.ordinaryExtension role center ρ hρ hinside
  refine ⟨center, ρ, hρ, K, E, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · unfold K AnalyticScalarFlow.kernelOnBall
    rfl
  · unfold E AnalyticScalarFlow.ordinaryExtension
    exact hinside
  · unfold K AnalyticScalarFlow.kernelOnBall
    rfl
  · unfold K AnalyticScalarFlow.kernelOnBall role
    rfl
  · unfold K AnalyticScalarFlow.kernelOnBall
    rfl
  · ext x
    unfold K AnalyticScalarFlow.kernelOnBall F f powerPassageField powerPassageClock
      scalarState logPassageRead
    rfl

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.exists_power_equal_end_ordinary_kernel
