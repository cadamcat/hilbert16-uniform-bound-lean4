import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.LogSegment
import Hilbert16.Flows.ODEDependence
import Hilbert16.TerminalModels.AnalyticKernels
import Hilbert16.TerminalModels.ScalarDependence
/-!
# Ordinary kernel along a logarithmic clock segment

On a proposed passage the normalized nozero field is `z_s = b f(X(s), z)`,
where the pure-time profile moves with the affine logarithmic clock
`X_j(s) = c_j exp(r_j ((1 - s) u + s v))`. The coefficient `b`, the profile
coefficients and the two endpoint logarithms are independent arguments.
At `b = 0` every constant state is a solution, including the equal-endpoint
clock `u = v`. Analytic dependence supplies an ordinary extension on a ball
about that reference point.
Source: 10-terminal.tex:160–173,190–195.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Set Metric Filter
open scoped Topology

variable {r : ℕ}

/-- Profile coefficients occupy the first block of a passage parameter. -/
def passageCoeff (p : Space (r + 3)) : Space r :=
  fun j => p j.castSucc.castSucc.castSucc

/-- The normalized coefficient `b` follows the profile coefficients. -/
def passageSlope (p : Space (r + 3)) : ℝ :=
  p (Fin.last r).castSucc.castSucc

/-- The proposed initial logarithm follows the coefficient `b`. -/
def passageStart (p : Space (r + 3)) : ℝ :=
  p (Fin.last (r + 1)).castSucc

/-- The proposed final logarithm is the last parameter coordinate. -/
def passageFinish (p : Space (r + 3)) : ℝ :=
  p (Fin.last (r + 2))

@[simp] theorem passageCoeff_snoc (c : Space r) (b u v : ℝ) (j : Fin r) :
    passageCoeff (Fin.snoc (Fin.snoc (Fin.snoc c b) u) v) j = c j := by
  simp [passageCoeff, Fin.snoc_castSucc]

@[simp] theorem passageSlope_snoc (c : Space r) (b u v : ℝ) :
    passageSlope (Fin.snoc (Fin.snoc (Fin.snoc c b) u) v) = b := by
  simp [passageSlope, Fin.snoc_castSucc, Fin.snoc_last]

@[simp] theorem passageStart_snoc (c : Space r) (b u v : ℝ) :
    passageStart (Fin.snoc (Fin.snoc (Fin.snoc c b) u) v) = u := by
  simp [passageStart, Fin.snoc_castSucc, Fin.snoc_last]

@[simp] theorem passageFinish_snoc (c : Space r) (b u v : ℝ) :
    passageFinish (Fin.snoc (Fin.snoc (Fin.snoc c b) u) v) = v := by
  simp [passageFinish, Fin.snoc_last]

/-- Pure-time profile transported by the affine logarithmic clock. -/
def logSegmentProfile (exponent : Fin r → ℝ) (c : Space r) (u v s : ℝ) : Space r :=
  fun j => c j * Real.exp (exponent j * logSegment u v s)

theorem logSegmentProfile_equal_ends (exponent : Fin r → ℝ) (c : Space r) (u s : ℝ) :
    logSegmentProfile exponent c u u s =
      fun j => c j * Real.exp (exponent j * u) := by
  funext j
  have hseg : logSegment u u s = u := by
    simp [logSegment]
    ring
  simp [logSegmentProfile, hseg]

/-- The moving profile and the current state, read from a passage parameter. -/
def logPassageRead (exponent : Fin r → ℝ)
    (x : Space (r + 3) × ℝ × Space 1) : Space r × ℝ :=
  (logSegmentProfile exponent (passageCoeff x.1) (passageStart x.1) (passageFinish x.1) x.2.1,
    x.2.2 0)

theorem logPassageRead_analytic (exponent : Fin r → ℝ)
    (x : Space (r + 3) × ℝ × Space 1) :
    AnalyticAt ℝ (logPassageRead exponent) x := by
  apply AnalyticAt.prod
  · apply AnalyticAt.pi
    intro j
    have hc : AnalyticAt ℝ (fun y => passageCoeff y.1 j) x :=
      ((ContinuousLinearMap.proj (j.castSucc.castSucc.castSucc) :
        Space (r + 3) →L[ℝ] ℝ).analyticAt x.1).comp analyticAt_fst
    have hu : AnalyticAt ℝ (fun y => passageStart y.1) x :=
      ((ContinuousLinearMap.proj ((Fin.last (r + 1)).castSucc) :
        Space (r + 3) →L[ℝ] ℝ).analyticAt x.1).comp analyticAt_fst
    have hv : AnalyticAt ℝ (fun y => passageFinish y.1) x :=
      ((ContinuousLinearMap.proj (Fin.last (r + 2)) :
        Space (r + 3) →L[ℝ] ℝ).analyticAt x.1).comp analyticAt_fst
    have hs : AnalyticAt ℝ (fun y => y.2.1) x :=
      analyticAt_fst.comp analyticAt_snd
    have hseg : AnalyticAt ℝ
        (fun y => logSegment (passageStart y.1) (passageFinish y.1) y.2.1) x := by
      have hexpanded : AnalyticAt ℝ
          (fun y => (1 - y.2.1) * passageStart y.1 + y.2.1 * passageFinish y.1) x :=
        ((analyticAt_const.sub hs).mul hu).add (hs.mul hv)
      have heq :
          (fun y : Space (r + 3) × ℝ × Space 1 =>
              (1 - y.2.1) * passageStart y.1 + y.2.1 * passageFinish y.1) =
            fun y : Space (r + 3) × ℝ × Space 1 =>
              logSegment (passageStart y.1) (passageFinish y.1) y.2.1 := by
        ext y
        unfold logSegment
        ring
      exact hexpanded.congr (EventuallyEq.of_eq heq)
    exact hc.mul ((analyticAt_const.mul hseg).rexp')
  · exact analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_snd) 0

/-- The normalized field stays analytic wherever the moving profile meets the
factor's domain. -/
def logPassageDomain (exponent : Fin r → ℝ) (Dg : Set (Space r × ℝ)) :
    Set (Space (r + 3) × ℝ × Space 1) :=
  logPassageRead exponent ⁻¹' Dg

theorem isOpen_logPassageDomain (exponent : Fin r → ℝ) {Dg : Set (Space r × ℝ)}
    (hDg : IsOpen Dg) : IsOpen (logPassageDomain exponent Dg) := by
  have hcont : Continuous (logPassageRead exponent) :=
    continuous_iff_continuousAt.mpr fun x => (logPassageRead_analytic exponent x).continuousAt
  exact hDg.preimage hcont

def logPassageField (exponent : Fin r → ℝ) (g : Space r × ℝ → ℝ)
    (x : Space (r + 3) × ℝ × Space 1) : Space 1 :=
  fun _ => passageSlope x.1 * g (logPassageRead exponent x)

theorem logPassageField_analytic (exponent : Fin r → ℝ) (g : Space r × ℝ → ℝ)
    {Dg : Set (Space r × ℝ)} (hg : AnalyticOnNhd ℝ g Dg)
    {x : Space (r + 3) × ℝ × Space 1} (hx : x ∈ logPassageDomain exponent Dg) :
    AnalyticAt ℝ (logPassageField exponent g) x := by
  apply AnalyticAt.pi
  intro _
  have hb : AnalyticAt ℝ (fun y => passageSlope y.1) x :=
    ((ContinuousLinearMap.proj ((Fin.last r).castSucc.castSucc) :
      Space (r + 3) →L[ℝ] ℝ).analyticAt x.1).comp analyticAt_fst
  exact hb.mul (AnalyticAt.comp (g := g) (f := logPassageRead exponent) (x := x)
    (hg _ hx) (logPassageRead_analytic exponent x))

/-- A vanishing coefficient makes the constant state a solution for every
clock segment. Equal endpoint logarithms are the reference point, and the
transfer extends analytically through a ball of nearby coefficients, endpoint
logarithms and initial states. -/
theorem exists_log_segment_ordinary_kernel
    (exponent : Fin r → ℝ) (g : Space r × ℝ → ℝ)
    (Dg : Set (Space r × ℝ)) (hDg : IsOpen Dg)
    (hg : AnalyticOnNhd ℝ g Dg)
    (c₀ : Space r) (u₀ z₀ : ℝ)
    (hbase : (fun j => c₀ j * Real.exp (exponent j * u₀), z₀) ∈ Dg) :
    ∃ (center : Space (r + 4)) (ρ : ℝ) (_hρ : 0 < ρ)
      (K : ScalarKernel (r + 4)) (E : OrdinaryKernelExtension K),
      center = Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc c₀ (0 : ℝ)) u₀) u₀) z₀ ∧
      K.domain = ball center ρ ∧
      closedBall center ρ ⊆ E.domain ∧
      K.kind = KernelKind.ordinary ∧
      K.role = (fun j => if j = Fin.last (r + 3) then ArgumentRole.inputState
        else ArgumentRole.fieldParameter) ∧
      K.input = (fun x => x (Fin.last (r + 3))) ∧
      K.field = (fun x =>
        passageSlope (Fin.init x.1) *
          g (logSegmentProfile exponent
            (passageCoeff (Fin.init x.1))
            (passageStart (Fin.init x.1))
            (passageFinish (Fin.init x.1))
            x.2.1,
            x.2.2)) := by
  let a := r + 3
  let D := logPassageDomain (r := r) exponent Dg
  have hD : IsOpen D := isOpen_logPassageDomain exponent hDg
  let f := logPassageField (r := r) exponent g
  have hf : AnalyticOnNhd ℝ f D := fun x hx => logPassageField_analytic exponent g hg hx
  let p₀ : Space a := Fin.snoc (Fin.snoc (Fin.snoc c₀ (0 : ℝ)) u₀) u₀
  let z : ℝ → ℝ := fun _ => z₀
  have hroom : ∀ t ∈ Icc (0 : ℝ) 1, (p₀, t, fun _ : Fin 1 => z t) ∈ D := by
    intro t _ht
    change logPassageRead exponent (p₀, t, fun _ : Fin 1 => z t) ∈ Dg
    have hprof : logSegmentProfile exponent (passageCoeff p₀) (passageStart p₀)
        (passageFinish p₀) t = fun j => c₀ j * Real.exp (exponent j * u₀) := by
      have hc : passageCoeff p₀ = c₀ := by
        funext j
        simp [p₀, passageCoeff_snoc]
      have hu : passageStart p₀ = u₀ := by
        simp [p₀, passageStart_snoc]
      have hv : passageFinish p₀ = u₀ := by
        simp [p₀, passageFinish_snoc]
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
      have hb : passageSlope p₀ = 0 := by
        simp [p₀, passageSlope_snoc]
      simp [f, logPassageField, hb]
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
    unfold K AnalyticScalarFlow.kernelOnBall F f logPassageField scalarState logPassageRead
    rfl

#print axioms logPassageRead_analytic
#print axioms exists_log_segment_ordinary_kernel

end Hilbert16.BoxKernels
