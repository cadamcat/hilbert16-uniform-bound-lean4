import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.ExplicitGraph
import Hilbert16.BoxKernels.FieldPackingAnalytic
import Hilbert16.BoxKernels.LogPassage
import Hilbert16.BoxKernels.LogSegment
import Hilbert16.BoxKernels.PowerOrdinary
import Hilbert16.BoxKernels.ScaledArgumentAnalytic
/-!
# Letter graph of an equal-end clock-power kernel

Coefficients and the amplitude are a field parameter. The four endpoint
coordinates carry the two clocks and the two chart states. On positive
clocks the branch packs the kernel argument: the coefficients, the
amplitude, the two endpoint logarithms, and the initial chart state.
The base is the preimage of one ball about an equal-end center, so every
point of the graph is an admitted argument of that ordinary kernel.
Source: 10-terminal.tex:180–195.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric Filter
open scoped Topology

variable {r : ℕ}

/-- Joint dimension of the coefficient-amplitude parameter and four endpoints. -/
abbrev powerLetterDim (r : ℕ) := (r + 1) + 4

/-- Dimension of a clock-power passage argument. -/
abbrev powerKernelDim (r : ℕ) := r + 4

/-- Profile coefficients in the parameter block. -/
def powerLetterCoeff (x : Space (powerLetterDim r)) : Space r :=
  fun j => x (Fin.castAdd 4 j.castSucc)

/-- Amplitude in the parameter block. -/
def powerLetterAmplitude (x : Space (powerLetterDim r)) : ℝ :=
  x (Fin.castAdd 4 (Fin.last r))

/-- Endpoint block: two clocks and two chart states. -/
def powerLetterEndpoint (x : Space (powerLetterDim r)) : Space 4 :=
  fun i => x (Fin.natAdd (r + 1) i)

theorem powerLetterCoeff_append (c : Space r) (b : ℝ) (e : Space 4) :
    powerLetterCoeff (Fin.append (Fin.snoc c b) e) = c := by
  funext j
  unfold powerLetterCoeff
  rw [Fin.append_left, Fin.snoc_castSucc]

theorem powerLetterAmplitude_append (c : Space r) (b : ℝ) (e : Space 4) :
    powerLetterAmplitude (Fin.append (Fin.snoc c b) e) = b := by
  unfold powerLetterAmplitude
  rw [Fin.append_left, Fin.snoc_last]

theorem powerLetterEndpoint_append (θ : Space (r + 1)) (e : Space 4) :
    powerLetterEndpoint (Fin.append θ e) = e := by
  funext i
  unfold powerLetterEndpoint
  rw [Fin.append_right]

/-- Positive endpoint clocks. -/
def powerLetterClockSet : Set (Space (powerLetterDim r)) :=
  {x | 0 < powerLetterEndpoint x 0 ∧ 0 < powerLetterEndpoint x 2}

theorem powerLetterClockSet_open :
    IsOpen (powerLetterClockSet : Set (Space (powerLetterDim r))) := by
  have h0 : Continuous (fun x : Space (powerLetterDim r) => powerLetterEndpoint x 0) := by
    unfold powerLetterEndpoint
    exact continuous_apply (Fin.natAdd (r + 1) (0 : Fin 4))
  have h2 : Continuous (fun x : Space (powerLetterDim r) => powerLetterEndpoint x 2) := by
    unfold powerLetterEndpoint
    exact continuous_apply (Fin.natAdd (r + 1) (2 : Fin 4))
  have hEq : powerLetterClockSet =
      (fun x : Space (powerLetterDim r) => powerLetterEndpoint x 0) ⁻¹' Ioi 0 ∩
        (fun x : Space (powerLetterDim r) => powerLetterEndpoint x 2) ⁻¹' Ioi 0 := by
    ext x
    simp [powerLetterClockSet]
  rw [hEq]
  exact (isOpen_Ioi.preimage h0).inter (isOpen_Ioi.preimage h2)

/-- Clock-power kernel argument packed from the parameter and the endpoints. -/
def powerKernelArgument (x : Space (powerLetterDim r)) : Space (powerKernelDim r) :=
  Fin.snoc
    (Fin.snoc
      (Fin.snoc
        (Fin.snoc (powerLetterCoeff x) (powerLetterAmplitude x))
        (Real.log (powerLetterEndpoint x 0)))
      (Real.log (powerLetterEndpoint x 2)))
    (powerLetterEndpoint x 1)

theorem powerKernelArgument_append (c : Space r) (b : ℝ) (e : Space 4) :
    powerKernelArgument (Fin.append (Fin.snoc c b) e) =
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc c b) (Real.log (e 0))) (Real.log (e 2))) (e 1) := by
  unfold powerKernelArgument
  rw [powerLetterCoeff_append, powerLetterAmplitude_append, powerLetterEndpoint_append]

/-- The packed argument is analytic on every pair of positive endpoint clocks. -/
theorem powerKernelArgument_analytic :
    AnalyticOnNhd ℝ (powerKernelArgument (r := r)) (powerLetterClockSet (r := r)) := by
  intro x hx
  have hc : AnalyticAt ℝ (powerLetterCoeff (r := r)) x := by
    unfold powerLetterCoeff
    refine AnalyticAt.pi ?_
    intro j
    exact (ContinuousLinearMap.proj (Fin.castAdd 4 j.castSucc) :
      Space (powerLetterDim r) →L[ℝ] ℝ).analyticAt x
  have hb : AnalyticAt ℝ (powerLetterAmplitude (r := r)) x := by
    unfold powerLetterAmplitude
    exact (ContinuousLinearMap.proj (Fin.castAdd 4 (Fin.last r)) :
      Space (powerLetterDim r) →L[ℝ] ℝ).analyticAt x
  have h0 : AnalyticAt ℝ (fun y => powerLetterEndpoint (r := r) y 0) x := by
    unfold powerLetterEndpoint
    exact (ContinuousLinearMap.proj (Fin.natAdd (r + 1) (0 : Fin 4)) :
      Space (powerLetterDim r) →L[ℝ] ℝ).analyticAt x
  have h1 : AnalyticAt ℝ (fun y => powerLetterEndpoint (r := r) y 1) x := by
    unfold powerLetterEndpoint
    exact (ContinuousLinearMap.proj (Fin.natAdd (r + 1) (1 : Fin 4)) :
      Space (powerLetterDim r) →L[ℝ] ℝ).analyticAt x
  have h2 : AnalyticAt ℝ (fun y => powerLetterEndpoint (r := r) y 2) x := by
    unfold powerLetterEndpoint
    exact (ContinuousLinearMap.proj (Fin.natAdd (r + 1) (2 : Fin 4)) :
      Space (powerLetterDim r) →L[ℝ] ℝ).analyticAt x
  have hlog0 :=
    positive_clock_log_analytic (fun y => powerLetterEndpoint (r := r) y 0) h0 hx.1
  have hlog2 :=
    positive_clock_log_analytic (fun y => powerLetterEndpoint (r := r) y 2) h2 hx.2
  have hcb : AnalyticAt ℝ
      (fun y => (Fin.snoc (powerLetterCoeff y) (powerLetterAmplitude y) : Space (r + 1))) x := by
    have hraw := (snocSpace_analytic (m := r)
      (powerLetterCoeff x, powerLetterAmplitude x)).comp_of_eq (hc.prod hb) rfl
    rw [Function.comp_def] at hraw
    exact hraw
  have hu : AnalyticAt ℝ
      (fun y =>
        (Fin.snoc (Fin.snoc (powerLetterCoeff y) (powerLetterAmplitude y))
          (Real.log (powerLetterEndpoint y 0)) : Space (r + 2))) x := by
    have hraw := (snocSpace_analytic (m := r + 1)
      ((Fin.snoc (powerLetterCoeff x) (powerLetterAmplitude x) : Space (r + 1)),
        Real.log (powerLetterEndpoint x 0))).comp_of_eq (hcb.prod hlog0) rfl
    rw [Function.comp_def] at hraw
    exact hraw
  have hv : AnalyticAt ℝ
      (fun y =>
        (Fin.snoc
          (Fin.snoc (Fin.snoc (powerLetterCoeff y) (powerLetterAmplitude y))
            (Real.log (powerLetterEndpoint y 0)))
          (Real.log (powerLetterEndpoint y 2)) : Space (r + 3))) x := by
    have hraw := (snocSpace_analytic (m := r + 2)
      ((Fin.snoc (Fin.snoc (powerLetterCoeff x) (powerLetterAmplitude x))
          (Real.log (powerLetterEndpoint x 0)) : Space (r + 2)),
        Real.log (powerLetterEndpoint x 2))).comp_of_eq (hu.prod hlog2) rfl
    rw [Function.comp_def] at hraw
    exact hraw
  have hz : AnalyticAt ℝ (powerKernelArgument (r := r)) x := by
    have hraw := (snocSpace_analytic (m := r + 3)
      ((Fin.snoc
          (Fin.snoc (Fin.snoc (powerLetterCoeff x) (powerLetterAmplitude x))
            (Real.log (powerLetterEndpoint x 0)))
          (Real.log (powerLetterEndpoint x 2)) : Space (r + 3)),
        powerLetterEndpoint x 1)).comp_of_eq (hv.prod h1) rfl
    rw [Function.comp_def] at hraw
    unfold powerKernelArgument
    exact hraw
  exact hz

/-- Parameter-endpoint pairs whose packed argument lies in one kernel ball. -/
def powerLetterBase (center : Space (powerKernelDim r)) (ρ : ℝ) :
    Set (Space (powerLetterDim r)) :=
  {x | x ∈ powerLetterClockSet ∧ powerKernelArgument x ∈ ball center ρ}

theorem powerLetterBase_open (center : Space (powerKernelDim r)) (ρ : ℝ) :
    IsOpen (powerLetterBase center ρ) := by
  have hEq : powerLetterBase center ρ =
      powerLetterClockSet ∩ powerKernelArgument ⁻¹' ball center ρ := by
    ext x
    simp [powerLetterBase, mem_inter_iff, mem_preimage]
  rw [hEq]
  exact powerKernelArgument_analytic.continuousOn.isOpen_inter_preimage
    powerLetterClockSet_open isOpen_ball

/-- The equal-end clock-power packing is a regular graph over one kernel ball. -/
def powerEqualEndLetterGraph (center : Space (powerKernelDim r)) (ρ : ℝ) :
    RegularGraph (powerLetterDim r) (powerKernelDim r) :=
  explicitArgumentGraph (powerLetterBase center ρ) (powerLetterBase_open center ρ)
    powerKernelArgument
    ((powerKernelArgument_analytic).mono fun _ hx => hx.1)

/-- An equal-end ordinary kernel determines a letter graph. Every point of the
graph base is an admitted argument of that kernel. -/
theorem exists_power_equal_end_letter_graph
    (lam : ℝ) (exponent : Fin r → ℝ) (g : Space r × ℝ → ℝ)
    (Dg : Set (Space r × ℝ)) (hDg : IsOpen Dg)
    (hg : AnalyticOnNhd ℝ g Dg)
    (c₀ : Space r) (b₀ u₀ z₀ : ℝ)
    (hbase : (fun j => c₀ j * Real.exp (exponent j * u₀), z₀) ∈ Dg) :
    ∃ (center : Space (r + 4)) (ρ : ℝ) (_hρ : 0 < ρ)
      (K : ScalarKernel (r + 4)) (E : OrdinaryKernelExtension K)
      (G : RegularGraph (powerLetterDim r) (powerKernelDim r)),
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
            x.2.2)) ∧
      G = powerEqualEndLetterGraph center ρ ∧
      ∀ x ∈ G.base, G.branch x ∈ K.domain := by
  obtain ⟨center, ρ, hρ, K, E, hcenter, hdom, hclosed, hkind, hrole, hinput, hfield⟩ :=
    exists_power_equal_end_ordinary_kernel lam exponent g Dg hDg hg c₀ b₀ u₀ z₀ hbase
  refine ⟨center, ρ, hρ, K, E, powerEqualEndLetterGraph center ρ, hcenter, hdom, hclosed,
    hkind, hrole, hinput, hfield, rfl, ?_⟩
  intro x hx
  unfold powerEqualEndLetterGraph explicitArgumentGraph at hx
  rw [hdom]
  unfold powerEqualEndLetterGraph explicitArgumentGraph
  exact hx.2

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.powerLetterClockSet_open
#print axioms Hilbert16.BoxKernels.powerKernelArgument_append
#print axioms Hilbert16.BoxKernels.powerKernelArgument_analytic
#print axioms Hilbert16.BoxKernels.powerLetterBase_open
#print axioms Hilbert16.BoxKernels.powerEqualEndLetterGraph
#print axioms Hilbert16.BoxKernels.exists_power_equal_end_letter_graph
