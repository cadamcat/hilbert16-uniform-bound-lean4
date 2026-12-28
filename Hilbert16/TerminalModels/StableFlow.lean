import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.AnalyticKernels
import Hilbert16.TerminalModels.ScalarDependence
import Hilbert16.TerminalModels.ScalarEndpointDependence
import Hilbert16.TerminalModels.StableCoordinates
import Hilbert16.TerminalModels.StableRealField
/-! # One actual analytic stable family on the full independent damping ray -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set

theorem stable_full_solution_exists (S : StableSpec)
    (x : Space (S.ordinaryDimension + 1 + 1)) (hx : x ∈ stableInputDomain S) :
    ∃ v : ℝ → ℝ, v 0 = x (Fin.last (S.ordinaryDimension + 1)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        (Fin.init x, t, fun _ => v t) ∈ stableVectorDomain S ∧
        HasDerivAt v (stableVectorField S (Fin.init x, t, fun _ => v t) 0) t ∧
        |v t| ≤ S.stateRadius / 4 := by
  change stableThreshold S < Fin.init x 0 ∧
    |x (Fin.last (S.ordinaryDimension + 1))| < S.stateRadius / 4 ∧
    ‖Fin.tail (Fin.init x) - S.parameterCenter‖ < S.parameterRadius / 2 at hx
  have hη : ‖Fin.tail (Fin.init x) - S.parameterCenter‖ < S.parameterRadius := by
    linarith only [hx.2.2, S.parameterRadius_positive]
  obtain ⟨v, hv₀, hv, hbound⟩ := exists_stable_source_solution S (Fin.tail (Fin.init x)) hη
    (Fin.init x 0) (x (Fin.last (S.ordinaryDimension + 1))) hx.1 hx.2.1.le
  refine ⟨v, hv₀, ?_⟩
  intro t ht
  have hb := hbound t ht
  have hstate : |v t| < S.stateRadius := by linarith only [hb, S.stateRadius_positive]
  refine ⟨⟨?_, hstate⟩, ?_, hb⟩
  · exact stableSlowArgument_room S _ hη t (v t) ht hstate
  · exact hv t ht

def stableSolution (S : StableSpec) (x : Space (S.ordinaryDimension + 1 + 1)) : ℝ → ℝ := by
  classical
  exact if hx : x ∈ stableInputDomain S then Classical.choose (stable_full_solution_exists S x hx)
    else fun _ => 0

theorem stableSolution_spec (S : StableSpec) (x : Space (S.ordinaryDimension + 1 + 1))
    (hx : x ∈ stableInputDomain S) :
    stableSolution S x 0 = x (Fin.last (S.ordinaryDimension + 1)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        (Fin.init x, t, fun _ => stableSolution S x t) ∈ stableVectorDomain S ∧
        HasDerivAt (stableSolution S x)
          (stableVectorField S (Fin.init x, t, fun _ => stableSolution S x t) 0) t ∧
        |stableSolution S x t| ≤ S.stateRadius / 4 := by
  simp only [stableSolution, dif_pos hx]
  exact Classical.choose_spec (stable_full_solution_exists S x hx)

/-- Analytic dependence applies to the same globally selected stable family,
whose actual existence and state room have already been constructed for
every damping parameter in the admitted ray. Source: 07-regular.tex:119–129. -/
theorem analyticOnNhd_stableEndpoint (S : StableSpec) :
    AnalyticOnNhd ℝ (fun x => stableSolution S x 1) (stableInputDomain S) :=
  analytic_scalar_endpoint_of_solutions (S.ordinaryDimension + 1)
    (stableVectorDomain S) (stableVectorDomain_open S) (stableVectorField S)
    (analyticOnNhd_stableVectorField S) (stableInputDomain S) (stableInputDomain_open S)
    (stableSolution S) (fun x hx => (stableSolution_spec S x hx).1)
    (fun x hx t ht => ((stableSolution_spec S x hx).2 t ht).1)
    (fun x hx t ht => ((stableSolution_spec S x hx).2 t ht).2.1)

def stableAnalyticFlow (S : StableSpec) : AnalyticScalarFlow (S.ordinaryDimension + 1 + 1) where
  domain := stableInputDomain S
  domain_open := stableInputDomain_open S
  stateDomain := scalarState (S.ordinaryDimension + 1) ⁻¹' stableVectorDomain S
  stateDomain_open := (stableVectorDomain_open S).preimage
    (continuous_iff_continuousAt.mpr (fun x => (scalarState_analytic x).continuousAt))
  field := fun x => stableVectorField S (scalarState (S.ordinaryDimension + 1) x) 0
  field_analytic := by
    intro x hx
    exact analyticAt_pi_iff.mp
      ((analyticOnNhd_stableVectorField S _ hx).comp (scalarState_analytic x)) 0
  input := fun x => x (Fin.last (S.ordinaryDimension + 1))
  input_analytic :=
    (ContinuousLinearMap.proj (Fin.last (S.ordinaryDimension + 1)) :
      Space (S.ordinaryDimension + 1 + 1) →L[ℝ] ℝ).analyticOnNhd _
  solution := stableSolution S
  initial := fun x hx => (stableSolution_spec S x hx).1
  room := fun x hx t ht => ((stableSolution_spec S x hx).2 t ht).1
  derivative := fun x hx t ht => ((stableSolution_spec S x hx).2 t ht).2.1
  endpoint_analytic := analyticOnNhd_stableEndpoint S

#print axioms stable_full_solution_exists
#print axioms stableSolution_spec
#print axioms analyticOnNhd_stableEndpoint
#print axioms stableAnalyticFlow

end Hilbert16.TerminalModels
