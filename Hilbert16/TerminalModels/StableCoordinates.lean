import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.RealFactorCharts
import Hilbert16.TerminalModels.ScalarEndpointDependence
import Hilbert16.TerminalModels.StableRealField
/-! # Independent damping, ordinary parameters and input-state coordinates -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set

def stableLayout (p : ℕ) : Space (p + 1 + 1) ≃L[ℝ] StableArguments p :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => (Fin.init x 0, x (Fin.last (p + 1)), Fin.tail (Fin.init x))
    invFun := fun x => Fin.snoc (Fin.cons x.1 x.2.2) x.2.1
    left_inv := by
      intro x
      change Fin.snoc (Fin.cons (Fin.init x 0) (Fin.tail (Fin.init x))) (x (Fin.last (p + 1))) = x
      ext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp
      · rw [Fin.snoc_castSucc]
        refine Fin.cases ?_ (fun k => ?_) i <;> simp [Fin.init, Fin.tail]
    right_inv := by
      rintro ⟨q, v, η⟩
      simp
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def stableInputDomain (S : StableSpec) : Set (Space (S.ordinaryDimension + 1 + 1)) :=
  {x | stableThreshold S < (stableLayout S.ordinaryDimension x).1 ∧
    |(stableLayout S.ordinaryDimension x).2.1| < S.stateRadius / 4 ∧
    ‖(stableLayout S.ordinaryDimension x).2.2 - S.parameterCenter‖ < S.parameterRadius / 2}

theorem stableInputDomain_open (S : StableSpec) : IsOpen (stableInputDomain S) := by
  have h := (stableLayout S.ordinaryDimension).continuous
  exact (isOpen_lt continuous_const h.fst).inter
    ((isOpen_lt h.snd.fst.abs continuous_const).inter
      (isOpen_lt (h.snd.snd.sub continuous_const).norm continuous_const))

def stableJointArgument (S : StableSpec)
    (w : Space (S.ordinaryDimension + 1) × ℝ × Space 1) : Space (2 + S.ordinaryDimension) :=
  stableSlowArgument (Fin.tail w.1) w.2.1 (w.2.2 0)

theorem analyticAt_stableJointArgument (S : StableSpec)
    (w : Space (S.ordinaryDimension + 1) × ℝ × Space 1) :
    AnalyticAt ℝ (stableJointArgument S) w := by
  apply AnalyticAt.pi
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · fin_cases i
    · exact analyticAt_fst.comp analyticAt_snd
    · exact analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_snd) 0
  · simp only [stableJointArgument, stableSlowArgument, Fin.append_right, Fin.tail]
    exact ((ContinuousLinearMap.proj i.succ : Space (S.ordinaryDimension + 1) →L[ℝ] ℝ).analyticAt
      w.1).comp analyticAt_fst

def stableVectorDomain (S : StableSpec) : Set (Space (S.ordinaryDimension + 1) × ℝ × Space 1) :=
  {w | complexify (stableJointArgument S w) ∈ S.field.domain ∧ |w.2.2 0| < S.stateRadius}

theorem stableVectorDomain_open (S : StableSpec) : IsOpen (stableVectorDomain S) := by
  have harg : Continuous (stableJointArgument S) := continuous_iff_continuousAt.mpr
    (fun w => (analyticAt_stableJointArgument S w).continuousAt)
  have hc : Continuous (fun w => complexify (stableJointArgument S w)) :=
    (complexifyLinear (2 + S.ordinaryDimension)).continuous.comp harg
  have hv : Continuous (fun w : Space (S.ordinaryDimension + 1) × ℝ × Space 1 => |w.2.2 0|) := by
    fun_prop
  exact (S.field.domain_open.preimage hc).inter (isOpen_lt hv continuous_const)

def stableVectorField (S : StableSpec)
    (w : Space (S.ordinaryDimension + 1) × ℝ × Space 1) : Space 1 :=
  fun _ => -w.1 0 * w.2.2 0 + S.field.realValue (stableJointArgument S w)

theorem analyticOnNhd_stableVectorField (S : StableSpec) :
    AnalyticOnNhd ℝ (stableVectorField S) (stableVectorDomain S) := by
  intro w hw
  have hq : AnalyticAt ℝ (fun u : Space (S.ordinaryDimension + 1) × ℝ × Space 1 => u.1 0) w :=
    ((ContinuousLinearMap.proj 0 : Space (S.ordinaryDimension + 1) →L[ℝ] ℝ).analyticAt w.1).comp
      analyticAt_fst
  have hv : AnalyticAt ℝ (fun u : Space (S.ordinaryDimension + 1) × ℝ × Space 1 => u.2.2 0) w :=
    analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_snd) 0
  have hg : AnalyticAt ℝ (fun u => S.field.realValue (stableJointArgument S u)) w :=
    (bounded_field_real_analytic S.field _ hw.1).comp (analyticAt_stableJointArgument S w)
  exact AnalyticAt.pi fun _ => (hq.neg.mul hv).add hg

#print axioms stableLayout
#print axioms stableInputDomain_open
#print axioms stableVectorDomain_open
#print axioms analyticOnNhd_stableVectorField

end Hilbert16.TerminalModels
