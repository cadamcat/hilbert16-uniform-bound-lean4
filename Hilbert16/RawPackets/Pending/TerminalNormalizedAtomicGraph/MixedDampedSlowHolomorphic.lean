import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowCoordinates
/-! # The bounded holomorphic forcing at finite mixed length -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

def mixedDampedSlowDomain (S : MixedSpec) : Set (ComplexSpace (2 + mixedDampedParameterCount S)) :=
  mixedDampedSourceArgument Complex.exp S ⁻¹' S.field.domain

def mixedDampedSlowForcing (S : MixedSpec) (x : ComplexSpace (2 + mixedDampedParameterCount S)) : ℂ :=
  mixedDampedLength S x * S.field.value (mixedDampedSourceArgument Complex.exp S x)

theorem mixedDampedSourceArgument_analytic (S : MixedSpec) (x : ComplexSpace (2 + mixedDampedParameterCount S)) :
    AnalyticAt ℂ (mixedDampedSourceArgument Complex.exp S) x := by
  have hp (j : Fin (2 + mixedDampedParameterCount S)) : AnalyticAt ℂ
      (fun y : ComplexSpace (2 + mixedDampedParameterCount S) => y j) x :=
    (ContinuousLinearMap.proj j : ComplexSpace (2 + mixedDampedParameterCount S) →L[ℂ] ℂ).analyticAt x
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [mixedDampedSourceArgument, Fin.append_left, mixedDampedLeft, mixedDampedLength, mixedDampedTime]
        exact (hp _).mul (((analyticAt_const.mul (hp _)).mul (hp _)).cexp')
      · simp only [mixedDampedSourceArgument, Fin.append_left, Fin.append_right, mixedDampedRight, mixedDampedLength, mixedDampedTime]
        exact (hp _).mul (((analyticAt_const.mul (hp _)).mul (analyticAt_const.sub (hp _))).cexp')
    · simpa only [mixedDampedSourceArgument, Fin.append_left, Fin.append_right, mixedDampedState] using hp ((1 : Fin 2).castAdd (mixedDampedParameterCount S))
  · simpa only [mixedDampedSourceArgument, Fin.append_right, mixedDampedOrdinary] using hp (((j.natAdd (S.left.count + S.right.count)).natAdd 1).natAdd 2)

theorem mixedDampedSlowDomain_open (S : MixedSpec) : IsOpen (mixedDampedSlowDomain S) :=
  S.field.domain_open.preimage (continuous_iff_continuousAt.mpr fun x => (mixedDampedSourceArgument_analytic S x).continuousAt)

theorem mixedDampedSlowForcing_analytic (S : MixedSpec) :
    AnalyticOnNhd ℂ (mixedDampedSlowForcing S) (mixedDampedSlowDomain S) := by
  intro x hx
  exact ((ContinuousLinearMap.proj _ : ComplexSpace (2 + mixedDampedParameterCount S) →L[ℂ] ℂ).analyticAt x).mul
    ((S.field.analytic _ hx).comp (mixedDampedSourceArgument_analytic S x))

theorem mixedDampedSourceArgument_complexify (S : MixedSpec) (x : Space (2 + mixedDampedParameterCount S)) :
    mixedDampedSourceArgument Complex.exp S (complexify x) =
      complexify (mixedDampedSourceArgument Real.exp S x) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp [mixedDampedSourceArgument, mixedDampedLength, mixedDampedLeft, mixedDampedRight,
          mixedDampedTime, complexify, Complex.ofReal_exp]
    · simp [mixedDampedSourceArgument, mixedDampedState, complexify]
  · simp [mixedDampedSourceArgument, mixedDampedOrdinary, complexify]

theorem mixedDampedSlowForcing_real (S : MixedSpec) (x : Space (2 + mixedDampedParameterCount S))
    (hx : complexify x ∈ mixedDampedSlowDomain S) :
    mixedDampedSlowForcing S (complexify x) =
      (mixedDampedLength S x * S.field.realValue (mixedDampedSourceArgument Real.exp S x) : ℝ) := by
  have hmem : complexify (mixedDampedSourceArgument Real.exp S x) ∈ S.field.domain := by
    rw [← mixedDampedSourceArgument_complexify]
    exact hx
  have hfield : S.field.value (complexify (mixedDampedSourceArgument Real.exp S x)) =
      (S.field.realValue (mixedDampedSourceArgument Real.exp S x) : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using! S.field.real_values _ hmem
  rw [mixedDampedSlowForcing, mixedDampedSourceArgument_complexify, hfield]
  simp only [mixedDampedLength, complexify, Complex.ofReal_mul]

end Hilbert16.RawPackets
