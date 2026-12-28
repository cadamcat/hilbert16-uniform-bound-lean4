import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedBroadRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowHolomorphic
import Hilbert16.TerminalModels.RealFactorCharts
import Hilbert16.TerminalModels.StableRealField
/-! # Initial fast-time fields on the original mixed domain -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

abbrev MixedDampedFastPoint (S : MixedSpec) :=
  (ℝ × Space (mixedDampedParameterCount S)) × ℝ × ℝ

def mixedDampedFastArgument (S : MixedSpec) (D : ℝ) (w : MixedDampedFastPoint S) :
    Space (2 + mixedDampedParameterCount S) :=
  stableSlowArgument w.1.2 (D * w.1.1 * w.2.1) w.2.2

def mixedDampedFastDomain (S : MixedSpec) (D : ℝ) : Set (MixedDampedFastPoint S) :=
  {w | complexify (mixedDampedFastArgument S D w) ∈ mixedDampedSlowDomain S}

def mixedDampedFastField (S : MixedSpec) (D : ℝ) (w : MixedDampedFastPoint S) : ℝ :=
  -D * w.2.2 + D * w.1.1 *
    (mixedDampedSlowForcing S (complexify (mixedDampedFastArgument S D w))).re

theorem mixedDampedFastArgument_analytic (S : MixedSpec) (D : ℝ)
    (w : MixedDampedFastPoint S) : AnalyticAt ℝ (mixedDampedFastArgument S D) w := by
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j
    · change AnalyticAt ℝ (fun u : MixedDampedFastPoint S => D * u.1.1 * u.2.1) w
      exact (analyticAt_const.mul (analyticAt_fst.comp analyticAt_fst)).mul
        (analyticAt_fst.comp analyticAt_snd)
    · change AnalyticAt ℝ (fun u : MixedDampedFastPoint S => u.2.2) w
      exact analyticAt_snd.comp analyticAt_snd
  · simp only [mixedDampedFastArgument, stableSlowArgument, Fin.append_right]
    change AnalyticAt ℝ (fun u : MixedDampedFastPoint S => u.1.2 j) w
    exact ((ContinuousLinearMap.proj j : Space (mixedDampedParameterCount S) →L[ℝ] ℝ).analyticAt _).comp
      (analyticAt_snd.comp analyticAt_fst)

theorem mixedDampedFastDomain_open (S : MixedSpec) (D : ℝ) :
    IsOpen (mixedDampedFastDomain S D) :=
  (mixedDampedSlowDomain_open S).preimage (continuous_iff_continuousAt.mpr fun w =>
    (((complexifyLinear _).analyticAt _).comp (mixedDampedFastArgument_analytic S D w)).continuousAt)

theorem mixedDampedFastField_analytic (S : MixedSpec) (D : ℝ) :
    AnalyticOnNhd ℝ (mixedDampedFastField S D) (mixedDampedFastDomain S D) := by
  intro w hw
  have hg : AnalyticAt ℝ (mixedDampedSlowForcing S)
      (complexify (mixedDampedFastArgument S D w)) :=
    (mixedDampedSlowForcing_analytic S _ hw).restrictScalars (𝕜 := ℝ)
  have ha := ((complexifyLinear _).analyticAt _).comp (mixedDampedFastArgument_analytic S D w)
  have hcomp := hg.comp (f := fun u : MixedDampedFastPoint S =>
    complexify (mixedDampedFastArgument S D u)) ha
  have hreal := (Complex.reCLM.analyticAt _).comp hcomp
  exact (analyticAt_const.mul (analyticAt_snd.comp analyticAt_snd)).add
    ((analyticAt_const.mul (analyticAt_fst.comp analyticAt_fst)).mul hreal)

/-- At inverse damping zero the entire contracted reference state stays
inside the original analytic box, regardless of the new source radius.
Source: 08-mixed.tex:3–39; 10-terminal.tex:973–1029,1085–1105. -/
theorem mixedDampedFastDomain_reference (S : MixedSpec) (hdamp : S.damped = true)
    (D : ℝ) (hD : 0 ≤ D) (L : ℝ) (hL : 0 ≤ L)
    (e : Space S.left.count) (d : Space S.right.count) (η : Space S.ordinaryDimension)
    (v : ℝ) (hv : |v| < S.stateRadius) (he : ‖e‖ < S.profileRadius)
    (hd : ‖d‖ < S.profileRadius) (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((0, mixedDampedParameter S L e d η), t, v * Real.exp (-D * t)) ∈ mixedDampedFastDomain S D := by
  have hz : |v * Real.exp (-D * t)| < S.stateRadius := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg v)
      (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))).trans_lt hv
  change complexify (stableSlowArgument (mixedDampedParameter S L e d η)
    (D * 0 * t) (v * Real.exp (-D * t))) ∈ mixedDampedSlowDomain S
  simp only [mul_zero, zero_mul]
  exact mixed_damped_broad_room S hdamp L hL e d η he hd hη 0 _
    (by constructor <;> norm_num) hz

end Hilbert16.RawPackets
