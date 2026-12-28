import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOrderedField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionResidualSource
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.BoundedActionProfiles
import Hilbert16.TerminalModels.BoundedActionStableKernel
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionProfiles
import Hilbert16.TerminalModels.ComplexActionRealField
import Hilbert16.TerminalModels.ComplexActionTime
import Hilbert16.TerminalModels.RealFactorCharts
import Hilbert16.TerminalModels.StableRealField
/-! # Full original action fields on a fixed initial fast segment -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

abbrev AdditiveAActionFastPoint (S : AdditiveASpec) :=
  (ℝ × Space (S.ordinaryDimension + S.slow.count + 2)) × ℝ × ℝ

def additiveAActionFastArgument (S : AdditiveASpec) (A : ℝ)
    (w : AdditiveAActionFastPoint S) : Space (2 + (S.ordinaryDimension + S.slow.count + 2)) :=
  stableSlowArgument w.1.2 (A * w.1.1 * w.2.1) w.2.2

def additiveAActionFastDomain (S : AdditiveASpec) (A : ℝ) : Set (AdditiveAActionFastPoint S) :=
  {w | complexify (additiveAActionFastArgument S A w) ∈
    slowComplexActionDomain (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
      (additiveAActionOrderedField S)}

def additiveAActionFastField (S : AdditiveASpec) (A : ℝ) (w : AdditiveAActionFastPoint S) : ℝ :=
  -A * w.2.2 + A * w.1.1 * (slowComplexActionForcing (additiveAActionReverse S)
    (fun j => (S.slow.exponent j : ℝ)) (additiveAActionOrderedField S)
      (complexify (additiveAActionFastArgument S A w))).re

theorem additiveAActionFastArgument_analytic (S : AdditiveASpec) (A : ℝ)
    (w : AdditiveAActionFastPoint S) : AnalyticAt ℝ (additiveAActionFastArgument S A) w := by
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j
    · change AnalyticAt ℝ (fun u : AdditiveAActionFastPoint S => A * u.1.1 * u.2.1) w
      exact (analyticAt_const.mul (analyticAt_fst.comp analyticAt_fst)).mul
        (analyticAt_fst.comp analyticAt_snd)
    · change AnalyticAt ℝ (fun u : AdditiveAActionFastPoint S => u.2.2) w
      exact analyticAt_snd.comp analyticAt_snd
  · simp only [additiveAActionFastArgument, stableSlowArgument, Fin.append_right]
    change AnalyticAt ℝ (fun u : AdditiveAActionFastPoint S => u.1.2 j) w
    exact ((ContinuousLinearMap.proj j : Space (S.ordinaryDimension + S.slow.count + 2) →L[ℝ] ℝ).analyticAt _).comp (analyticAt_snd.comp analyticAt_fst)

theorem additiveAActionFastDomain_open (S : AdditiveASpec) (A : ℝ) :
    IsOpen (additiveAActionFastDomain S A) := by
  apply (slowComplexActionDomain_open _ _ _).preimage
  exact continuous_iff_continuousAt.mpr fun w =>
    (((complexifyLinear _).analyticAt _).comp (additiveAActionFastArgument_analytic S A w)).continuousAt

theorem additiveAActionFastField_analytic (S : AdditiveASpec) (A : ℝ) :
    AnalyticOnNhd ℝ (additiveAActionFastField S A) (additiveAActionFastDomain S A) := by
  intro w hw
  have hg : AnalyticAt ℝ (slowComplexActionForcing (additiveAActionReverse S)
      (fun j => (S.slow.exponent j : ℝ)) (additiveAActionOrderedField S))
      (complexify (additiveAActionFastArgument S A w)) :=
    (analyticOnNhd_slowComplexActionForcing (additiveAActionReverse S)
    (fun j => (S.slow.exponent j : ℝ)) (additiveAActionOrderedField S) _ hw).restrictScalars (𝕜 := ℝ)
  have ha : AnalyticAt ℝ (fun u => complexify (additiveAActionFastArgument S A u)) w :=
    ((complexifyLinear _).analyticAt _).comp (additiveAActionFastArgument_analytic S A w)
  have hcomp : AnalyticAt ℝ (fun u : AdditiveAActionFastPoint S =>
      slowComplexActionForcing (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
        (additiveAActionOrderedField S) (complexify (additiveAActionFastArgument S A u))) w :=
    hg.comp (f := fun u : AdditiveAActionFastPoint S => complexify (additiveAActionFastArgument S A u)) ha
  have hreal := (Complex.reCLM.analyticAt _).comp hcomp
  exact (analyticAt_const.mul (analyticAt_snd.comp analyticAt_snd)).add
    ((analyticAt_const.mul (analyticAt_fst.comp analyticAt_fst)).mul hreal)

theorem additiveAActionFastField_real (S : AdditiveASpec) (A : ℝ)
    (w : AdditiveAActionFastPoint S) (hw : w ∈ additiveAActionFastDomain S A) :
    additiveAActionFastField S A w = -A * w.2.2 + A * w.1.1 *
      slowRealActionForcing (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
        (additiveAActionOrderedField S) (additiveAActionFastArgument S A w) := by
  unfold additiveAActionFastField
  rw [slowComplexActionForcing_real _ _ _ _ hw, Complex.ofReal_re]

set_option maxHeartbeats 1000000 in
/-- The original profile and state margins place every contracted limiting
input inside the full original field, without comparison to a new small source
radius. Source: 10-terminal.tex:333–347,973–1029. -/
theorem additiveAActionFastDomain_reference (S : AdditiveASpec) (A : ℝ) (hA : 0 ≤ A)
    (η : Space S.ordinaryDimension) (χ : Space S.slow.count) (δ M v : ℝ)
    (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) (hv : |v| < S.stateRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
    (hprofile : ‖slowRealActionProfiles (additiveAActionReverse S)
      (fun j => (S.slow.exponent j : ℝ))
        (stableSlowArgument (slowActionParameter η χ δ M) 0 0)‖ < S.profileRadius)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((0, slowActionParameter η χ δ M), t, v * Real.exp (-A * t)) ∈
      additiveAActionFastDomain S A := by
  let z := v * Real.exp (-A * t)
  let x := stableSlowArgument (slowActionParameter η χ δ M) 0 z
  have hz : |z| < S.stateRadius := by
    rw [show z = v * Real.exp (-A * t) from rfl, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg v)
      (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))).trans_lt hv
  have htime : slowRealActionArgument (additiveAActionReverse S) x ∈ boundedActionProfileDomain := by
    rw [slowRealActionArgument_product]
    exact boundedActionProfileDomain_physical δ M _ hδ hM
      (actionClock_mem _ (by constructor <;> norm_num))
  change complexify (stableSlowArgument (slowActionParameter η χ δ M) (A * 0 * t) z) ∈
    slowComplexActionDomain _ _ _
  simp only [mul_zero, zero_mul]
  change complexify x ∈ slowComplexActionDomain _ _ _
  constructor
  · rw [mem_preimage, slowComplexActionArgument_real]
    exact complexActionProfileDomain_real _ htime
  · change additiveAActionFieldOrder (slowComplexSourceArgument (additiveAActionReverse S)
      (fun j => (S.slow.exponent j : ℝ)) (complexify x)) ∈ S.field.domain
    rw [slowComplexSourceArgument_real _ _ x htime, additiveAActionFieldOrder_complexify]
    unfold slowRealSourceArgument
    rw [additiveAActionFieldOrder_product]
    have hord : slowActionOrdinary (a := S.ordinaryDimension) (n := S.slow.count) x = η := by
      ext j
      simp [x, slowActionOrdinary, stableSlowArgument, slowActionParameter]
    have hv' : slowActionState (a := S.ordinaryDimension) (n := S.slow.count) x = z := by
      simp [x, slowActionState, stableSlowArgument]
    have hp : slowRealActionProfiles (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ)) x =
        slowRealActionProfiles (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
          (stableSlowArgument (slowActionParameter η χ δ M) 0 0) := by
      dsimp only [x]
      unfold slowRealActionProfiles
      rw [slowRealActionArgument_product, slowRealActionArgument_product]
      simp only [slowActionAmplitude, stableSlowArgument, slowActionParameter,
        Fin.append_left, Fin.append_right]
    rw [hord, hv', hp, Hilbert16.TerminalAnnuli.complexify_append,
      Hilbert16.TerminalAnnuli.complexify_append]
    apply S.larger_room
    · rwa [norm_complexify]
    · change ‖(z : ℂ)‖ < S.stateRadius
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hz
    · rwa [norm_complexify_sub]

end Hilbert16.RawPackets
