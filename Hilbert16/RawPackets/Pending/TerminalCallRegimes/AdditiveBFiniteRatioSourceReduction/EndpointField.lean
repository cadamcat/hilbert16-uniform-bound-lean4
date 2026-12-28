import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldReal
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.HolomorphicField
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.LocalProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalModels.BoundedActionTime
import Hilbert16.TerminalModels.ComplexActionTime
/-! # Ordinary independent fields for fixed endpoint strips

The rate and all endpoint, slow and ordinary arguments remain independent.
The field uses the original analytic source box without a value cutoff.
Source: 10-terminal.tex:521–555,973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli

variable (S : AdditiveBSpec)

def endpointArgs (x : Space (segmentCount S)) (t z : ℝ) : Args S ℝ :=
  let L := layerEquiv S.left.count S.right.count (parameterCount S)
  Fin.append ![t, z] (Fin.append
    (Fin.append (layerProfiles S.left (L x).1 t (L x).2.1)
      (layerProfiles S.right (L x).1 (1 - t) (L x).2.2.1)) (L x).2.2.2.2)

theorem endpointArgs_analytic (w : Space (segmentCount S) × ℝ × ℝ) :
    AnalyticAt ℝ (fun w : Space (segmentCount S) × ℝ × ℝ =>
      endpointArgs S w.1 w.2.1 w.2.2) w := by
  have hq := (layerRate_analytic S.left.count S.right.count (parameterCount S) _ (mem_univ _)).comp
    (analyticAt_fst : AnalyticAt ℝ (fun w : Space (segmentCount S) × ℝ × ℝ => w.1) w)
  have ht : AnalyticAt ℝ (fun w : Space (segmentCount S) × ℝ × ℝ => w.2.1) w :=
    analyticAt_fst.comp analyticAt_snd
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j
    · change AnalyticAt ℝ (fun w : Space (segmentCount S) × ℝ × ℝ => w.2.1) w
      exact ht
    · change AnalyticAt ℝ (fun w : Space (segmentCount S) × ℝ × ℝ => w.2.2) w
      exact analyticAt_snd.comp analyticAt_snd
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [endpointArgs, Fin.append_right, Fin.append_left, layerProfiles]
        exact layerProfiles_coord_analytic S.left j hq ht
          ((layerLeft_coord_analytic _ _ _ j _ (mem_univ _)).comp analyticAt_fst)
      · simp only [endpointArgs, Fin.append_right, Fin.append_left, layerProfiles]
        exact layerProfiles_coord_analytic S.right j hq (analyticAt_const.sub ht)
          ((layerRight_coord_analytic _ _ _ j _ (mem_univ _)).comp analyticAt_fst)
    · simp only [endpointArgs, Fin.append_right]
      exact (layerParam_coord_analytic _ _ _ j _ (mem_univ _)).comp analyticAt_fst

def endpointDomain : Set (Space (segmentCount S) × ℝ × ℝ) :=
  {w | complexify (endpointArgs S w.1 w.2.1 w.2.2) ∈ sourceDomain S 0}

theorem endpointDomain_open : IsOpen (endpointDomain S) := by
  have h : Continuous (fun w : Space (segmentCount S) × ℝ × ℝ =>
      complexify (endpointArgs S w.1 w.2.1 w.2.2)) :=
    (complexifyLinear _).continuous.comp
      (continuous_iff_continuousAt.mpr fun w => (endpointArgs_analytic S w).continuousAt)
  exact (sourceDomain_open S 0).preimage h

def endpointField (w : Space (segmentCount S) × ℝ × ℝ) : ℝ :=
  (layerEquiv S.left.count S.right.count (parameterCount S) w.1).1 *
    (rawValue S 0 (complexify (endpointArgs S w.1 w.2.1 w.2.2))).re

theorem endpointField_analytic : AnalyticOnNhd ℝ (endpointField S) (endpointDomain S) := by
  intro w hw
  have hq := (layerRate_analytic S.left.count S.right.count (parameterCount S) _ (mem_univ _)).comp
    (analyticAt_fst : AnalyticAt ℝ (fun w : Space (segmentCount S) × ℝ × ℝ => w.1) w)
  have ha : AnalyticAt ℝ (fun u : Space (segmentCount S) × ℝ × ℝ =>
      complexify (endpointArgs S u.1 u.2.1 u.2.2)) w :=
    ((complexifyLinear (2 + ordinaryCount S)).analyticAt _).comp
      (f := fun u : Space (segmentCount S) × ℝ × ℝ => endpointArgs S u.1 u.2.1 u.2.2)
      (endpointArgs_analytic S w)
  have hg := (analyticOnNhd_rawValue S 0 _ hw).restrictScalars (𝕜 := ℝ)
  have hh := hg.comp (f := fun u : Space (segmentCount S) × ℝ × ℝ =>
    complexify (endpointArgs S u.1 u.2.1 u.2.2)) ha
  exact hq.mul ((Complex.reCLM.analyticAt _).comp (f := fun u : Space (segmentCount S) × ℝ × ℝ =>
    rawValue S 0 (complexify (endpointArgs S u.1 u.2.1 u.2.2))) hh)

theorem endpointArgs_layout (h z₀ t z δ M : ℝ) (E : Space S.left.count)
    (H : Space S.right.count) (χ : Space S.slow.count) (η : Space S.ordinaryDimension) :
    endpointArgs S ((layerEquiv _ _ _).symm (h, E, H, z₀, normalCenter S χ η δ M)) t z =
      pack S t z (layerProfiles S.left h t E) (layerProfiles S.right h (1 - t) H) χ η δ M := by
  simp only [endpointArgs, ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem endpointArgs_segmentPoint {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (x : Space a) (s h t z : ℝ) :
    endpointArgs S (segmentPoint C x 0 s h) t z = segmentArguments C x 0 s h t z := by
  simp only [endpointArgs, segmentPoint_layout, segmentLayout, segmentArguments, sub_zero]
  rfl

theorem endpointField_real (w : Space (segmentCount S) × ℝ × ℝ)
    (hw : w ∈ endpointDomain S) :
    endpointField S w =
      (layerEquiv S.left.count S.right.count (parameterCount S) w.1).1 *
        (boundedActionTime (realTimeArgument S (endpointArgs S w.1 w.2.1 w.2.2)).1 w.2.1 /
          (boundedActionTime (realTimeArgument S (endpointArgs S w.1 w.2.1 w.2.2)).1 w.2.1 +
            (realTimeArgument S (endpointArgs S w.1 w.2.1 w.2.2)).1.1)) *
        S.field.realValue (realSource S 0 (endpointArgs S w.1 w.2.1 w.2.2)) := by
  let x := endpointArgs S w.1 w.2.1 w.2.2
  have ht : time S x = w.2.1 := by simp [x, endpointArgs, time]
  have hc := realTimeArgument_mem S x hw.1
  unfold endpointField rawValue
  rw [timeArgument_real, speed_real _ hc.1, source_real S 0 x hw.1]
  change _ * (((_ : ℝ) : ℂ) * S.field.value (complexify (realSource S 0 x))).re = _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change (layerEquiv S.left.count S.right.count (parameterCount S) w.1).1 *
    (boundedActionTime (realTimeArgument S x).1 (time S x) /
      (boundedActionTime (realTimeArgument S x).1 (time S x) + (realTimeArgument S x).1.1) *
        S.field.realValue (realSource S 0 x)) = _
  rw [ht]
  ring

end Hilbert16.RawPackets.AdditiveBActionNormalization
