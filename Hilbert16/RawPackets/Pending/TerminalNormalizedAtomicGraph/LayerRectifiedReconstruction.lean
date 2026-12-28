import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ComplexRealDirection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseComplexFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedFieldIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedFlowDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRealArgument
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedTrajectory
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerSolution
/-! # The rectified source reconstructs the original independent middle equation -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.ComplexExtension
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : LayerSpec} (C : LayerCertificate K S)
  {η₀ : Space S.ordinaryDimension} {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
  {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ} (R : LayerRectifiedFieldRoom S η₀ W V)
  (Q : LayerRectifiedSource R)

def layerRectifiedReconstruction (Φ : (LayerBaseParameters S × ℝ) × ℝ → ℝ)
    (v A : ℝ) (x : Space a) (s : ℝ) : ℝ :=
  Φ ((((C.layout x).2.2.2.2, A / (C.layout x).1),
    v + Q.room.kernel.solution (layerRectifiedArguments C R v A x) s), s)

variable {v : ℝ} {U : Set (LayerBaseParameters S × ℝ)} {ε : ℝ}
  {Φ : (LayerBaseParameters S × ℝ) × ℝ → ℝ}
  (hΦ : AnalyticOnNhd ℝ Φ (U ×ˢ Ioo (-ε) (1 + ε)))
  (hode : ∀ w ∈ U, ∀ s ∈ Icc (0 : ℝ) 1,
    (w.1, s, Φ (w, s)) ∈ layerBaseDomain S ∧
    HasDerivAt (fun t => Φ (w, t)) (layerBaseField S (w.1, s, Φ (w, s))) s)
  (hW : IsOpen W) (hV : AnalyticOnNhd ℂ V W)
  (hreal : ∀ x : Space (S.ordinaryDimension + 3), realIntoComplex x ∈ W →
    layerBaseFlowCoordinates S v x ∈ U ×ˢ Ioo (-ε) (1 + ε) ∧
    V (realIntoComplex x) = (Φ (layerBaseFlowCoordinates S v x) : ℂ))
  (hregular : ∀ x ∈ W,
    fderiv ℂ V x (realIntoComplex (layerBaseFlowStateDirection S)) ≠ 0)

include hΦ hode hW hV hreal hregular in
/-- On every admitted old argument of the rectified kernel, composing its
actual trajectory with the same base flow solves the independent shifted
middle equation. Its two chain terms cancel the actual inverse derivative.
Source: 07-regular.tex:68–81; 10-terminal.tex:846–889,973–1029. -/
theorem layer_rectified_reconstruction_solution (A : ℝ) (x : Space a)
    (hx : layerRectifiedArguments C R v A x ∈ Q.room.kernel.domain)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    (layerMiddleOriginalParameters C A x, s, layerRectifiedReconstruction C R Q Φ v A x s) ∈
      layerMiddleDomain S ∧
    HasDerivAt (layerRectifiedReconstruction C R Q Φ v A x)
      (layerMiddleField S (layerMiddleOriginalParameters C A x, s,
        layerRectifiedReconstruction C R Q Φ v A x s)) s := by
  let u := layerRectifiedArguments C R v A x
  let y := Q.room.kernel.solution u
  let z := layerRectifiedReconstruction C R Q Φ v A x
  let p : Space (S.ordinaryDimension + 3) :=
    Fin.cons s (Fin.cons (y s) (Fin.cons (A / (C.layout x).1) (C.layout x).2.2.2.2))
  let D := fderiv ℂ V (realIntoComplex p) (realIntoComplex (layerBaseFlowStateDirection S))
  have hp : realIntoComplex p ∈ W := layerRectifiedArguments_flow_mem C R v A x Q hx s hs
  have hr := hreal p hp
  have hDi : D.im = 0 := holomorphic_real_direction hW hV
    (fun x hx => by rw [(hreal x hx).2]; exact Complex.ofReal_im _) p (layerBaseFlowStateDirection S) hp
  have hDc : D = (D.re : ℂ) := Complex.ext rfl (by simpa only [Complex.ofReal_im] using hDi)
  have hDn : D.re ≠ 0 := by
    intro hzero
    apply hregular _ hp
    change D = 0
    rw [hDc, hzero, Complex.ofReal_zero]
  let E := layerProfiles S.left ((C.layout x).1 - 2 * A) s
    (layerProfiles S.left A 1 (C.layout x).2.1)
  let H := layerProfiles S.right ((C.layout x).1 - 2 * A) (1 - s)
    (layerProfiles S.right A 1 (C.layout x).2.2.1)
  have hfield := R.real_field s (y s) (A / (C.layout x).1) (z s) D.re E H
    (C.layout x).2.2.2.2 hr.2 hDc
  have hargs : layerArgs R.spec u s (y s) =
      LayerRectified.layerPack S s E H (y s)
        (layerRectifiedParameter (C.layout x).2.2.2.2 (A / (C.layout x).1)) := by
    obtain ⟨hq, he, hd, _, hη⟩ := layerRectifiedArguments_coordinates C R v A x
    change LayerRectified.layerPack S s
      (layerProfiles S.left (layerRate S.left.count S.right.count (S.ordinaryDimension + 1)
        (layerRectifiedArguments C R v A x)) s
        (layerLeft S.left.count S.right.count (S.ordinaryDimension + 1) (layerRectifiedArguments C R v A x)))
      (layerProfiles S.right (layerRate S.left.count S.right.count (S.ordinaryDimension + 1)
        (layerRectifiedArguments C R v A x)) (1 - s)
        (layerRight S.left.count S.right.count (S.ordinaryDimension + 1) (layerRectifiedArguments C R v A x)))
      (y s) (layerParam S.left.count S.right.count (S.ordinaryDimension + 1)
        (layerRectifiedArguments C R v A x)) = _
    rw [hq, he, hd, hη]
  have hy : HasDerivAt y (((C.layout x).1 - 2 * A) *
      (D.re⁻¹ * S.field.realValue (layerMiddleArgument S (layerMiddleOriginalParameters C A x, s, z s)))) s := by
    have hy := Q.room.kernel.solution_derivative u hx s hs
    change HasDerivAt y (layerField R.spec u s (y s)) s at hy
    rw [layerField_eq_of_base R.spec R.spec_base_zero, hargs, hfield] at hy
    change HasDerivAt y (layerRate S.left.count S.right.count (S.ordinaryDimension + 1)
      (layerRectifiedArguments C R v A x) * _) s at hy
    rw [(layerRectifiedArguments_coordinates C R v A x).1] at hy
    exact hy
  have hchain := layer_rectified_base_chain hΦ (fun w hw t ht => (hode w hw t ht).2)
    hW hV hreal (C.layout x).2.2.2.2 (A / (C.layout x).1) hy hs hp
  have hcancel : layerBaseField S (((C.layout x).2.2.2.2, A / (C.layout x).1), s, z s) +
      D.re * (((C.layout x).1 - 2 * A) * (D.re⁻¹ *
        S.field.realValue (layerMiddleArgument S (layerMiddleOriginalParameters C A x, s, z s)))) =
      layerMiddleField S (layerMiddleOriginalParameters C A x, s, z s) := by
    rw [layerBaseField_formula, layerMiddleField]
    change _ + D.re * (((C.layout x).1 - 2 * A) * (D.re⁻¹ * _)) = _ + ((C.layout x).1 - 2 * A) * _
    rw [mul_left_comm D.re, ← mul_assoc D.re, mul_inv_cancel₀ hDn, one_mul]
    rfl
  have hder : HasDerivAt z
      (layerMiddleField S (layerMiddleOriginalParameters C A x, s, z s)) s := by
    change HasDerivAt z (layerBaseField S (((C.layout x).2.2.2.2, A / (C.layout x).1), s, z s) +
      D.re * (((C.layout x).1 - 2 * A) * (D.re⁻¹ *
        S.field.realValue (layerMiddleArgument S (layerMiddleOriginalParameters C A x, s, z s))))) s at hchain
    rwa [hcancel] at hchain
  refine ⟨?_, hder⟩
  constructor
  · have hb := (hode (((C.layout x).2.2.2.2, A / (C.layout x).1), v + y s) hr.1.1 s hs).1
    exact hb.1
  · have hm := (Q.trajectory_domain u hx s hs).2
    rw [layerRectifiedArguments_slow] at hm
    have harg := layerRectifiedArgument_real_pack S V s (y s) (A / (C.layout x).1) (z s)
      E H (C.layout x).2.2.2.2 hr.2
    rw [harg] at hm
    exact hm

end Hilbert16.RawPackets
