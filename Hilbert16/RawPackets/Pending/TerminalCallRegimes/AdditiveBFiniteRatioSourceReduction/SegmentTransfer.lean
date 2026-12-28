import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldIdentity
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.HolomorphicField
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.LayerCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentFlow
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.ZeroBase
/-! # Original additive states and the chosen normalized passage

The same canonical one-rate kernel represents each admitted original
segment. Source: 10-terminal.tex:530–555,936–945,973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
  (C : AdditiveBCertificate K S)

/-- Independent kernel arguments evaluated at the original endpoints. -/
def segmentLayout (x : Space a) (reference s h : ℝ) :
    LayerArguments S.left.count S.right.count (parameterCount S) :=
  let (q, Q, δ, χ, e, d, _, η) := C.layout x
  let w₀ := additiveBActionPoint C x s
  let w₁ := additiveBActionPoint C x (s + h)
  let χ' := fun i => if S.slow.exponent i < 0 then slowProfiles S.slow q Q w₀ χ i
    else slowProfiles S.slow q Q w₁ χ i
  (h, additiveLeftProfiles S.left S.leftPower q δ w₀ e,
    additiveRightProfiles S.right S.rightPower q Q δ w₁ d,
    additiveBActionState C x s - reference,
    normalCenter S χ' η (δ / (w₀ / q)) (h / w₀))

def segmentPoint (x : Space a) (reference s h : ℝ) :
    Space (1 + (S.left.count + (S.right.count + (1 + parameterCount S)))) :=
  (layerEquiv _ _ _).symm (segmentLayout C x reference s h)

theorem segmentPoint_layout (x : Space a) (reference s h : ℝ) :
    (layerEquiv _ _ _) (segmentPoint C x reference s h) =
      segmentLayout C x reference s h := (layerEquiv _ _ _).apply_symm_apply _

variable {reference : ℝ} {χ : Space S.slow.count} {η : Space S.ordinaryDimension}
  {δ M : ℝ} (R : SegmentFieldRoom S reference χ η δ M)

/-- The coordinate permutation gives the exact same independent field
arguments at every time and translated state. -/
theorem segmentPoint_args (x : Space a) (s h t z : ℝ) :
    toSlow S (layerArgs R.spec (segmentPoint C x reference s h) t z) =
      segmentArguments C x reference s h t (reference + z) := by
  have hL := segmentPoint_layout C x reference s h
  change (_, _, _, _, _) = _ at hL
  have hq := congrArg (fun v : LayerArguments S.left.count S.right.count (parameterCount S) => v.1) hL
  have he := congrArg (fun v : LayerArguments S.left.count S.right.count (parameterCount S) => v.2.1) hL
  have hd := congrArg (fun v : LayerArguments S.left.count S.right.count (parameterCount S) => v.2.2.1) hL
  have hp := congrArg (fun v : LayerArguments S.left.count S.right.count (parameterCount S) => v.2.2.2.2) hL
  dsimp only at hq he hd hp
  unfold layerArgs
  change toSlow S (layerPack S t
    (layerProfiles S.left (layerRate S.left.count S.right.count (parameterCount S)
      (segmentPoint C x reference s h)) t
      (Hilbert16.TerminalAnnuli.layerLeft _ _ _ (segmentPoint C x reference s h)))
    (layerProfiles S.right (layerRate S.left.count S.right.count (parameterCount S)
      (segmentPoint C x reference s h)) (1 - t)
      (Hilbert16.TerminalAnnuli.layerRight _ _ _ (segmentPoint C x reference s h)))
    z (layerParam _ _ _ (segmentPoint C x reference s h))) = _
  rw [hq, he, hd, hp]
  rcases hl : C.layout x with ⟨q, Q, δ, χ, e, d, z₀, η⟩
  simp only [segmentLayout, hl]
  rw [toSlow_layerPack_normal]
  simp only [segmentArguments, hl]
  congr 1
  ring

/-- Once admitted and in the original common state room, the actual
old segment equals the chosen normalized kernel solution. -/
theorem original_segment_eq_solution {x : Space a} (hx : x ∈ K.domain)
    (Q : SegmentKernel R) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hend : s + h ≤ additiveBActionLength C x)
    (had : segmentPoint C x reference s h ∈ Q.room.domain)
    (hstate : ∀ t ∈ Icc (0 : ℝ) 1,
      |additiveBActionState C x (s + h * t) - reference| < R.spec.base.stateBound) :
    EqOn (fun t => additiveBActionState C x (s + h * t) - reference)
      (Q.room.solution (segmentPoint C x reference s h)) (Icc (0 : ℝ) 1) := by
  have hL := segmentPoint_layout C x reference s h
  change (_, _, _, _, _) = _ at hL
  have hq := congrArg (fun v : LayerArguments S.left.count S.right.count (parameterCount S) => v.1) hL
  have hz := congrArg (fun v : LayerArguments S.left.count S.right.count (parameterCount S) => v.2.2.2.1) hL
  dsimp only at hq hz
  apply Q.room.actual_unique _ had
  · change _ = layerInput S.left.count S.right.count (parameterCount S)
      (segmentPoint C x reference s h)
    simpa only [segmentLayout, mul_zero, add_zero] using hz.symm
  · intro t ht
    let z := additiveBActionState C x (s + h * t) - reference
    have hstate' : |z - R.spec.base.stateCenter| < R.spec.base.stateBound := by
      simpa only [SegmentFieldRoom.spec, zeroBase, sub_zero] using hstate t ht
    have hdom := layerStateDomain_mem R.spec Q.room.thr Q.room.amp Q.room.inRad Q.room.pSlack
      Q.room.thr_nonneg Q.room.amp_lt_profile _ had t ht z hstate'
    have hargs := layerArgs_mem R.spec Q.room.thr Q.room.amp Q.room.inRad Q.room.pSlack
      Q.room.pSlack_small _ hdom
    change toSlow S (complexify (layerArgs R.spec (segmentPoint C x reference s h) t z)) ∈
      (field S reference).domain at hargs
    rw [toSlow_real S (layerArgs R.spec (segmentPoint C x reference s h) t z),
      segmentPoint_args C R] at hargs
    have hcancel : reference + z = additiveBActionState C x (s + h * t) := by dsimp [z]; ring
    rw [hcancel] at hargs
    have hder := original_segment_derivative C hx reference hs hh hend ht hargs
    change HasDerivAt _ (Hilbert16.TerminalAnnuli.layerField R.spec _ t z) t
    unfold Hilbert16.TerminalAnnuli.layerField
    rw [R.spec_base_zero, zero_add]
    change HasDerivAt _
      (layerRate S.left.count S.right.count (parameterCount S) (segmentPoint C x reference s h) *
        (layerField S reference).realValue (layerArgs R.spec (segmentPoint C x reference s h) t z)) t
    rw [layerField_realValue S reference (layerArgs R.spec (segmentPoint C x reference s h) t z),
      segmentPoint_args C R, hcancel, hq]
    exact hder

theorem original_segment_transfer {x : Space a} (hx : x ∈ K.domain)
    (Q : SegmentKernel R) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hend : s + h ≤ additiveBActionLength C x)
    (had : segmentPoint C x reference s h ∈ Q.room.domain)
    (hstate : ∀ t ∈ Icc (0 : ℝ) 1,
      |additiveBActionState C x (s + h * t) - reference| < R.spec.base.stateBound) :
    Q.room.solution (segmentPoint C x reference s h) 1 =
      additiveBActionState C x (s + h) - reference := by
  simpa only [mul_one] using
    (original_segment_eq_solution C R hx Q hs hh hend had hstate (show (1 : ℝ) ∈ Icc 0 1 by simp)).symm

end Hilbert16.RawPackets.AdditiveBActionNormalization
