import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Restriction
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RetainedMembers
import Hilbert16.FramePolynomial.Pending.RetainedCrossEvent
/-!
# Joint restriction with a common payable join weight

Source: 03-separation.tex:149–204; 04-calculus.tex:407–429.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {O Q S : PacketRequest m n k b} {ι : Type}
  (T : ControlledPacketTests F b O ι) (hQ : Q.Refines O) (hS : S.Refines Q)
  {u : ℕ} {Z : Fin u → FrameAtom C}
  {seed : ∀ e i, PacketEvaluation (Z e).core
    ((T.weaken (PacketRequest.frameOverlay_refines_right hQ) rfl).test i)}
  (B : FrameEstimates (T.weaken (PacketRequest.frameOverlay_refines_right hQ) rfl) u Z seed
    (fun _ _ _ _ => True))
  (reserve lam w : ℝ) (hle : ∀ e, (B.bounds e).joinReserve ≤ reserve)
  (hres1 : reserve < 1) (hres : 0 ≤ reserve) (hlam1 : lam ≤ 1) (hw : 0 ≤ w)
  (hweight : ∀ e e', B.crossJoinWeight e e' ≤ w)
  (hroom : ∀ e (src : PacketSourceIndex (B.bounds e).toUniformPacketBounds) j,
    src.term.mechanism.joinIndex = some j →
    w * (T.test src.member).geometry.constant * (T.test src.member).geometry.epsilon j ≤
      reserve * ((lam * src.term.precision) * src.term.costLower))

local notation "hso" => PacketRequest.frameOverlay_refines_right (hS.trans hQ)
local notation "hsq" => PacketRequest.frameOverlay_mono_left O hS
local notation "RB" => fun e => FrameRestriction.retainedBounds T hso hsq rfl rfl rfl rfl
  (B.bounds e) reserve (hle e) hres1
local notation "Old" => fun e src => FrameRestriction.retainedIndex T hso hsq rfl rfl rfl rfl
  (B.bounds e) reserve (hle e) hres1 src

/-- Restrict every original member with literal source data, and use one payable weight
for all ordered pairs. -/
def frameRetainedJointEstimates :
    FrameEstimates (T.weaken hso rfl) u Z (fun e i => (seed e i).weaken hsq)
      (fun _ _ _ _ => True) where
  evaluation := fun e i => (B.evaluation e i).weaken hsq
  same_lifts := fun e i sign j => B.same_lifts e i sign j
  good_evaluation := fun _ _ => trivial
  growthBound := B.growthBound
  growth := fun e L hL => FrameRestriction.packetLabelGrowth_refines T hso hsq rfl rfl
    (B.growth e L (hL.trans hsq))
  bounds := fun e => RB e
  commonThreshold := B.commonThreshold
  common_threshold_expressions := B.common_threshold_expressions
  common_comparisons_diverge := fun i e he => B.common_comparisons_diverge i e he
  bounds_ready := fun e i v hv => B.bounds_ready e i v hv
  crossJoinWeight := fun _ _ => w
  crossJoinWeight_nonnegative := fun _ _ => hw
  cross_loss := fun e e' => frameRetainedCrossLossEvent T hso hsq rfl rfl rfl rfl
    (B.bounds e) (B.bounds e') reserve (B.crossJoinWeight e e') w
    (hle e) (hle e') hres1 (hweight e e') (B.cross_loss e e')
  cross_join_room := fun _ e' src j hj =>
    FrameRestriction.retainedBounds_common_room T hso hsq rfl rfl rfl rfl (B.bounds e') reserve
      (hle e') hres1 lam w hres hlam1 (hroom e') src j hj
  common_join_room := ⟨w, hw, fun _ _ => le_rfl, fun e' src j hj =>
    FrameRestriction.retainedBounds_common_room T hso hsq rfl rfl rfl rfl (B.bounds e') reserve
      (hle e') hres1 lam w hres hlam1 (hroom e') src j hj⟩
  common_safe_columns := fun i a ha hr => by
    obtain ⟨v, hv, hc⟩ := B.common_safe_columns i a ha hr
    exact ⟨v, hv, fun e => FrameRestriction.retainedBounds_safeColumn T hso hsq rfl rfl rfl rfl
      (B.bounds e) reserve (hle e) hres1 i v (hc e)⟩

local notation "Joint" => frameRetainedJointEstimates T hQ hS B reserve lam w hle hres1 hres
  hlam1 hw hweight hroom

/-- Growth, evaluations, the common threshold and the enlarged reserves are explicit. -/
theorem frameRetainedJointEstimates_data :
    (Joint).growthBound = B.growthBound ∧
    (∀ e i, (Joint).evaluation e i = (B.evaluation e i).weaken hsq) ∧
    (Joint).commonThreshold = B.commonThreshold ∧
    (∀ e, (Joint).bounds e = RB e) ∧
    (∀ e, ((Joint).bounds e).joinReserve = reserve) ∧
    (∀ e e', (Joint).crossJoinWeight e e' = w) :=
  ⟨rfl, fun _ _ => rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- A restricted member's actual source index read in the original joint family. -/
def frameRetainedJointIndex (e : Fin u)
    (src : PacketSourceIndex ((Joint).bounds e).toUniformPacketBounds) :
    PacketSourceIndex (B.bounds e).toUniformPacketBounds :=
  Old e src

/-- Joint restriction preserves the cost, cost lower bound, precision and join index; a paid point
of the restricted source is paid for the original source. -/
theorem frameRetainedJointIndex_data (e : Fin u)
    (src : PacketSourceIndex ((Joint).bounds e).toUniformPacketBounds) :
    let old := frameRetainedJointIndex T hQ hS B reserve lam w hle hres1 hres hlam1 hw hweight hroom e src
    old.member = src.member ∧ old.sign = src.sign ∧ old.band = src.band ∧
    src.active ⊆ old.active ∧ old.term.cost = src.term.cost ∧
    old.term.costLower = src.term.costLower ∧ old.term.precision = src.term.precision ∧
    old.term.mechanism.joinIndex = src.term.mechanism.joinIndex :=
  ⟨rfl, rfl, rfl,
    (FrameRestriction.retainedIndex_data T hso hsq rfl rfl rfl rfl (B.bounds e) reserve (hle e)
      hres1 src).2.2.2.1,
    rfl, rfl, rfl, rfl⟩

/-- The actual cutoff lifts of every original member are retained. -/
theorem frameRetainedJointEstimates_cutoff_lifts (e : Fin u) (i : ι) :
    HEq (fun c => (((Joint).evaluation e i).cutoff c).lift)
      (fun c => ((B.evaluation e i).cutoff c).lift) := HEq.rfl

end Hilbert16.FramePolynomial
