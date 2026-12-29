import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.FrameGrowthControl
import Hilbert16.CleanRoom.Tools.JointLawAppendFrame
import Hilbert16.CleanRoom.Tools.JointLawPolynomialReplyHistoryExact
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideNativeAnchors
import Hilbert16.CleanRoom.Tools.JointLawSuccessorsFromFixedReply
import Hilbert16.CleanRoom.Tools.JointLawNativeTaylorOrder
import Hilbert16.CleanRoom.Tools.JointLawReplyCommonShift
import Hilbert16.CleanRoom.Tools.JointLawPolynomialCertifiedStart
import Hilbert16.CleanRoom.Tools.JointLawRetainedCeilingMask
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
/-! # The polynomial rebase on one prepared later reply -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OneRateLayers.PathSupply
open Hilbert16.PacketCalculus

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q W : PacketRequest m n k b}
  {Y : Fin v → FrameAtom C} {D : DatumFamily Y}
  {X : PacketTuple C s} {p : PacketPolynomial s} {context : Fin v} {input : Fin s → Fin v}
  {Ctx : PacketData C}
  {plan : ∀ Q, PlannedPacketRequest (framePolyCore X p) Q}
  {V : PacketAvailability (framePolyCore X p) plan}

local notation "rate" => Ctx.uniform_forward_anchors.rateConstant
local notation "growth" => polynomialGrowth X p D context input

theorem _root_.Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains.of_rebaseWithRoomInclusions
    {K : PacketCore Tag F n b} {plans : ∀ R, PlannedPacketRequest K R}
    {A : PacketAvailability K plans} {U : UniformForwardAnchorProduction K plans A}
    (ready : RebaseWithRoomInclusions A U.rateConstant U.growthBound U.certified True) :
    CertifiedFamilyRebaseDomains U := by
  intro R old certified Q later held range fit background
  obtain ⟨W, refines, extension, domains, joins, collar, minShift, nonnegative, backstep, moved⟩ :=
    ready R old certified Q later held range fit background
  refine ⟨W, refines, extension, domains, joins, collar, minShift, nonnegative, backstep, fun shift allowed => ?_⟩
  obtain ⟨S, exactStates, floor, successor, names, clock, phase, certified, labels, rooms⟩ := moved shift allowed
  exact ⟨S, exactStates, floor, successor, names, clock, phase, certified, labels, rooms True.intro⟩

end Hilbert16.CleanRoom.JointGrowth
