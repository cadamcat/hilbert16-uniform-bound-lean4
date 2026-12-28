import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionFinalLiftRequest
import Hilbert16.CleanRoom.Tools.PromotionFinalMeasuredConditioning
import Hilbert16.CleanRoom.Tools.PromotionFinalWidthRestriction
import Hilbert16.CleanRoom.Tools.PromotionPhysicalLowerPlan
import Hilbert16.CleanRoom.Tools.PromotionPhysicalMemberReplay
import Hilbert16.CleanRoom.Tools.PromotionRelativeChain
import Hilbert16.CleanRoom.Tools.PromotionSelectedPowerComparison
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The lift of the calibrated physical width

The complete retained chain and exact ambient width identify the
measured lower layout's unique new residual. The zero-section
width is its literal restriction. Source:
`05-elimination.tex:120–155,233–269,636–673,838–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases.PromotionCall
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination LiftRequest

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  {Q : PromotionCall origin} {I V G J E : Endpoint origin.prepared}
  {B : Segment Q.Z I V} {v : ℕ → ℕ} (S : FloorPlan.PhysicalLowerPlan (G := G) B Q.θ v)
  {C : Segment Q.Z J E} (M : Q.PhysicalMemberReplay C) (L : Layout M.member 1 r)

set_option backward.isDefEq.respectTransparency false in
/-- The selected chain and exact physical numerical width produce
the actual aligned lift request, with its reference floor, sign,
full ordinary unit and exact restriction receipt. -/
theorem selected_request_of_chain (p : Promotion M.lower.n M.ambient.m M.ambient.k)
    (ret : Retention G M.ambient) (nodes : range M.retain.node ⊆ range ret.node)
    (free : range M.retain.free ⊆ range ret.free)
    (w : StageWidth M.ambient) (w' : StageWidth M.lower)
    (physicalWidth : HEq w S.physical.width) (selectedWidth : HEq w' S.lower.width)
    (regular : w.Regular M.ambient) (moderate : w.moderateUnit M.ambient) (form : w.logRemainder M.ambient)
    (promotionWidth : HEq w (p.width (d := M.ambient.d+1)))
    (residual : HEq (L.exogenous 0) p.residual.index)
    (ξ z : Fin (M.ambient.n+M.ambient.k)) (direct : HEq ξ p.directSlot)
    (feedback : HEq z (Fin.castAdd M.ambient.k (Fin.last M.lower.n)))
    (chain : ResidualChain p ret M.ambient w ξ True) (sensitivity : LogSensitivity M.ambient w ξ z 1)
    (hm : M.ambient.m = S.physical.extension.scaleCount) (hk : M.ambient.k = S.physical.extension.freeCount)
    (hn : M.ambient.n = S.physical.extension.ordinaryCount) (hd : M.ambient.d = G.d)
    (jm : M.lower.m = S.lower.extension.scaleCount) (jk : M.lower.k = S.lower.extension.freeCount)
    (jn : M.lower.n = S.lower.extension.ordinaryCount) (jd : M.lower.d = I.d)
    (exactValue : ∀ᶠ a in atTop, w.current M.ambient (M.ambient.anchors.point a) = Q.θ.value (C.index (M.a a)))
    (sign : ∀ a, M.ambient.anchors.point a M.zeroSection.transverseIndex =
      lateralSign p.sign * Q.θ.value (C.index (M.a a))) :
    ∃ R : LiftRequest M.center.ambient M.ambient L,
      R.mode = .promotion (M.ambient.d+1) (0 : Space M.lower.n) p 0 ∧
      (∀ᶠ a in atTop, M.referenceFloor.value a = R.base (R.referenceIndex a)) ∧
      (∀ᶠ a in atTop, R.physicalWidth (R.referenceIndex a) = lateralSign p.sign * M.referenceFloor.value a) ∧
      R.width.logRemainder M.ambient ∧ R.retention.LiteralStart R.clock ∧
      ∀ x ∈ M.lower.field.core.realDomain,
        w'.current M.lower x = R.width.current M.ambient (M.ambient.inputAt M.lower R.augmented.2.2.2.1 x) := by
  have relative := chain.weaken_retention nodes free
  obtain ⟨R,mode,width,retained,clock,literal⟩ := M.promotion_request L p w promotionWidth regular moderate residual
    ⟨ξ,z,direct,feedback,relative,sensitivity⟩
  refine ⟨R,mode,?_,?_,?_,literal,?_⟩
  · filter_upwards [M.strictT.tendsto_atTop.eventually exactValue] with a ha
    change Q.θ.value (C.index (M.a (M.t a))) = R.width.current M.ambient (M.ambient.anchors.point (R.referenceIndex a))
    rw [width,clock]
    exact ha.symm
  · apply Eventually.of_forall
    intro a
    change M.ambient.anchors.point (R.referenceIndex a) R.augmented.transverseIndex =
      lateralSign p.sign * Q.θ.value (C.index (M.a (M.t a)))
    rw [clock]
    exact sign (M.t a)
  · rw [width]; exact form
  · rw [width]
    exact FloorPlan.final_width_restriction S M.zeroSection hm hk hn hd jm jk jn jd w w' physicalWidth selectedWidth

#print axioms selected_request_of_chain

end Hilbert16.CleanRoom.InductionCases.PromotionCall
