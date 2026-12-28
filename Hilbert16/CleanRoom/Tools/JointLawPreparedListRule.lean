import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
import Hilbert16.Retest.FormalArray
/-! # Reserved list rules -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}
  {V : ServedChart C} {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}

structure PreparedListRule (V : ServedChart C) (Y : Fin v → FrameAtom C) (G : Fin v → PacketRequest m n k b → ℝ)
    (Z : FrameAtom C) (g : PacketRequest m n k b → ℝ) extends DemandClosure Z.core where
  Slot : Type
  slots : Fintype Slot
  operand : Slot → Fin v
  top : Slot
  need : Fin v → PacketRequest m n k b → PacketRequest m n k b
  backgrounds : Option Slot
  need_pays : ∀ x R, PaysFiniteRequest R (need x R)
  need_top : ∀ o R, (need (operand o) R).Refines (need (operand top) R)
  need_joins : ∀ x R, (need x R).retainedJoins = R.retainedJoins
  need_ceilings : ∀ x R, (need x R).maximumJoinEpsilon = R.maximumJoinEpsilon
  need_orders : ∀ x R, (need x R).jetOrder ≤ R.jetOrder ∧ (need x R).taylorOrder ≤ R.taylorOrder
  need_items : ∀ x {R R'}, R.SameItems R' → (need x R).SameItems (need x R')
  /-- The items and the words of the prepared demands read, of a request, only its items of a list and its words: not
  the ordinary room and not the numerical controls. -/
  need_listItems : ∀ x {R R'}, R.SameListItems R' → R'.derivatives = R.derivatives →
    (need x R).SameListItems (need x R') ∧ (need x R').derivatives = (need x R).derivatives
  need_before : ∀ x {R R'}, R.SameBeforeCeiling R' → (need x R).SameBeforeCeiling (need x R')
  need_normalizations : ∀ x R, (need x R).normalizations ⊆ R.normalizations
  need_transitions : ∀ x L R, TransitionOrigins L.transitions R.transitions (need x L).transitions (need x R).transitions
  need_fits : ∀ o {R S B} {room : OrdinaryRoom n b}, (need (operand o) R).Refines B → R.Refines S →
    room.smaller ⊆ B.ordinary.smaller → room.larger ⊆ B.ordinary.larger →
    OrdinaryRoomFits Z.core (R.withRoom room) S →
      OrdinaryRoomFits (Y (operand o)).core (B.withRoom room) (need (operand o) S)
  need_keeps : ∀ {R S B} {room : OrdinaryRoom n b}, (need (operand top) R).Refines B → R.Refines S →
    room.smaller ⊆ B.ordinary.smaller → room.larger ⊆ B.ordinary.larger →
    OrdinaryRoomFits Z.core (R.withRoom room) S → room.smaller ⊆ S.ordinary.smaller →
    room.larger ⊆ S.ordinary.larger → room.smaller ⊆ (need (operand top) S).ordinary.smaller ∧
      room.larger ⊆ (need (operand top) S).ordinary.larger
  ordinary : ∀ t, (∀ o, t ∈ (Y (operand o)).core.ordinaryDomain) → t ∈ Z.core.ordinaryDomain
  /-- The selected finite demands fix the side weight and angle ceilings before the family. -/
  side : PacketRequest m n k b → ℝ
  ceil : PacketRequest m n k b → Fin m → ℝ
  side_positive : ∀ S, 0 < side S
  ceil_positive : ∀ S j, 0 < ceil S j
  side_shape : ∀ S S', S.SameGrowthShape S' → side S = side S'
  ceil_shape : ∀ S S', S.SameGrowthShape S' → ceil S = ceil S'
  reserve : PacketRequest m n k b → ℝ
  reserve_nonnegative : ∀ S, 0 ≤ reserve S
  reply : ∀ {u : ℕ} {W : ListRequest m n k u b} {ι : Type} (S : PacketRequest m n k b)
      (reference : ControlledPacketTests F b
        (replyReferenceRequest W.controls (reserve S) (reserve_nonnegative S)) ι),
      reference.InAngularRooms → V.carrier.Carries reference →
      let A := reference.weaken (refines_replyReference W.controls (reserve_nonnegative S)) rfl
      side S ≤ W.controls.minimumSideWeight →
      (∀ t ∈ S.transitions, W.controls.maximumJoinEpsilon t.band ≤ ceil S t.band) →
      ∀ E : ∀ i, PacketFlagEvaluation Z.core ((A.withItems S).test i),
    ∃ src : ∀ o i, PacketFlagEvaluation (Y (operand o)).core ((A.withItems S).test i),
      (∀ o i, (src o i).lift = (E i).lift) ∧
      ∀ (L : Fin u → FrameAtom C) (B : OwnEstimates W A L) (place : Slot → Fin u)
        (same : ∀ o, L (place o) = Y (operand o)), CommonFar A A.threshold →
        (∀ e e' i, (B.evaluation e i).lift = (B.evaluation e' i).lift) →
        (∀ i, (B.evaluation (place top) i).lift = (E i).lift) →
        ∀ G' : Fin u → PacketRequest m n k b → ℝ, (∀ e Q, Q.Refines (W.member e) →
          PacketLabelGrowth (A.withItems (W.items e)) (B.evaluation e) Q (G' e Q)) →
        (∀ o, G' (place o) = G (operand o)) →
        (∀ o, (need (operand o) S).Refines (W.member (place o))) →
        (∀ o i, CutoffSeedAgreement (evaluationCastCore (congrArg FrameAtom.core (same o)) (B.evaluation (place o) i))
          (src o i)) →
        (∀ o t ht, ((B.bounds (place o)).transition t ht).truncation.terms =
          (sourcePrefixTruncation (L (place o)).core.tree t.sign t.band t.prefixValues t.budget).terms) →
        (∀ e sign (α : PacketLabel m) (h : α.1 = Fin.last m),
          PacketRequest.NewLabel (L e).core (PacketRequest.empty W.controls.ordinary)
            { W.member e with ordinaryDomainRequirements := [] } sign α →
          closure W.controls.ordinary.larger ⊆ ((L e).core.coefficient sign (α.terminalExponent h)).domain) →
        ∃ (cut : RateThreshold m) (M : ListMember B cut Z S g), CommonFar A cut ∧
          (∀ d ∈ cut.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) ∧
          (∀ i, (M.evaluation i).lift = (E i).lift) ∧ (∀ i, CutoffSeedAgreement (M.evaluation i) (E i)) ∧
          (∀ t ht, (M.bounds.transition t ht).truncation =
            sourcePrefixTruncation Z.core.tree t.sign t.band t.prefixValues t.budget) ∧
          (match backgrounds with
          | none => ∀ l sign j t ht matchAt, (M.bounds.background_transition l sign j t ht matchAt).truncation =
              sourcePrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget
          | some o => ∀ l sign j t ht ht' matchAt, (M.bounds.background_transition l sign j t ht matchAt).truncation =
              moveCut (sameAtlas (L (place o)) Z)
                ((B.bounds (place o)).background_transition l sign j t ht' matchAt).truncation)

/-- Existing rules serve with reserve zero. Their other demand and reply
data are reused on the literal reading family. -/
def listRule_zero {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ}
    (rule : ListRule V L G Z g) : PreparedListRule V L G Z g where
  toDemandClosure := rule.toDemandClosure
  Slot := rule.Slot
  slots := rule.slots
  operand := rule.operand
  top := rule.top
  need := rule.need
  backgrounds := rule.backgrounds
  need_pays := rule.need_pays
  need_top := rule.need_top
  need_joins := rule.need_joins
  need_ceilings := rule.need_ceilings
  need_orders := rule.need_orders
  need_items := rule.need_items
  need_listItems := rule.need_listItems
  need_before := rule.need_before
  need_normalizations := rule.need_normalizations
  need_transitions := rule.need_transitions
  need_fits := rule.need_fits
  need_keeps := rule.need_keeps
  ordinary := rule.ordinary
  side := rule.side
  ceil := rule.ceil
  side_positive := rule.side_positive
  ceil_positive := rule.ceil_positive
  side_shape := rule.side_shape
  ceil_shape := rule.ceil_shape
  reserve _ := 0
  reserve_nonnegative _ := le_rfl
  reply := by
    intro u W ι S reference angular carried
    dsimp only
    intro side ceil seed
    let fit := refines_replyReference W.controls (reserve := 0) le_rfl
    let A := reference.weaken fit rfl
    exact rule.reply A
      (ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular)
      (CarriedFamily.weaken carried fit (fun _ => rfl)) S side ceil seed

#print axioms listRule_zero

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
