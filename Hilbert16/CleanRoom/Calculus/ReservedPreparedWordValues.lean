import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.ReservedNativeWordValues
import Hilbert16.CleanRoom.Calculus.ReservedPairedLabelValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowAnchorStates
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedPairedLabels
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelRoomChoice
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelValues
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.SuccessorFamilies
/-! # Finite word values on the prepared selected frames -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Filter Set Hilbert16.Blueprint Hilbert16.Separation JointGrowth JointGrowth.ReserveDraft
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- One word packet with its prepared selected answers and the datum on
those same plans and histories. The room and retest controls belong to
the selected chart. Source: `03-separation.tex:91–112,1236–1299`;
`04-calculus.tex:40–77,223–241,356–402,494–537`. -/
structure PreparedWindowWordFrame (core : PacketCore Tag F n b) (growth : PacketRequest m n k b → ℝ) where
  chart : ServedChart core
  near : Set (ComplexSpace n)
  service : RoomService chart near
  regime : PacketRegimeWitness core
  answers : PreparedScalarAnswers chart.carrier core growth
  first : PacketRequest m n k b → answers.Answer
  paid : ∀ R, PaysFiniteRequest R (answers.working (first R))
  joins : ∀ R, (answers.working (first R)).retainedJoins = R.retainedJoins
  within : ∀ R, (answers.working (first R)).ordinary.larger ⊆ near
  below : ∀ a, service.Below (answers.admission a)
  orderTen : ∀ R, 10 ≤ (answers.working (first R)).taylorOrder
  window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
    (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
    ∃ (depth : RayDepth chart.chart) (jets : ℕ),
      WindowServesRoomsWith chart.chart chart.mark chart.order chart.power near depth jets Q
  backgrounds : WindowBackgroundsIn chart.chart near chart.order
  datum : PacketData core
  planEq : (fun R => (answers.cuts (first R)).plan (paid R)) = datum.plan
  supplyEq : HEq (answers.windowHistoryStates first paid joins service regime within below).availability datum.pathSupply
  rateEq : datum.uniform_forward_anchors.rateConstant = 2
  growthEq : datum.uniform_forward_anchors.growthBound = growth
  certify : ∀ R (B : ControlledHistoryFamily datum R), datum.uniform_forward_anchors.certified R B ↔
    ∃ a : answers.Answer, answers.working a = R ∧ WindowTrackedFamily chart near growth B.family B.evaluation

set_option maxHeartbeats 4500000 in
/-- Each finite negative label reads the same prepared word frame.
Their paired value bounds combine on the exact word evaluations of the
original response. Source: `03-separation.tex:91–112,1211–1299`;
`04-calculus.tex:42–77,223–241,494–557`. -/
theorem exists_reservedNativeWordValues_of_preparedFrames (hm : 0 < m) (D : PacketData C)
    (positive : C.tree.array.IsPositive) (N : ℕ) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (growth : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ N} → PacketRequest m n k b → ℝ)
    (frames : ∀ w : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ N},
      PreparedWindowWordFrame ((retainedChain hm C D positive).packet w.val) (growth w))
    (marks : ∀ w, (frames w).chart.mark = mark)
    (carried : ∀ w {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι},
      D.carrier.Carries A → (frames w).chart.carrier.Carries A) :
    ReservedWordResponseValues hm D positive N mark := by
  let Dc := retainedChain hm C D positive
  refine exists_reservedWordValues_of_pairedLabels hm D positive N mark (fun w => (frames w).chart) marks carried ?_
  intro w key
  let P := frames w
  let req : PacketRequest m n k b := PacketRequest.empty (concentricRoom b one_pos)
  obtain ⟨ν, L₀, _, joins, labels⟩ := exists_labelExponents_room Dc N w.val req
  have joinless : L₀.retainedJoins = ∅ := by rw [joins]; rfl
  obtain ⟨negative, pre, child, fit⟩ := labels key
  obtain ⟨U, jets, side, ceil, opened, center, ceil0, reads⟩ :=
    exists_preparedPairedLabelValues P.answers P.first P.paid P.joins P.service P.regime P.within P.below
      P.window P.backgrounds P.orderTen P.planEq P.supplyEq P.rateEq P.growthEq P.certify
      (Dc.positive w.val) (ν key) negative L₀ (fit L₀ L₀.refines_refl) joinless key.sign
      key.band key.nonterminal (key.coefficients (Fin.last key.band.val)) child
  rw [pre, child_init_last] at reads
  exact ⟨U, jets, side, ceil, opened, center, ceil0, reads⟩

#print axioms exists_reservedNativeWordValues_of_preparedFrames

end Hilbert16.CleanRoom.Cleanup
