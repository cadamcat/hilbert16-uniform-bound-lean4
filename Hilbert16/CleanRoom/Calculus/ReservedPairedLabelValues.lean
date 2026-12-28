import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.ReservedWindowLabelValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootLifts
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.FirstLeafRootRequest
/-! # A reserved negative label on a prepared evaluation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Filter Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {P : OwnAnswers V growth}
  {service : RoomService V near} {regime : PacketRegimeWitness C} {within : P.FirstRoomsIn service}

/-- The selected controls serve a label of a prepared evaluation at the
same physical points as the seed. The level is common to the family.
Source: `03-separation.tex:91–112,1236–1287`; `04-calculus.tex:46–77,504–537`. -/
def ReservedPairedLabelValues (V : ServedChart C) (U : Set (ComplexSpace n))
    (jets : ℕ) (side : ℝ) (ceiling : Fin m → ℝ) (sign : Bool) (p : Fin m) (label : PacketLabel m) : Prop :=
  ∀ (W : PacketRequest m n k b), jets ≤ W.jetOrder → jets ≤ W.taylorOrder →
    side ≤ W.minimumSideWeight → (∀ j, W.maximumJoinEpsilon j ≤ ceiling j) → W.ordinary.larger ⊆ U →
    ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (marks : ι → Bool → Fin m → Tag)
      (controls : FamilyControls m), A.WithinWindowControls controls → V.carrier.Carries A →
      (∀ i, marks i = V.mark (A.test i).path.freeLog) →
      ∀ {W' : PacketRequest m n k b} (B : ControlledPacketTests F b W' ι) (E : ∀ i, PacketEvaluation C (B.test i)),
        (∀ i, (A.test i).SameInputs (B.test i)) → (∀ i, marks i = (E i).lift) →
        (∀ i, ((B.test i).geometry.room sign p).domain ⊆ ((A.test i).geometry.room sign p).domain) →
        (∀ i u, ((B.test i).geometry.room sign p).start < u → ((A.test i).geometry.room sign p).start < u →
          ((B.test i).geometry.room sign p).side u = ((A.test i).geometry.room sign p).side u) →
        ∀ H₀ : RateThreshold m, (∀ i, (B.test i).admittedRegion H₀ sign p .fringe ⊆ (E i).domain sign label) →
        ∃ q : ℕ, LabelValueDecayInnerPastPowerFrom B E sign p label
          (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) 2 (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1)
          (leafThreshold H₀ q) (fun i => (A.test i).workingAnchor - W.backstep) (q : ℝ)

namespace OwnAnswers

local notation "H" => (P.windowTrackedHistories service regime within)

set_option maxHeartbeats 4500000 in
/-- The fitted first answer fixes the room and finite controls for a
prepared evaluation of the earlier child. Its actual certified donor is
read on the family's cofinal points.
Source: `03-separation.tex:91–112,1211–1299,1335–1427`; `04-calculus.tex:40–77,494–537`. -/
theorem exists_reservedPairedLabelValues
    (laterFamilies : (H).LaterFamilies) (targets : (H).TargetFamilies) (probes : (H).ProbesAndAims)
    (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (positive : C.tree.array.IsPositive) (ν : Retest.FlagExponent m)
    (negative : ∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0)
    (R₀ : PacketRequest m n k b) (fits : ChainRootFitsAt C R₀ ν) (joinless : R₀.retainedJoins = ∅)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (c : ℝ)
    (hc : c ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (window : ∀ bound : ℕ,
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling bound j) →
        ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) (orders : ∀ R, 10 ≤ (P.plan R).working.taylorOrder) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceiling : Fin m → ℝ),
      IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceiling j) ∧
      ReservedPairedLabelValues V U jets side ceiling sign p (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) c) := by
  let ask := firstLeafRootRequest F R₀ (exponentCoordinates m ν)
  let a := P.first ask
  let U := (P.answers.working a).ordinary.smaller
  obtain ⟨jets, side, ceiling, width, ceil0, lift⟩ :=
    windowLiftsAlong_first_withGeometry P service regime within window backgrounds orders ask
  refine ⟨U, jets, side, ceiling, (P.answers.working a).ordinary.smaller_open,
    (P.answers.working a).ordinary.contains_germ, ceil0, ?_⟩
  intro W jet taylor weight angles roomFit ι A marks controls admitted carried marked W' B E same lifts domains sides H₀ covers
  have liftAt := lift W jet taylor weight angles roomFit ι A marks controls admitted carried marked
  exact labelValueDecayInnerPastPower_of_reservedWindow laterFamilies targets probes order coherence positive ν negative
    R₀ fits joinless p hp c hc window backgrounds A marks side width Subset.rfl liftAt
    B E same lifts H₀ sign domains sides covers

#print axioms exists_reservedPairedLabelValues

end OwnAnswers

end Hilbert16.CleanRoom.JointGrowth
