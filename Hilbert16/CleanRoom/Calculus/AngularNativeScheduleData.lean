import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularCappedScalarLater
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.AngularPreparedNativeWindowDatum
import Hilbert16.CleanRoom.Calculus.AngularScheduledWindowFit
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedRootRead
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
import Hilbert16.CleanRoom.Tools.JointLawWindowLiftReference
import Hilbert16.Retest.PrefixSupport
/-! # Native histories for the fitted negative-label schedule

The history data concern one literal finite list calculation in its
selected room. The marked estimate uses those data at the same angles
and working cuts. Source: 03-separation.tex:91–112,142–147,1211–1287;
04-calculus.tex:42–77,504–537,795–817.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Cleanup

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {V : ServedChart K} {L : Fin v → FrameAtom K}
  {G : Fin v → PacketRequest m n k b → ℝ}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

/-- The exact bounded states of the finite schedule belong to one
native datum, with its certification on the reached families. -/
def FittedScheduleHistoryStore (V : ServedChart C) (near : Set (ComplexSpace n))
    (P : PreparedScalarAnswers V.carrier C growth) (seed : P.Answer)
    {ell : Space m} {p : Fin m} {a : ℝ} (schedule : PreparedNegativeLabelSchedule P seed ell p a)
    (depth : RayDepth V.chart) (jets : ℕ) :
    Prop :=
  ∃ D : PacketData C, TrackedCertificatesOnTails V near D growth ∧
    (∀ h ∈ schedule.answers, [] ∈ (P.working h).derivatives → RecordedCutoffContinuation V near D P h) ∧
    ∃ (side lead : ℝ) (need : ℕ) (lag : ℝ), 0 ≤ lead ∧
      WindowServesRoomsAt V.chart V.mark V.order V.power near depth jets (P.admission seed) side lead ∧
      ∀ {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
        {carried : V.Carries A} {s : ℝ} {s0 : 0 < s}, WindowLiftReference depth A carried s0 →
        W.ordinary.larger ⊆ (P.admission seed).ordinary.smaller → side ≤ W.minimumSideWeight →
        (∀ j, 4 * W.maximumJoinEpsilon j ≤ (P.admission seed).maximumJoinEpsilon j) →
        need ≤ W.jetOrder → need ≤ W.taylorOrder → (∀ i, (A.test i).geometry.bufferPower ≤ 8) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - W.backstep)) →
        ∀ marks : ι → Bool → Fin m → Tag, (∀ i, marks i = V.mark (A.test i).path.freeLog) →
        CofinalWindowSeedsWithControls D.pathSupply D.uniform_forward_anchors.rateConstant V near growth
          A marks (P.working seed) (s + lag) side (D.uniform_forward_anchors.certified (P.working seed))

/-- Fitted schedules of a selected occurrence on its marked chart have
the corresponding history store. -/
def PreparedListAnswers.FittedNativeHistoryStores (S : PreparedListAnswers V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (chart : ServedChart (L e).core) (room : chart.carrier.room = V.carrier.room)
    (background : chart.carrier.background = V.carrier.background)
    (power : chart.carrier.sidePower = V.carrier.sidePower) (depth : RayDepth chart.chart) : Prop :=
  ∀ (near : Set (ComplexSpace n)) (O : OrdinaryRoom n b) (jets : ℕ) (cap : Fin m → ℝ)
    (positive : ∀ j, 0 < cap j),
    let original := S.scalar (X := V.carrier) shape rfl e
    let scalar := original.withCarrier chart.carrier room background power
    let cutoffs := fun a ε => original.withCarrier_cutoffs chart.carrier room background power
      (S.scalar_cutoffs shape e a ε)
    let P := scalar.withAngularCap (shape e) cutoffs cap positive
    ∀ (seed : P.Answer) (ell : Space m) (p : Fin m) (a : ℝ)
      (schedule : PreparedNegativeLabelSchedule P seed ell p a),
      RealNeighbourhood chart.chart near → O.larger ⊆ near →
      (P.working seed).retainedJoins = ∅ → 10 ≤ (P.admission seed).taylorOrder →
      (∀ h ∈ schedule.answers, (P.working h).ordinary = O ∧
        WindowServesRoomsWith chart.chart chart.mark chart.order chart.power near depth jets (P.admission h)) →
      FittedScheduleHistoryStore chart near P seed schedule depth jets

/-- One finite negative-label calculation on the selected occurrence.
Its numerical work uses the charts of the literal prepared answers,
and its histories already belong to a common datum. -/
def PreparedListAnswers.CertifiedNegativeLabelSchedule (S : PreparedListAnswers V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (chart : ServedChart (L e).core) (room : chart.carrier.room = V.carrier.room)
    (background : chart.carrier.background = V.carrier.background)
    (power : chart.carrier.sidePower = V.carrier.sidePower) (p : Fin m) (α : Space (p.val + 1)) : Prop :=
  ∃ ν : Retest.FlagExponent m,
    let ell := exponentCoordinates m ν
    (∃ j : Fin m, (∀ i < j, ell i = 0) ∧ ell j < 0) ∧
      prefixCoefficients ell p = Fin.init α ∧
      α (Fin.last p.val) ∈ earlierChildSet (L e).core p ell (ell p) ∧
      ∃ (near : Set (ComplexSpace n)) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j),
        let original := S.scalar (X := V.carrier) shape rfl e
        let scalar := original.withCarrier chart.carrier room background power
        let cutoffs := fun a ε => original.withCarrier_cutoffs chart.carrier room background power
          (S.scalar_cutoffs shape e a ε)
        let P := scalar.withAngularCap (shape e) cutoffs cap positive
        ∃ (seed : P.Answer) (schedule : PreparedNegativeLabelSchedule P seed ell p (α (Fin.last p.val)))
          (depth : RayDepth chart.chart) (jets : ℕ),
          RealNeighbourhood chart.chart near ∧ (P.admission seed).ordinary.larger ⊆ near ∧
          WindowBackgroundsIn chart.chart near chart.order ∧ (P.working seed).retainedJoins = ∅ ∧
          FittedScheduleHistoryStore chart near P seed schedule depth jets

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
