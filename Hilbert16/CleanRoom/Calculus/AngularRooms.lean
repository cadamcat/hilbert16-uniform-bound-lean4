import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.RealSquareAngularRead
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # One room of the angular estimates for every order

A request fixes its labels, uses, transitions and budgets before its orders. A derivative of higher order adds words,
not terminal labels, and the budget which gives the gap to the zero prefix does not depend on the order, so the
coefficient domains, and with them one ordinary room, are fixed before the orders. The backstep, the join ceilings and
the side weight add no terminal label either. The angular estimates then hold at a working request whose larger box
contains that room, for every request which keeps the labels and changes only the orders, the derivative words, the
backstep, the join ceilings and the side weight. Source: `03-separation.tex:91–98`; `04-calculus.tex:34–77,223–231,494–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A later request keeps the labels: the labels, retained joins, uses, transitions with their budgets,
normalizations, buffers, the room and its requirements are kept; the orders and the derivative words may grow, and
the backstep, the join ceilings and the side weight may change.
Source: `03-separation.tex:91–98`; `04-calculus.tex:34–50,223–231`. -/
def KeepsLabels (R R' : PacketRequest m n k b) : Prop :=
  R'.labels = R.labels ∧ R'.retainedJoins = R.retainedJoins ∧ R'.domainUses = R.domainUses ∧
    R.derivatives ⊆ R'.derivatives ∧ R'.transitions = R.transitions ∧ R'.normalizations = R.normalizations ∧
    R.jetOrder ≤ R'.jetOrder ∧ R.taylorOrder ≤ R'.taylorOrder ∧
    R'.angularBufferPowers = R.angularBufferPowers ∧ R'.safeIntervalLength = R.safeIntervalLength ∧
    R'.collarWindowConstant = R.collarWindowConstant ∧ R'.ordinary = R.ordinary ∧
    R'.ordinaryDomainRequirements = R.ordinaryDomainRequirements

/-- The real square demands of higher orders keep the labels of a lower one. -/
theorem squareRealJetDemand_keeps {n q : ℕ} {c : Space (n + q)} (R : PacketRequest m (n + q) k c) {d e : ℕ}
    (le : d ≤ e) : KeepsLabels (squareRealJetDemand R d) (squareRealJetDemand R e) :=
  ⟨rfl, rfl, rfl, squareRealJetDemand_derivatives_mono R le, rfl, rfl, max_le_max le le_rfl, le_rfl, rfl, rfl, rfl, rfl,
    rfl⟩

open Hilbert16.InversePackets.DatumEstimates in
/-- The angular estimates keep one room for every order: for each request a room is fixed, and every request which
keeps its labels is answered at a working request whose larger box contains the room.
Source: `03-separation.tex:91–98`; `04-calculus.tex:34–77,223–231,494–605`. -/
def TargetAngularRoomsAt (C : PacketCore Tag F n b) (datum : PacketData C)
    (continuation : RoomComplexPathSupply C datum) : Prop :=
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
    ∃ room : Set (ComplexSpace n), IsOpen room ∧ Blueprint.complexify b ∈ room ∧
      ∀ request' : PacketRequest m n k b, KeepsLabels request request' → OrdinaryRequirementsAtGerm request' →
        ∃ (demand prepared : PacketRequest m n k b) (cut : CleanupTruncations C request'),
          room ⊆ (datum.plan prepared).working.ordinary.larger ∧
            TargetAngularAnswer C datum continuation request' demand prepared cut

#print axioms squareRealJetDemand_keeps
#print axioms TargetAngularRoomsAt

end Hilbert16.CleanRoom
