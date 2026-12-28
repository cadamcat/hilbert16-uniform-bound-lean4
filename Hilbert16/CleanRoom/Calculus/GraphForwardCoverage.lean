import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketRealControls.PacketSourceAdmission
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagCalculus.TrialReference
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Square
import Hilbert16.RequestRooms.AngularRooms
/-! # Forward coverage of the selected regular graph -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {system : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom system} {branch : RealOrdinaryBranch room.problem}

/-- The selected late part of the actual band is read using its original
rate comparisons. Source: `04-calculus.tex:46–77,795–855,889–939`. -/
structure ComparisonSample {R : PacketRequest m n k b} {ι : Type}
    (tests : ControlledPacketTests F b R ι) (far : RateThreshold m) (start : ι → ℝ) where
  index : ι
  sign : Bool
  band : Fin m
  point : ℂ
  in_band : point ∈ usablePacketBand (tests.test index) sign band
  positive_height : 0 < signedHeight sign point
  after_start : start index < point.re
  ready : tests.threshold.Ready (tests.test index).path point.re
  farther : far.Ready (tests.test index).path point.re

/-- Before the comparison targets are prescribed, retain an old flag
evaluation along each actual real reference path. Its first-band mark
is the old real mark on that branch. Source: `04-calculus.tex:795–819,839–855`. -/
def OldComparisonFlagSeed {R : PacketRequest m n k b} {ι : Type}
    (tests : ControlledPacketTests F b R ι)
    (reference : RealImplicitReferenceFamily system room.problem branch tests)
    {request : PacketRequest m (n + q) k (Fin.append b u)}
    (oldTests : ι → PacketTest F (n + q) (Fin.append b u) request)
    (flags : ∀ i, PacketFlagEvaluation system.context (oldTests i)) : Prop :=
  (∀ i, (oldTests i).path = (tests.test i).path) ∧
  ∀ i sign t, max (reference.start i) (oldTests i).workingAnchor < t →
    (flags i).lift sign system.context.firstBand =
      system.context.realLift (realOrdinaryGraphInput (packetRealSourcePath (tests.test i) t)
        (branch.value (packetRealSourcePath (tests.test i) t)))

/-- Select the actual graph determinations on the whole forward part of
one controlled family. A band has one retained mark along each member.
The real ends of the first-band determinations belong to the same
retained real branch. Source: `04-calculus.tex:839–855,905–939,998–1004`. -/
def GraphFamilyCoverage (graph : LiftedImplicitGraph system room branch)
    {R : PacketRequest m n k b} {ι : Type} (tests : ControlledPacketTests F b R ι)
    {oldRequest : PacketRequest m (n + q) k (Fin.append b u)}
    {oldTests : ι → PacketTest F (n + q) (Fin.append b u) oldRequest}
    (flags : ∀ i, PacketFlagEvaluation system.context (oldTests i))
    (far : RateThreshold m) (start : ι → ℝ) : Prop :=
  ∃ marks : ι → Bool → Fin m → graph.Lift,
    (∀ i sign band, graph.erase (marks i sign band) = (flags i).lift sign band) ∧
    (∀ i sign t, start i < t →
      marks i sign system.context.firstBand = graph.realLift (packetRealSourcePath (tests.test i) t)) ∧
    ∀ a : ComparisonSample tests far start,
      Nonempty (VectorRepresentativeAt (graph.atDepth a.sign a.band.castSucc)
        (marks a.index a.sign a.band) ((tests.test a.index).input a.point))

/-- Before later chart operations, keep the forward coverage of the
selected graph on all its admitted tests. The identifying order is
fixed before the later finite request and working Taylor order.
Source: `04-calculus.tex:825–855,905–939,998–1004`. -/
def GraphForwardCoverage (graph : LiftedImplicitGraph system room branch) : Prop :=
  ∃ identify : ℕ, ∀ (request : PacketRequest m n k b) (N : ℕ), identify < N →
    ∃ plan : QuantitativePacketPlan request, identify ≤ plan.working.jetOrder ∧
      N + request.jetOrder + 2 ≤ plan.working.jetOrder ∧
      ∀ (ι : Type) (tests : ControlledPacketTests F b plan.working ι),
        tests.Covers plan.comparisons → tests.InAngularRooms →
        OrdinaryTaylorControl tests plan.working.taylorOrder →
        PacketSourceAdmission graph.realDomain tests →
        ∀ (reference : RealImplicitReferenceFamily system room.problem branch tests)
          (oldRequest : PacketRequest m (n + q) k (Fin.append b u))
          (oldTests : ι → PacketTest F (n + q) (Fin.append b u) oldRequest)
          (flags : ∀ i, PacketFlagEvaluation system.context (oldTests i)),
        OldComparisonFlagSeed tests reference oldTests flags →
        ∃ (far : RateThreshold m) (start : ι → ℝ),
          (∀ i, max ((tests.test i).workingAnchor) (max (reference.start i)
              (oldTests i).workingAnchor) ≤ start i) ∧
          (∀ i t, start i < t → packetRealSourcePath (tests.test i) t ∈ graph.realDomain) ∧
          (∀ e ∈ far.comparisons, ∃ d ∈ tests.threshold.comparisons, e.1 = d.1) ∧
          GraphFamilyCoverage graph tests flags far start

#print axioms OldComparisonFlagSeed
#print axioms GraphForwardCoverage

end Hilbert16.CleanRoom
