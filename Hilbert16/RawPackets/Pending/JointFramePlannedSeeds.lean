import Batteries.Tactic.OpenPrivate
import Hilbert16.OneRateLayers.PathSupply.Pending.PathSupplyFreeRules
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeForwardFamilies
import Hilbert16.RawPackets.Pending.JointChartFramePacket.JointControlledCoverage
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SeedFamily
import Hilbert16.RawPackets.Pending.JointChartFramePacket.JointFamilyCoverage
/-! # Planned seeds of a finite joint chart frame

The context is chosen after the finite collection of chart packets. On a planned
controlled family, one response supplies the chart rooms and the evaluations of
the context and every member on the same lifts.
Source: `03-separation.tex:78–112`; `04-calculus.tex:46–77,90–158`;
`11-counting.tex:838–871`.
-/

noncomputable section

namespace Hilbert16.RawPackets

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {Cr : RealFlagCoordinates F n b} {E : OneRateLayers.FlagChartExtension Cr}

/-- Planned evaluations of the context and a collection of member cores. The
response is chosen before all members; all evaluations use that response's
tests and lifts. The response may be selected from a strengthened producer,
without identifying it with a choice from a weaker existence assertion.
Source: `03-separation.tex:78–112`; `04-calculus.tex:46–77,90–158`. -/
def FrameCohortPlannedSeeds {C : PacketCore (OneRateLayers.FlagLift F) F n b}
    (hE : FlagChartRegular E) (D : PacketData C) {β : Type}
    (member : β → PacketCore (OneRateLayers.FlagLift F) F n b) : Prop :=
  ∀ (R : PacketRequest m n k b) (κ : Type)
    (A : ControlledPacketTests F b (D.plan R).working κ),
    A.Covers (D.plan R).comparisons → D.familyRooms R κ A →
    ∀ seed : ∀ i, PacketFlagEvaluation C (A.test i),
    ∃ response : FlagPacketResponse A seed,
      (∀ i, OneRateLayers.ChartTestRooms E (response.family.test i)) ∧
      (∀ i, ChartFrameBackgroundEvaluation E hE (response.evaluation i)) ∧
      ∀ c : β,
        ∃ evaluation : ∀ i, PacketEvaluation (member c) (response.family.test i),
          (∀ i, ChartFrameBackgroundEvaluation E hE (evaluation i)) ∧
          ∀ i sign j, (evaluation i).lift sign j = (response.evaluation i).lift sign j

/-- The joint context keeps a raised and reroomed base plan, and its room
predicate is exactly the pullback of the base predicate along that rerooming.
Source: `04-calculus.tex:46–77`; `11-counting.tex:838–871`. -/
def JointFramePlanProvenance
    {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr}
    {word₀ : List (Fin a₀)} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V) {β : Type} [Finite β]
    (member : β → PacketCore (OneRateLayers.FlagLift F) F n b)
    (Q : ChartFramePacket A₀ word₀ E V) : Prop :=
  letI := Fintype.ofFinite β
  ∃ (p : ℕ) (rooms : PacketRequest m n k b → OrdinaryRoom n b)
    (side : PacketRequest m n k b → ℝ)
    (small : ∀ R, (rooms R).smaller ⊆ (raisePlan p Q₀.data.plan R).working.ordinary.smaller)
    (large : ∀ R, (rooms R).larger ⊆ (raisePlan p Q₀.data.plan R).working.ordinary.larger),
    HEq Q.data.plan
      (fun R => roomPlan Q₀.core member R (raisePlan p Q₀.data.plan R)
        (rooms R) (small R) (large R) (side R)) ∧
    HEq Q.data.familyRooms
      (fun (R : PacketRequest m n k b) (κ : Type)
        (A : ControlledPacketTests F b
          (reroom (raisePlan p Q₀.data.plan R).working (rooms R) (side R)) κ) =>
        Q₀.data.familyRooms (OneRateLayers.raiseRequestJetOrder R p) κ
          (reroomFamilyDown A (large R)))

end Hilbert16.RawPackets
