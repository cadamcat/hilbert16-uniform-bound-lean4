import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.RawPackets.ChartCohortResponses
import Hilbert16.RawPackets.ChartFrameCohortSource
import Hilbert16.RawPackets.JointFrameCore
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Transfers
import Hilbert16.RawPackets.Pending.JointFramePlannedSeeds
/-! # Admission of controlled chart families by a joint frame

The exact room-predicate pullback admits every controlled family in the chart
rooms at the selected working request.
Source: `04-calculus.tex:48–77,110–122`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}

private theorem chartAdmission_transport
    {C₁ C₂ : PacketCore (FlagLift F) F n b}
    {P₁ : ∀ R : PacketRequest m n k b, PlannedPacketRequest C₁ R}
    {P₂ : ∀ R : PacketRequest m n k b, PlannedPacketRequest C₂ R}
    {rooms₁ : ∀ (R : PacketRequest m n k b) (ι : Type),
      ControlledPacketTests F b (P₁ R).working ι → Prop}
    {rooms₂ : ∀ (R : PacketRequest m n k b) (ι : Type),
      ControlledPacketTests F b (P₂ R).working ι → Prop}
    (hc : C₁ = C₂) (hp : HEq P₁ P₂) (hr : HEq rooms₁ rooms₂)
    (h : ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (P₂ R).working ι),
      (∀ i, ChartTestRooms E (T.test i)) → rooms₂ R ι T) :
    ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (P₁ R).working ι),
      (∀ i, ChartTestRooms E (T.test i)) → rooms₁ R ι T := by
  subst C₁
  have hp' : P₁ = P₂ := eq_of_heq hp
  subst P₁
  have hr' : rooms₁ = rooms₂ := eq_of_heq hr
  subst rooms₁
  exact h

private theorem chartRoomEquivalence_transport
    {C₁ C₂ : PacketCore (FlagLift F) F n b}
    {P₁ : ∀ R : PacketRequest m n k b, PlannedPacketRequest C₁ R}
    {P₂ : ∀ R : PacketRequest m n k b, PlannedPacketRequest C₂ R}
    {rooms₁ : ∀ (R : PacketRequest m n k b) (ι : Type),
      ControlledPacketTests F b (P₁ R).working ι → Prop}
    {rooms₂ : ∀ (R : PacketRequest m n k b) (ι : Type),
      ControlledPacketTests F b (P₂ R).working ι → Prop}
    (hc : C₁ = C₂) (hp : HEq P₁ P₂) (hr : HEq rooms₁ rooms₂)
    (h : ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (P₂ R).working ι),
      rooms₂ R ι T ↔ ∀ i, ChartTestRooms E (T.test i)) :
    ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (P₁ R).working ι),
      rooms₁ R ι T ↔ ∀ i, ChartTestRooms E (T.test i) := by
  subst C₁
  have hp' : P₁ = P₂ := eq_of_heq hp
  subst P₁
  have hr' : rooms₁ = rooms₂ := eq_of_heq hr
  subst rooms₁
  exact h

/-- The exact admission pullback of the joint packet is the chart-room
predicate on its actual controlled tests. Rerooming retains the test
geometry and chart determinations.
Source: `04-calculus.tex:48–77,95–100,110–122`. -/
theorem jointFrame_familyRooms_iff_chartRooms
    {a₀ : ℕ} {K₀ : ScalarKernel a₀} {model₀ : PrimitiveCertificate K₀}
    {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V) {array : PairedArray m n b}
    (source : ChartFrameCohortSource Q₀ array) {β : Type} [Finite β]
    (member : β → PacketCore (FlagLift F) F n b)
    (Q : ChartFramePacket A₀ word₀ E V)
    (hcore : letI := Fintype.ofFinite β; Q.core = jointFrameCore Q₀.core member)
    (provenance : JointFramePlanProvenance Q₀ member Q) :
    ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (Q.data.plan R).working ι),
      Q.data.familyRooms R ι T ↔ ∀ i, ChartTestRooms E (T.test i) := by
  classical
  letI := Fintype.ofFinite β
  have hbase : ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (Q₀.data.plan R).working ι),
      Q₀.data.familyRooms R ι T ↔ ∀ i, ChartTestRooms E (T.test i) := by
    obtain ⟨X, hc, hp, hr, _⟩ := source
    exact chartRoomEquivalence_transport hc hp hr (fun _ _ _ => Iff.rfl)
  obtain ⟨p, rooms, side, small, large, hp, hr⟩ := provenance
  apply chartRoomEquivalence_transport hcore hp hr
  intro R ι T
  exact hbase (raiseRequestJetOrder R p) ι (reroomFamilyDown T (large R))

/-- A joint packet with the source's exact admission pullback admits every
controlled chart-room family. Rerooming changes ordinary guards and side
weights, while retaining the test geometry and chart determinations.
Source: `04-calculus.tex:48–77,95–100,110–122`. -/
theorem jointFrame_admits_chartRooms
    {a₀ : ℕ} {K₀ : ScalarKernel a₀} {model₀ : PrimitiveCertificate K₀}
    {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V) {array : PairedArray m n b}
    (source : ChartFrameCohortSource Q₀ array) {β : Type} [Finite β]
    (member : β → PacketCore (FlagLift F) F n b)
    (Q : ChartFramePacket A₀ word₀ E V)
    (hcore : letI := Fintype.ofFinite β; Q.core = jointFrameCore Q₀.core member)
    (provenance : JointFramePlanProvenance Q₀ member Q) :
    ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (Q.data.plan R).working ι),
      (∀ i, ChartTestRooms E (T.test i)) → Q.data.familyRooms R ι T :=
  fun R ι T => (jointFrame_familyRooms_iff_chartRooms Q₀ source member Q hcore provenance R ι T).2

#print axioms jointFrame_familyRooms_iff_chartRooms

end Hilbert16.RawPackets
