import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.CopiedStartRoom
/-! # The start room along a clock

The start room of a retention, read only at the anchors of its end along a
clock and with the floor read along the same clock, as the power room of an
active block is read (`05-elimination.tex:84–98,645–647`). The start room is
the start room along the identity clock, a start room passes to every strictly
increasing clock, and the identity retention has a start room in every floor:
its segment of retained free inputs ends at the point itself.
Source: `05-elimination.tex:84–98,598–605,645–647`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Near the anchors of the end along a clock, the free room of the end contains
the power ball of the floor read along the clock, once the old free inputs are
fixed and the retained free inputs stay in the free room of the start. -/
def Retention.StartRoomAlong {W U : Endpoint source} (q : Retention W U) (clock : ℕ → ℕ)
    (σ : ℕ → ℝ) : Prop :=
  ∃ (c : ℝ) (power : ℕ), 0 < c ∧ ∀ᶠ a in atTop, ∀ u : Space U.k,
    dist u (U.field.freeInput (U.anchors.point (clock a))) < c * σ a ^ power →
    (∀ j, u (U.oldFree j) = U.field.freeInput (U.anchors.point (clock a)) (U.oldFree j)) →
    segment ℝ (fun j => U.field.freeInput (U.anchors.point (clock a)) (q.free j))
      (fun j => u (q.free j)) ⊆ W.field.core.freeDomain → u ∈ U.field.core.freeDomain

/-- The start room is the start room along the identity clock. -/
theorem Retention.startRoomAlong_id {W U : Endpoint source} (q : Retention W U) (σ : ℕ → ℝ) :
    q.StartRoomAlong id σ ↔ q.StartRoom σ := Iff.rfl

/-- A start room is read along every strictly increasing clock. -/
theorem Retention.StartRoom.along {W U : Endpoint source} {q : Retention W U} {σ : ℕ → ℝ}
    (room : q.StartRoom σ) {clock : ℕ → ℕ} (hc : StrictMono clock) :
    q.StartRoomAlong clock (σ ∘ clock) := by
  obtain ⟨c, power, hc0, ev⟩ := room
  exact ⟨c, power, hc0, hc.tendsto_atTop.eventually ev⟩

/-- A start room along a clock is read along every later strictly increasing
clock. -/
theorem Retention.StartRoomAlong.comp {W U : Endpoint source} {q : Retention W U} {clock : ℕ → ℕ}
    {σ : ℕ → ℝ} (room : q.StartRoomAlong clock σ) {v : ℕ → ℕ} (hv : StrictMono v) :
    q.StartRoomAlong (clock ∘ v) (σ ∘ v) := by
  obtain ⟨c, power, hc0, ev⟩ := room
  exact ⟨c, power, hc0, hv.tendsto_atTop.eventually ev⟩

/-- The identity retention has a start room along every clock in every floor. -/
theorem Retention.identity_startRoomAlong (X : Endpoint source) (clock : ℕ → ℕ) (σ : ℕ → ℝ) :
    (Retention.identity X).StartRoomAlong clock σ :=
  ⟨1, 0, one_pos, Eventually.of_forall fun _ u _ _ seg => seg (right_mem_segment ℝ _ u)⟩

/-- The identity retention has a start room in every floor. -/
theorem Retention.identity_startRoom (X : Endpoint source) (σ : ℕ → ℝ) :
    (Retention.identity X).StartRoom σ :=
  Retention.identity_startRoomAlong X id σ

#print axioms Retention.StartRoom.along
#print axioms Retention.StartRoomAlong.comp
#print axioms Retention.identity_startRoomAlong
#print axioms Retention.identity_startRoom

end Hilbert16.CleanRoom
