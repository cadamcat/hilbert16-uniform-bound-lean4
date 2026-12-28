import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.CopiedStartRoom
/-! # The start room at a given constant and power

The start room of a comparison with its constant and its power named. A
calculation which moves the hits of the start by a power of a scale needs the
power of the room to choose its accuracy, so the power is kept visible. A lift
request reads its start room in this form, bounded below by a power of the
promoted scale, with its ambient hit closer to the reference anchor than the
promoted scale to a power beyond the room: the records of the center hit
differ from those of the reference anchor by the record error of the member.
Source: `05-elimination.tex:389–400,636–673,984–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Near the anchors of the start, its free room contains the ball of radius
`c * σ ^ power` of the star condition. -/
def Retention.StartRoomWith {W U : Endpoint source} (q : Retention W U) (σ : ℕ → ℝ) (c : ℝ)
    (power : ℕ) : Prop :=
  ∀ᶠ a in atTop, ∀ u : Space U.k,
    dist u (U.field.freeInput (U.anchors.point a)) < c * σ a ^ power →
    (∀ j, u (U.oldFree j) = U.field.freeInput (U.anchors.point a) (U.oldFree j)) →
    segment ℝ (fun j => U.field.freeInput (U.anchors.point a) (q.free j)) (fun j => u (q.free j)) ⊆
      W.field.core.freeDomain → u ∈ U.field.core.freeDomain

/-- The start room is the start room at some positive constant and power. -/
theorem Retention.startRoom_iff_with {W U : Endpoint source} (q : Retention W U) (σ : ℕ → ℝ) :
    q.StartRoom σ ↔ ∃ (c : ℝ) (power : ℕ), 0 < c ∧ q.StartRoomWith σ c power := Iff.rfl

theorem Retention.StartRoomWith.startRoom {W U : Endpoint source} {q : Retention W U} {σ : ℕ → ℝ}
    {c : ℝ} {power : ℕ} (hc : 0 < c) (room : q.StartRoomWith σ c power) : q.StartRoom σ :=
  ⟨c, power, hc, room⟩

namespace LiftRequest

variable {e r : ℕ} {X I Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e r}

/-- The start room of the request at a power, bounded below by a power of the
promoted scale; the calibration accurate to a power beyond that room past the
threshold, and the ambient hit closer to the reference anchor than the promoted
scale to that power.
Source: `05-elimination.tex:389–400,636–673,984–1015`. -/
def NearStartRoom (R : LiftRequest X I L) (threshold : ℕ) : Prop :=
  ∃ (σ : ℕ → ℝ) (c₀ : ℝ) (p₀ : ℕ), 0 < c₀ ∧ R.retention.StartRoomWith σ c₀ p₀ ∧
    ∃ (κ : ℝ) (N : ℕ), 0 < κ ∧
      (∀ᶠ a in atTop, min 1 (κ * R.ambientReferenceTransverse a ^ N) ≤ σ a) ∧
      R.CalibratedAt (threshold + (N * p₀ + 1)) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in atTop,
        dist (R.ambientHit t) (I.anchors.point (R.referenceIndex t)) ≤ K * R.referenceTransverse t ^ (N * p₀ + 1)

end LiftRequest

end Hilbert16.CleanRoom
