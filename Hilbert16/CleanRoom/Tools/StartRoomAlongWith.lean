import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.StartRoomAlong
import Hilbert16.CleanRoom.Tools.StartRoomWith
/-! # The start room along a clock at a constant and a power

The start room along a clock, with its constant and its power named. A start
room at the anchors, read along a strictly increasing clock, is a start room in
every floor of which a fixed multiple of a fixed power stays below the old floor
along the clock: the ball of the new floor lies in the ball of the old one.
Source: `05-elimination.tex:84–98,598–605,645–647`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Near the anchors of the end along a clock, the free room of the end contains
the ball of radius `c * σ ^ power`, once the old free inputs are fixed and the
retained free inputs stay in the free room of the start. -/
def Retention.StartRoomAlongWith {W U : Endpoint source} (q : Retention W U) (clock : ℕ → ℕ)
    (σ : ℕ → ℝ) (c : ℝ) (power : ℕ) : Prop :=
  ∀ᶠ a in atTop, ∀ u : Space U.k,
    dist u (U.field.freeInput (U.anchors.point (clock a))) < c * σ a ^ power →
    (∀ j, u (U.oldFree j) = U.field.freeInput (U.anchors.point (clock a)) (U.oldFree j)) →
    segment ℝ (fun j => U.field.freeInput (U.anchors.point (clock a)) (q.free j))
      (fun j => u (q.free j)) ⊆ W.field.core.freeDomain → u ∈ U.field.core.freeDomain

/-- The start room along a clock is the start room along it at some positive
constant and power. -/
theorem Retention.startRoomAlong_iff_with {W U : Endpoint source} (q : Retention W U) (clock : ℕ → ℕ)
    (σ : ℕ → ℝ) :
    q.StartRoomAlong clock σ ↔ ∃ (c : ℝ) (power : ℕ), 0 < c ∧ q.StartRoomAlongWith clock σ c power :=
  Iff.rfl

theorem Retention.StartRoomAlongWith.startRoomAlong {W U : Endpoint source} {q : Retention W U}
    {clock : ℕ → ℕ} {σ : ℕ → ℝ} {c : ℝ} {power : ℕ} (hc : 0 < c)
    (room : q.StartRoomAlongWith clock σ c power) : q.StartRoomAlong clock σ :=
  ⟨c, power, hc, room⟩

/-- A start room at the anchors, read along a strictly increasing clock, is a
start room in a floor `f` with `κ * f ^ L` below the old floor along the clock,
at the constant `c * κ ^ power` and the power `L * power`. -/
theorem Retention.StartRoomWith.along_power {W U : Endpoint source} {q : Retention W U} {σ : ℕ → ℝ}
    {c : ℝ} {power : ℕ} (room : q.StartRoomWith σ c power) (hc : 0 ≤ c) {clock : ℕ → ℕ}
    (strict : StrictMono clock) {f : ℕ → ℝ} {κ : ℝ} {L : ℕ} (hκ : 0 < κ)
    (nonneg : ∀ᶠ a in atTop, 0 ≤ f a) (lower : ∀ᶠ a in atTop, κ * f a ^ L ≤ σ (clock a)) :
    q.StartRoomAlongWith clock f (c * κ ^ power) (L * power) := by
  filter_upwards [strict.tendsto_atTop.eventually room, nonneg, lower] with a hr hf hl u hu old seg
  refine hr u ?_ old seg
  have base : 0 ≤ κ * f a ^ L := mul_nonneg hκ.le (pow_nonneg hf L)
  have le : (κ * f a ^ L) ^ power ≤ σ (clock a) ^ power := pow_le_pow_left₀ base hl power
  calc dist u (U.field.freeInput (U.anchors.point (clock a))) < c * κ ^ power * f a ^ (L * power) := hu
    _ = c * (κ * f a ^ L) ^ power := by rw [mul_pow, ← pow_mul, mul_assoc]
    _ ≤ c * σ (clock a) ^ power := mul_le_mul_of_nonneg_left le hc

#print axioms Retention.startRoomAlong_iff_with
#print axioms Retention.StartRoomAlongWith.startRoomAlong
#print axioms Retention.StartRoomWith.along_power

end Hilbert16.CleanRoom
