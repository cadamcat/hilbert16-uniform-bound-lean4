import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RetainedInputsInverse
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.InverseRecordImageCut
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.RoomAcross
/-! # Bounds with record accuracy from the clauses across the added free scales

At the anchor values of the old free inputs, the room across the added free
scales puts a power ball about the anchor into the domain, and the inverse
records across the added free scales bound the inverse records at every point
of that ball where the square is invertible; where it is not, the inverse is
zero. So the bounds without accuracy give the bounds with record accuracy on
the image ball of the record image powers.
Source: `05-elimination.tex:84–98,498–499,636–653,950–962`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} {C : Segment X I E} {L : Layout C e r}
  {ρ : ℕ → ℝ} {order : ℕ} {p : Powers}

/-- The bounds with record accuracy from the bounds without accuracy and the
two clauses across the added free scales at the same power. -/
theorem Bounds.accuracy_of_across (bounds : L.Bounds ρ order p none) (one : 1 ≤ order)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) {π precision : ℕ}
    (room : L.RoomAcrossAdded ρ π) (records : L.RecordsAcrossAdded ρ π precision) :
    L.Bounds ρ order (p.recordImage π) (some precision) := by
  refine bounds.record_accuracy_from_source one unit ?_
  obtain ⟨c₁, hc₁, ev₁⟩ := room
  obtain ⟨c₂, K, hc₂, hK, ev₂⟩ := records
  refine ⟨min c₁ c₂, K, lt_min hc₁ hc₂, hK, ?_⟩
  filter_upwards [ev₁, ev₂, unit] with i h₁ h₂ hu z hz
  have pos : 0 < min c₁ c₂ * ρ i ^ π := dist_nonneg.trans_lt (mem_ball.mp hz)
  have pnn : 0 ≤ ρ i ^ π := pow_nonneg hu.1.le _
  have le₁ : min c₁ c₂ * ρ i ^ π ≤ c₁ * ρ i ^ π := mul_le_mul_of_nonneg_right (min_le_left _ _) pnn
  have le₂ : min c₁ c₂ * ρ i ^ π ≤ c₂ * ρ i ^ π := mul_le_mul_of_nonneg_right (min_le_right _ _) pnn
  have z₁ : z ∈ ball (L.anchor i) (c₁ * ρ i ^ π) := ball_subset_ball le₁ hz
  have z₂ : z ∈ ball (L.anchor i) (c₂ * ρ i ^ π) := ball_subset_ball le₂ hz
  have box₁ : ∀ j, dist (L.frozenValue i j) (L.frozenValue i j) < c₁ * ρ i ^ π := fun j => by
    rw [dist_self]
    exact pos.trans_le le₁
  have box₂ : ∀ j, dist (L.frozenValue i j) (L.frozenValue i j) < c₂ * ρ i ^ π := fun j => by
    rw [dist_self]
    exact pos.trans_le le₂
  have dom : L.assembleAt (L.frozenValue i) z ∈ E.field.core.realDomain :=
    h₁ _ (fun _ => rfl) box₁ z z₁
  refine ⟨dom, ?_⟩
  by_cases inv : (fderiv ℝ (L.squareAt (L.frozenValue i)) z).IsInvertible
  · exact h₂ _ (fun _ => rfl) box₂ z z₂ dom inv
  · have zero : (fderiv ℝ (L.square i) z).inverse = 0 := inverse_of_not_isInvertible inv
    rw [zero, zero_comp, comp_zero, norm_zero]
    exact mul_nonneg hK.le (pow_nonneg hu.1.le _)

#print axioms Bounds.accuracy_of_across

end Hilbert16.CleanRoom.Layout
