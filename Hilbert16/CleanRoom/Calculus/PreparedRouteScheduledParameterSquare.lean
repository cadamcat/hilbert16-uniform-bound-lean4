import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledActiveSquare
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRecordColumn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayExternal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # Conditioning with one independent exogenous input -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open ContinuousLinearMap ScheduledComparedLift
open private ScheduledActiveRows.bounded_inverse from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledActiveSquare

namespace ScheduledParameterRows

variable {q : ℕ} {ξ : Fin (E.n+E.k)} (X : ScheduledParameterRows E q ξ)

def restricted := X.vary ∘L inl ℝ (Space q) ℝ

theorem unit_restricted : ‖X.restricted‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  change ‖X.vary (v, 0)‖ ≤ ‖v‖
  exact ((X.vary.le_of_opNorm_le X.unit _).trans_eq (one_mul _)).trans
    (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _) ])

variable {p : ScheduledPreparedPosition source (E.n+E.k)}
  (rows : Fin q → Fin (p.before.n+p.before.k)) (old : ∀ i, retainedRow p (rows i))

def square (old : ∀ i, retainedRow p (rows i)) : Lower E p q where
  rows := rows
  old := old
  vary := X.restricted
  unit := X.unit_restricted
  frozen v := X.frozen (v, 0)

def external (old : ∀ i, retainedRow p (rows i)) : (X.square rows old).External where
  vary := X.vary
  unit := X.unit
  frozen := X.frozen
  restrict _ := rfl

def projected (a : ℕ) := coordinateSelector rows ∘L fderiv ℝ p.input (E.anchors.point a)

include old in
theorem conditioned {ρ : ℕ → ℝ} {N : ℕ} {K : ℝ} (pos : 0 < K)
    (bound : ∀ᶠ a in atTop, 0 < ρ a ∧ ∀ v, ∃ d, ScheduledFrozen E d ∧ d ξ = 0 ∧
      projected (p := p) rows a d = v ∧ ‖d‖ ≤ K * (ρ a ^ N)⁻¹ * ‖v‖) :
    (X.square rows old).Conditioned ρ N := by
  refine ⟨K, pos, ?_⟩
  filter_upwards [bound] with a h
  refine ⟨h.1, ScheduledActiveRows.bounded_inverse (mul_nonneg pos.le (by have := h.1; positivity)) ?_⟩
  intro v
  obtain ⟨d, held, fixed, hit, size⟩ := h.2 v
  refine ⟨d ∘ X.rows, ?_, ?_⟩
  · have eq := X.restore held
    rw [fixed] at eq
    exact (congrArg (projected (p := p) rows a) eq).trans hit
  · exact ((pi_norm_le_iff_of_nonneg (norm_nonneg d)).mpr fun j => norm_le_pi_norm d (X.rows j)).trans size

include old in
/-- It suffices to find a tangent realizing the unit exogenous
variation with all physical rows fixed. The inverse of the
lower square then identifies the compensated record derivative.
Source: `05-elimination.tex:333–345,367–381,836–861,946–968`. -/
theorem accurate {ρ : ℕ → ℝ} {N t : ℕ} (conditioned : (X.square rows old).Conditioned ρ N)
    (direction : Space (p.before.n+p.before.k)) {K : ℝ} (pos : 0 < K)
    (tangent : ∀ᶠ a in atTop, ∃ d, ScheduledFrozen E d ∧ d ξ = 1 ∧
      projected (p := p) rows a d = 0 ∧ ∀ i, retainedRow p i →
        ‖fderiv ℝ p.input (E.anchors.point a) d i - direction i‖ ≤ K * ρ a ^ t) :
    (X.external rows old).Accurate direction ρ t := by
  obtain ⟨_, _, regular⟩ := conditioned
  let U := X.external rows old
  refine ⟨K, pos, ?_⟩
  filter_upwards [regular, tangent] with a h hd
  obtain ⟨d, held, fixed, hit, close⟩ := hd
  let v := scheduledCompensation (U.physical a)
  have inv : (U.physical a ∘L inl ℝ (Space q) ℝ).IsInvertible := by
    rw [U.lower]
    exact h.2.1
  have eq := X.restore held
  rw [fixed] at eq
  have comp : U.physical a (d ∘ X.rows, 1) = 0 :=
    (congrArg (projected (p := p) rows a) eq).trans hit
  have diff : inl ℝ (Space q) ℝ (v.1 - d ∘ X.rows) = v - (d ∘ X.rows, 1) := by
    apply Prod.ext
    · rfl
    · simp [v, scheduledCompensation]
  have zero : v.1 - d ∘ X.rows = 0 := by
    rw [← inv.inverse_apply_self (v.1 - d ∘ X.rows), comp_apply, diff, map_sub,
      scheduled_compensates _ inv, comp, sub_zero, map_zero]
  have actual : v = (d ∘ X.rows, 1) := Prod.ext (sub_eq_zero.mp zero) rfl
  change ∀ i, retainedRow p i → ‖fderiv ℝ p.input (E.anchors.point a) (X.vary v) i - direction i‖ ≤ _
  rw [actual, eq]
  exact close

end ScheduledParameterRows

#print axioms ScheduledParameterRows.unit_restricted
#print axioms ScheduledParameterRows.conditioned
#print axioms ScheduledParameterRows.accurate

end Hilbert16.CleanRoom.Route
