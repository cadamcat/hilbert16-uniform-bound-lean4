import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterIndependent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterSquare
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayExternal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixAnalytic
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
/-! # Physical rows of a lower chart with one parameter -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

open Hilbert16.FlagSequences ScheduledComparedLift


variable {q : ℕ} (S : Rows V q) {ξ : Fin (E.n+E.k)} (X : ScheduledParameterRows E q ξ)

open ContinuousLinearMap

def parameterSquare := R.square S X.restricted X.unit_restricted (fun v => X.frozen (v, 0))

def parameterColumn : (R.parameterSquare S X).External where
  vary := X.vary
  unit := X.unit
  frozen := X.frozen
  restrict _ := rfl

theorem covers_parameter : Covers (R := R) (R.parameterSquare S X) :=
  R.covers_square S _ _ _

theorem projected (a : ℕ) :
    ScheduledParameterRows.projected (p := R.position) (R.paired.position ∘ S.pick) a =
      fderiv ℝ (R.observe S) (E.anchors.point a) := by
  rw [R.observe_formula, fderiv_comp _ (ContinuousLinearMap.differentiableAt _)
    (E.position_analytic R.member _ (E.anchors.admissible a)).differentiableAt, ContinuousLinearMap.fderiv]
  rfl

/-- Solve for physical variations with the inserted parameter
fixed. This bound precedes the choice of approximation accuracy.
Source: `05-elimination.tex:333–345,636–658,836–861`. -/
def WithParameter (ξ : Fin (E.n+E.k)) (ρ : ℕ → ℝ) (N : ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, 0 < ρ a ∧ ∀ v, ∃ d, ScheduledFrozen E d ∧ d ξ = 0 ∧
    fderiv ℝ (R.observe S) (E.anchors.point a) d = v ∧ ‖d‖ ≤ K * (ρ a ^ N)⁻¹ * ‖v‖

/-- A unit parameter variation giving zero physical displacement
and the prescribed record column at the same physical hit.
Source: `05-elimination.tex:636–658,836–861,946–968`. -/
def Response (ξ : Fin (E.n+E.k)) (direction : Space (R.position.before.n+R.position.before.k))
    (ρ : ℕ → ℝ) (t : ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, ∃ d, ScheduledFrozen E d ∧ d ξ = 1 ∧
    fderiv ℝ (R.observe S) (E.anchors.point a) d = 0 ∧
    ∀ i, retainedRow R.position i →
      ‖fderiv ℝ R.position.input (E.anchors.point a) d i - direction i‖ ≤ K * ρ a ^ t

theorem conditioned_parameter {ρ : ℕ → ℝ} {N : ℕ} (bound : R.WithParameter S ξ ρ N) :
    (R.parameterSquare S X).Conditioned ρ N := by
  obtain ⟨K, hK, bound⟩ := bound
  apply X.conditioned (p := R.position) (R.paired.position ∘ S.pick) (R.parameterSquare S X).old hK
  filter_upwards [bound] with a h
  rw [R.projected S]
  exact h

theorem accurate_parameter {ρ : ℕ → ℝ} {N t : ℕ} (bound : R.WithParameter S ξ ρ N)
    (direction : Space (R.position.before.n+R.position.before.k))
    (response : R.Response S ξ direction ρ t) :
    (R.parameterColumn S X).Accurate direction ρ t := by
  obtain ⟨K, hK, response⟩ := response
  apply X.accurate (p := R.position) (R.paired.position ∘ S.pick) (R.parameterSquare S X).old
    (R.conditioned_parameter S X bound) direction hK
  filter_upwards [response] with a h
  rw [R.projected S]
  exact h

#print axioms covers_parameter
#print axioms projected
#print axioms conditioned_parameter
#print axioms accurate_parameter

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
