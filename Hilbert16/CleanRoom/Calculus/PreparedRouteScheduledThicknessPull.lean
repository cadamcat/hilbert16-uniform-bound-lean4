import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleActive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleIndices
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleInstances
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSinglePack
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleValues
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessColumn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessRecover
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.PrefixSupport
/-! # Lifting active tangents while preserving the parameter -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledThicknessOpening

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest ContinuousLinearMap

variable {w : Fin (D.d+1)} {ν : FlagExponent D.m} {M : ℕ}
    (U : ScheduledThicknessOpening D w ((M+1) • ν) 0)

def image (a : ℕ) := U.solved.result.anchors.point a

def pushed (a : ℕ) := fderiv ℝ U.solved.chart.map (U.image a)

def Retains (ξ : Fin (D.n+D.k)) (η : Fin (U.solved.result.n+U.solved.result.k)) : Prop :=
  U.ratioGraph.retainedIndex η = U.retest.paired.position ξ

variable {ξ : Fin (D.n+D.k)} {η : Fin (U.solved.result.n+U.solved.result.k)}

theorem retained_parameter (z : Fin D.n) (last : z.val+1 = D.n) (off : ξ ≠ Fin.castAdd D.k z)
    (active : ∀ i, ξ ≠ Fin.natAdd D.n (D.oldFree i)) :
    ∃ η, U.Retains ξ η ∧ ∀ i, η ≠ Fin.natAdd U.solved.result.n (U.solved.result.oldFree i) := by
  obtain ⟨η, eq⟩ := U.ratioGraph.covered U.retest.paired z U.retest.history.2.1 last _
    (U.retest.paired.position_injective.ne off)
  exact ⟨η, eq, U.ratioGraph.parameter_active U.retest.paired z eq active⟩

/-- The extra ordinary degree compensates for the solved
variable. At each sample all other inputs, including the free
parameter if present, retain their prescribed values and tangents.
Source: `05-elimination.tex:636–658,710–729,936–968`. -/
theorem lift_variations (formation : ScheduledPreparedFormationOn source) (old : D.NoCut)
    (positive : 0 < ν) (z : Fin D.n) (last : z.val+1 = D.n) (index : U.Retains ξ η) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, ∀ v, ScheduledFrozen D v →
      ∃ d, ScheduledFrozen U.solved.result d ∧ d η = v ξ ∧
        U.retest.paired.project (U.pushed a d) = v ∧
        ‖d‖ ≤ K * (D.field.monomial ν (D.anchors.point (U.selected a)) ^ (M+1))⁻¹ * ‖v‖ := by
  obtain ⟨q, ⟨X⟩⟩ := ScheduledActiveRows.exists_rows D
  obtain ⟨K, pos, on⟩ := U.sample_inverse formation old positive z last (X.slice z)
  refine ⟨K, pos, ?_⟩
  filter_upwards [on] with a h
  exact U.ratioGraph.recover U.retest.paired z U.retest.history.2.1 last index X
    (U.solved.result.anchors.admissible a) h.1 h.2

theorem input_sample (a : ℕ) :
    U.solved.chart.map (U.image a) = U.retest.result.anchors.point (U.solved.chart.subsequence a) := by
  rw [image, U.solved.anchors, U.solved.chart.exact_hit]


#print axioms retained_parameter
#print axioms lift_variations
#print axioms input_sample

end Hilbert16.CleanRoom.Route.ScheduledThicknessOpening
