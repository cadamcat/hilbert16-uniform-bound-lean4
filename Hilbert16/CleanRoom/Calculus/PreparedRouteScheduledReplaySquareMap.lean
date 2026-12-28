import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayInvert
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySchur
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The actual square in the independent coordinates -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledComparedLift

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.EliminationCharts

variable {p : ScheduledPreparedPosition source (E.n+E.k)}
  {w : Fin (p.before.d+1)} {extra order target : ℕ} {X : ScheduledTransverseInput p.before D w extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (R : ScheduledComparedLift E D p X ν r s order target)

open ContinuousLinearMap

variable {q d : ℕ}

namespace Coordinates

variable {R} (C : R.Coordinates q d)

def inputAt (x : Space (R.result.n+R.result.k)) (z : Space q × ℝ) :=
  x + C.includeInputs z

def physicalSquare (x : Space (R.result.n+R.result.k)) (z : Space q × ℝ) : Space q × ℝ :=
  ((fun i => R.complete.map (C.inputAt x z) (row X (C.lower i))), R.transverse (C.inputAt x z))

def outputs (x : Space (R.result.n+R.result.k)) (z : Space q × ℝ) : Space d :=
  fun i => R.complete.map (C.inputAt x z) (row X (C.records i))

theorem input_zero (x) : C.inputAt x 0 = x := by simp [inputAt]

theorem jump (x) (z : Space q × ℝ) : dist (C.inputAt x z) x ≤ ‖z‖ := by
  rw [dist_eq_norm, inputAt, add_sub_cancel_left]
  exact (C.includeInputs.le_of_opNorm_le C.unit z).trans_eq (one_mul _)

/-- The block matrix bounded by the compensation argument is the
Jacobian of the completed physical square restricted to the specified
input directions. The last derivative includes every dependence
through the transverse equation.
Source: `05-elimination.tex:319–337,345–388`. -/
theorem derivative {x : Space (R.result.n+R.result.k)} {z : Space q × ℝ}
    (inside : C.inputAt x z ∈ R.result.field.core.realDomain) :
    HasFDerivAt (C.physicalSquare x) (C.jacobian (C.inputAt x z)) z ∧
    HasFDerivAt (C.outputs x) (C.recordBlock (C.inputAt x z)) z := by
  let y := C.inputAt x z
  have inc : HasFDerivAt (C.inputAt x) C.includeInputs z := C.includeInputs.hasFDerivAt.const_add x
  have chart := (R.complete.analytic y inside).differentiableAt.hasFDerivAt
  have chain := chart.comp z inc
  have lower := (coordinateSelector (𝕜 := ℝ) (fun i => row X (C.lower i))).hasFDerivAt.comp z chain
  have recs := (coordinateSelector (𝕜 := ℝ) (fun i => row X (C.records i))).hasFDerivAt.comp z chain
  let τ : Space (D.n+D.k) →L[ℝ] ℝ := .proj (Fin.castAdd D.k X.axis)
  have last : DifferentiableAt ℝ R.transverse y :=
    τ.differentiableAt.comp y (R.complete.analytic y inside).differentiableAt
  have final := last.hasFDerivAt.comp z inc
  exact ⟨lower.prodMk final, recs⟩

theorem at_center {x : Space (R.result.n+R.result.k)}
    (inside : x ∈ R.result.field.core.realDomain) :
    fderiv ℝ (C.physicalSquare x) 0 = C.jacobian x ∧
      fderiv ℝ (C.outputs x) 0 = C.recordBlock x := by
  have h := C.derivative (x := x) (z := 0) (by rwa [C.input_zero])
  rw [C.input_zero] at h
  exact ⟨h.1.fderiv, h.2.fderiv⟩

#print axioms input_zero
#print axioms jump
#print axioms derivative
#print axioms at_center

end Coordinates

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
