import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchReciprocal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedReciprocal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDivisorLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPowerLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialBounded
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReciprocalGrowth
import Hilbert16.CleanRoom.ReciprocalNear
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # One Taylor depth for all lesser comparison orders -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledBatch

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k t : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {w : Fin (D.d + 1)}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {v : Fin t → Space (D.n + D.k) → ℝ}
  (S : ScheduledBatch D.chain v)
  (G : ScheduledRatioGraph S.history.endpoint (S.kept w) ν r)

variable (uncut : D.NoCut) (form : ScheduledRatio r) (strict : 0 < ν)
  (axis : Fin D.n)
  (coordinate : ∀ x ∈ D.field.core.realDomain, (D.slots w).value x = x (Fin.castAdd D.k axis))
  (i : Fin t)
  (center : D.b axis = 0)

include uncut form strict coordinate center

theorem positive_output {f : Space (D.n+D.k) → ℝ}
    (read : ScheduledPreparedState.Reading D.slots D.anchors f)
    (positive : (read.next.fields read.slot).Positive) (order target : ℕ)
    (operand : v i = reverseTaylor (Fin.castAdd D.k axis) (target + order + 1) f)
    {j a : ℕ} (hj : j ≤ order) (ha : a ≤ target) :
    let field := (G.result.slots (G.slot (S.output i))).value
    let centered := f ∘ transverseCenter (Fin.castAdd D.k axis) ∘ (S.composite G).map
    G.result.Compares (S.widthExponent G) j a field centered ∧
      G.result.Grows (S.widthExponent G) j 0 centered := by
  intro field centered
  have good := G.uncut (S.uncut uncut)
  have old : G.result.Compares (S.widthExponent G) order target field centered := by
    intro s z p near hs power
    exact S.nearIn G uncut form strict axis center coordinate i read positive order target operand near hs power
  have cmp := old.of_le good (S.width_pos G strict) hj ha
  refine ⟨cmp, ?_⟩
  intro s z p near hs power
  have grow := near.slot_growth hs good (S.width_pos G strict) power (G.slot (S.output i)) j
  have small := (good.monomial_zero (S.width_pos G strict)).comp (near.tendsto_source hs)
  exact (cmp near hs power).symm.growIn grow
    ((small.eventually (ge_mem_nhds one_pos)).mono fun _ h => ⟨(Real.exp_pos _).le, h⟩)

/-- The growth exponent at order `j` is independent of the larger
order and accuracy used to choose the depth. In particular it can
be fixed before computing the losses in subsequent implicit solves.
Source: `05-elimination.tex:264–281,295–332`. -/
theorem inverse_output (formation : ScheduledPreparedFormationOn source)
    (γ : Space D.m) (nonnegative : 0 ≤ exponentOfCoordinates D.m γ)
    (moderate : D.SourceModerate γ (exponentCoordinates D.m ν)) (budget : ℕ)
    (operand : v i = reverseTaylor (Fin.castAdd D.k axis)
      (budget + ((moderate.lowerPower + 1) * (budget + 1) + (moderate.lowerPower + 1) * (budget + 1)) + budget + 1)
      (monomialValue D.field γ)) {j a : ℕ} (le : j + a ≤ budget) :
    let field := value G.result.slots (S.correctedReciprocal G i γ)
    let centered := monomialValue D.field γ ∘ transverseCenter (Fin.castAdd D.k axis) ∘ (S.composite G).map
    G.result.Compares (S.widthExponent G) j a field (fun x => (centered x)⁻¹) ∧
      G.result.Grows (S.widthExponent G) j ((moderate.lowerPower + 1) * (j + 1)) (fun x => (centered x)⁻¹) := by
  intro field centered
  have good := G.uncut (S.uncut uncut)
  have old : G.result.Compares (S.widthExponent G) budget budget field (fun x => (centered x)⁻¹) := by
    intro s z p near hs power
    exact (S.corrected_estimates G uncut form strict axis coordinate i γ moderate near hs power
      formation center nonnegative budget budget operand).2
  refine ⟨old.of_le good (S.width_pos G strict) (by omega) (by omega), ?_⟩
  obtain ⟨read⟩ := formation (ScheduledPreparedRawStack.start D.chain) (.monomial γ) trivial
  have pos := read.positive_of_bound (monomial_boundedNear D.field D.anchors γ nonnegative)
  let loss := (moderate.lowerPower + 1) * (budget + 1)
  have grow := (S.positive_output G uncut form strict axis coordinate i center read pos budget
    (budget + (loss + loss)) operand (j := j) (a := 0) (by omega) (Nat.zero_le _)).2
  intro s z p near hs power
  have lower := (S.divisor_bounds G uncut form strict axis coordinate i γ moderate near hs power
    (Nat.succ_pos _) operand).2
  have small := (good.monomial_zero (S.width_pos G strict)).comp (near.tendsto_source hs)
  exact (grow near hs power).reciprocal lower
    ((small.eventually (ge_mem_nhds one_pos)).mono fun _ h => ⟨Real.exp_pos _, h⟩)

#print axioms positive_output
#print axioms inverse_output

end Hilbert16.CleanRoom.Route.ScheduledBatch
