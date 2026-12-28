import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayBlocks
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayInvert
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySchur
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySquareRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixJetBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Forward bounds on the independent derivative blocks -/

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

private theorem projection_norm {m n : ℕ} (f : Fin m → Fin n) :
    ‖coordinateSelector (𝕜 := ℝ) f‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun j => norm_le_pi_norm v (f j)

private theorem prepost {H V W Y : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : V →L[ℝ] W} {J : H →L[ℝ] V} {P : W →L[ℝ] Y}
    (unit : ‖P‖ ≤ 1) (inc : ‖J‖ ≤ 1) :
    ‖P ∘L (L ∘L J)‖ ≤ ‖L‖ :=
  (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) unit).trans
    ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) inc)))

/-- The selected lower record derivatives, direct column and
transverse row have a common bound for each actual calculation.
The constant may depend on the expression, while the power is
zero for every calculation.
Source: `05-elimination.tex:264–281,319–345,367–388`. -/
theorem forward_bounds (member : p ∈ E.path) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in R.result.sourceFilter,
      ‖C.recordCenter x‖ ≤ B ∧ ‖C.lowerBlock x (0, 1)‖ ≤ B ∧
        ‖C.lastRow x ∘L inl ℝ (Space q) ℝ‖ ≤ B := by
  obtain ⟨B, pos, on⟩ := R.forward 1
  obtain ⟨L, _, prior⟩ := E.chain.position_forward_jets R.pair.center 1 p member
  have selected : ‖R.pair.input ∘L C.includeInputs‖ ≤ 1 :=
    (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) C.unit).trans
      (projection_norm (selectIndex R.pair.ordinary R.pair.free)))
  refine ⟨max B L, pos.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [R.pair.uncut.source_inside, on, (R.pair.maps.tendsto_source R.pair.strict).eventually prior]
    with x hx h1 h2
  have current := h1 1 le_rfl le_rfl
  have center := h2 1 le_rfl le_rfl
  erw [norm_iteratedFDeriv_one] at current center
  have record : ‖C.recordCenter x‖ ≤ ‖fderiv ℝ p.input (R.pair.input x)‖ :=
    prepost (projection_norm C.records) selected
  have block : ‖C.lowerBlock x‖ ≤ ‖fderiv ℝ R.complete.map x‖ :=
    prepost (projection_norm (fun j => row X (C.lower j))) C.unit
  have col : ‖C.lowerBlock x (0, 1)‖ ≤ ‖C.lowerBlock x‖ :=
    ((C.lowerBlock x).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (by simp [Prod.norm_def]))
  refine ⟨record.trans (center.trans (le_max_right _ _)),
    col.trans (block.trans (current.trans (le_max_left _ _))), ?_⟩
  let τ : Space (D.n+D.k) →L[ℝ] ℝ := .proj (Fin.castAdd D.k X.axis)
  have read : fderiv ℝ R.transverse x = τ ∘L fderiv ℝ R.complete.map x :=
    (τ.hasFDerivAt.comp x (R.complete.analytic x hx).differentiableAt.hasFDerivAt).fderiv
  have cost : ‖τ‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    exact norm_le_pi_norm v _
  have incl : ‖inl ℝ (Space q) ℝ‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun v => ?_
    simp [Prod.norm_def]
  have low : ‖C.lastRow x‖ ≤ ‖fderiv ℝ R.complete.map x‖ := by
    unfold lastRow
    rw [read, comp_assoc]
    exact prepost cost C.unit
  exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) incl).trans
    (low.trans (current.trans (le_max_left _ _))))

#print axioms forward_bounds

end Coordinates

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
