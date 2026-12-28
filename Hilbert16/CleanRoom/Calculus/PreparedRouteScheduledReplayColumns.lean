import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixAnalytic
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # First derivatives of the completed replay outputs -/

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

theorem scalar_comparison (member : p ∈ E.path) (positive : 1 ≤ order) :
    ∀ᶠ x in R.result.sourceFilter,
      ∀ (i : Fin p.before.n) (l : Fin D.n), i.val + 1 < p.before.n → l.val = extra + i.val →
        |R.complete.map x (Fin.castAdd D.k l) - p.input (R.pair.input x) (Fin.castAdd p.before.k i)| ≤
          monomialValue R.result.field R.pair.width x ^ target ∧
        ∀ v, |fderiv ℝ R.complete.map x v (Fin.castAdd D.k l) -
          fderiv ℝ p.input (R.pair.input x) (R.pair.input v) (Fin.castAdd p.before.k i)| ≤
            monomialValue R.result.field R.pair.width x ^ target * ‖v‖ := by
  have before := (R.pair.maps.tendsto_source R.pair.strict).eventually R.pair.center.source_inside
  filter_upwards [R.jets, before, R.pair.uncut.source_inside] with x jets old here i l earlier eq
  have zero := jets i l earlier eq 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at zero
  refine ⟨zero, ?_⟩
  let L : Space (D.n+D.k) →L[ℝ] ℝ := .proj (Fin.castAdd D.k l)
  let I : Space (p.before.n+p.before.k) →L[ℝ] ℝ := .proj (Fin.castAdd p.before.k i)
  have f := (R.complete.analytic x here).differentiableAt
  have g := (E.position_analytic member _ old).differentiableAt
  have diff := (L.hasFDerivAt.comp x f.hasFDerivAt).sub
    (I.hasFDerivAt.comp x (g.hasFDerivAt.comp x R.pair.input.hasFDerivAt))
  have one := jets i l earlier eq 1 positive
  change ‖iteratedFDeriv ℝ 1 ((L ∘ R.complete.map) - (I ∘ p.input ∘ R.pair.input)) x‖ ≤ _ at one
  erw [norm_iteratedFDeriv_one, diff.fderiv] at one
  intro v
  rw [← Real.norm_eq_abs]
  exact ContinuousLinearMap.le_of_opNorm_le _ one v

/-- All retained physical and record coordinates satisfy the same
operator estimate, independent of how many are selected. The
direction may include any free entries.
Source: `05-elimination.tex:319–345,367–381`. -/
theorem derivative_comparison (member : p ∈ E.path) (positive : 1 ≤ order) {d : ℕ}
    (i : Fin d → Fin p.before.n) (l : Fin d → Fin D.n)
    (earlier : ∀ j, (i j).val + 1 < p.before.n) (eq : ∀ j, (l j).val = extra + (i j).val) :
    ∀ᶠ x in R.result.sourceFilter, ∀ v,
      ‖(fun j => fderiv ℝ R.complete.map x v (Fin.castAdd D.k (l j))) -
        (fun j => fderiv ℝ p.input (R.pair.input x) (R.pair.input v) (Fin.castAdd p.before.k (i j)))‖ ≤
          monomialValue R.result.field R.pair.width x ^ target * ‖v‖ := by
  filter_upwards [R.scalar_comparison member positive] with x h v
  have pos : 0 < monomialValue R.result.field R.pair.width x := Real.exp_pos _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact (h (i j) (l j) (earlier j) (eq j)).2 v

#print axioms scalar_comparison
#print axioms derivative_comparison

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
