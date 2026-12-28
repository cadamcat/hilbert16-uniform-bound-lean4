import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFree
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
/-! # All retained output coordinates, including free records -/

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

def shifted (X : ScheduledTransverseInput p.before D w extra) (i : Fin p.before.n) : Fin D.n :=
  ⟨extra + i.val, by rw [X.size]; omega⟩

def row (X : ScheduledTransverseInput p.before D w extra) :=
  selectIndex (shifted X) X.free

def retainedRow (p : ScheduledPreparedPosition source (E.n+E.k)) (i : Fin (p.before.n+p.before.k)) : Prop :=
  ∀ j, i = Fin.castAdd p.before.k j → j.val + 1 < p.before.n

theorem free_germ (member : p ∈ E.path) :
    ∀ᶠ x in R.result.sourceFilter, ∀ᶠ y in 𝓝 x, ∀ j : Fin p.before.k,
      R.complete.map y (Fin.natAdd D.n (X.free j)) =
        p.input (R.pair.input y) (Fin.natAdd p.before.n j) := by
  obtain ⟨count, read⟩ := scheduled_suffix_free member
  have before := (R.pair.maps.tendsto_source R.pair.strict).eventually R.pair.center.source_inside
  filter_upwards [R.pair.uncut.source_inside, before] with x hx old
  filter_upwards [R.result.field.core.realDomain_open.mem_nhds hx,
    (E.field.core.realDomain_open.preimage R.pair.input.continuous).mem_nhds old] with y hy on j
  let i := Fin.cast count.symm j
  exact (R.complete.free_input y hy (X.free j)).trans
    ((congrArg (fun a => y (Fin.natAdd R.result.n a)) (R.matched count i j rfl).symm).trans
      ((select_free _ _ _ i).symm.trans (read _ on i j rfl).symm))

theorem free_partial (member : p ∈ E.path) :
    ∀ᶠ x in R.result.sourceFilter, ∀ j : Fin p.before.k, ∀ v,
      fderiv ℝ R.complete.map x v (Fin.natAdd D.n (X.free j)) =
        fderiv ℝ p.input (R.pair.input x) (R.pair.input v) (Fin.natAdd p.before.n j) := by
  have before := (R.pair.maps.tendsto_source R.pair.strict).eventually R.pair.center.source_inside
  filter_upwards [R.pair.uncut.source_inside, before, R.free_germ member] with x hx old germ j v
  let L : Space (D.n+D.k) →L[ℝ] ℝ := .proj (Fin.natAdd D.n (X.free j))
  let I : Space (p.before.n+p.before.k) →L[ℝ] ℝ := .proj (Fin.natAdd p.before.n j)
  have f := (R.complete.analytic x hx).differentiableAt
  have g := (E.position_analytic member _ old).differentiableAt
  have eq : L ∘ R.complete.map =ᶠ[𝓝 x] I ∘ p.input ∘ R.pair.input :=
    germ.mono fun y h => h j
  have left := L.hasFDerivAt.comp x f.hasFDerivAt
  have right := I.hasFDerivAt.comp x (g.hasFDerivAt.comp x R.pair.input.hasFDerivAt)
  exact congrArg (fun A : Space (R.result.n+R.result.k) →L[ℝ] ℝ => A v)
    (left.fderiv.symm.trans (eq.fderiv_eq.trans right.fderiv))

/-- The selected ordinary rows have the differentiated power
estimate. Every selected free coordinate agrees exactly, even
when it represents a record of an earlier promotion.
Source: `05-elimination.tex:264–281,319–345,367–381`. -/
theorem all_columns (member : p ∈ E.path) (positive : 1 ≤ order) {d : ℕ}
    (i : Fin d → Fin (p.before.n+p.before.k)) (ok : ∀ j, retainedRow p (i j)) :
    ∀ᶠ x in R.result.sourceFilter, ∀ v,
      ‖(fun j => fderiv ℝ R.complete.map x v (row X (i j))) -
        (fun j => fderiv ℝ p.input (R.pair.input x) (R.pair.input v) (i j))‖ ≤
          monomialValue R.result.field R.pair.width x ^ target * ‖v‖ := by
  filter_upwards [R.scalar_comparison member positive, R.free_partial member] with x h free v
  have pos : 0 < monomialValue R.result.field R.pair.width x := Real.exp_pos _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have allowed := ok j
  generalize i j = l at allowed ⊢
  induction l using Fin.addCases with
  | left k =>
    rw [row, selectIndex, Fin.addCases_left]
    exact (h k _ (allowed k rfl) rfl).2 v
  | right k =>
    rw [row, selectIndex, Fin.addCases_right, free, sub_self, abs_zero]
    positivity

#print axioms free_germ
#print axioms free_partial
#print axioms all_columns

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
