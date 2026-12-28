import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFiberCurve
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
import Hilbert16.CleanRoom.Tools.PhysicalCurveDirections
import Hilbert16.Retest.PrefixSupport
/-! # The derivatives away from the exposed coordinate -/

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



variable (j : Fin D.n) (a : Fin R.result.n)

theorem constant_lower (early : a.val < extra) (x : Space (R.result.n+R.result.k)) (t : ℝ) :
    R.pair.input (R.lineAt a x t) = R.pair.input x := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    have ne : R.pair.ordinary i ≠ a := by
      intro h
      have := R.shift i
      rw [h] at this
      omega
    rw [ScheduledReplayPair.input, select_ordinary, select_ordinary, lineAt, Pi.add_apply,
      Pi.smul_apply, Pi.single_eq_of_ne (mt Fin.castAdd_inj.mp ne), smul_zero, add_zero]
  | right i =>
    rw [ScheduledReplayPair.input, select_free, select_free, lineAt, Pi.add_apply,
      Pi.smul_apply, Pi.single_eq_of_ne, smul_zero, add_zero]
    simp only [Ne, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
    omega

private theorem directional {N : ℕ} (f : Space N → ℝ) (i : Fin N) (x : Space N) (q : ℕ)
    (an : AnalyticAt ℝ f x) :
    ‖iteratedDeriv q (fun t : ℝ => f (x+t • (Pi.single i 1 : Space N))) 0‖ ≤
      ‖iteratedFDeriv ℝ q f x‖ := by
  rw [iteratedDeriv_directional _ _ _ _ an.contDiffAt]
  simpa only [Pi.norm_single, norm_one, Finset.prod_const_one, mul_one] using
    (iteratedFDeriv ℝ q f x).le_opNorm (fun _ => Pi.single i 1)

/-- The lower parameters are constant along this line. All
positive derivatives in their replayed coordinates are therefore
bounded by the error in the actual replay.
Source: `05-elimination.tex:319–337,345–352,765–790`. -/
theorem ordinary_line_jets (member : p ∈ E.path) (early : a.val < extra) :
    ∀ᶠ x in R.result.sourceFilter,
      ∀ (i : Fin p.before.n) (l : Fin D.n), i.val+1 < p.before.n → l.val = extra+i.val →
      ∀ q, 0 < q → q ≤ order →
        ‖iteratedDeriv q (fun t => R.complete.map (R.lineAt a x t) (Fin.castAdd D.k l)) 0‖ ≤
          monomialValue R.result.field R.pair.width x ^ target := by
  have before := (R.pair.maps.tendsto_source R.pair.strict).eventually R.pair.center.source_inside
  filter_upwards [R.jets, before, R.pair.uncut.source_inside] with x jets old hx i l lt eq q pos depth
  let L : Space (D.n+D.k) →L[ℝ] ℝ := .proj (Fin.castAdd D.k l)
  let I : Space (p.before.n+p.before.k) →L[ℝ] ℝ := .proj (Fin.castAdd p.before.k i)
  let f := (L ∘ R.complete.map) - (I ∘ p.input ∘ R.pair.input)
  have an : AnalyticAt ℝ f x := ((L.analyticAt _).comp (R.complete.analytic _ hx)).sub
    ((I.analyticAt _).comp ((E.position_analytic member _ old).comp (R.pair.input.analyticAt _)))
  have gap := (directional f (Fin.castAdd R.result.k a) x q an).trans (jets i l lt eq q depth)
  have read : (fun t => f (R.lineAt a x t)) = fun t =>
      -I (p.input (R.pair.input x)) + R.complete.map (R.lineAt a x t) (Fin.castAdd D.k l) := by
    funext t
    change R.complete.map (R.lineAt a x t) (Fin.castAdd D.k l) -
      I (p.input (R.pair.input (R.lineAt a x t))) = _
    rw [R.constant_lower a early, sub_eq_add_neg, add_comm]
  change ‖iteratedDeriv q (fun t => f (R.lineAt a x t)) 0‖ ≤ _ at gap
  rw [read, iteratedDeriv_const_add pos] at gap
  exact gap

#print axioms constant_lower
#print axioms ordinary_line_jets

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
