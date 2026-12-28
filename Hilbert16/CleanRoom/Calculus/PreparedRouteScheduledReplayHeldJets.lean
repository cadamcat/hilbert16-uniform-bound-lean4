import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFiberCurve
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySideJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PhysicalCurveDirections
import Hilbert16.Retest.PrefixSupport
/-! # The held curve away from the transverse axis -/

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

private theorem component {N : ℕ} (f : ℝ → Space N) (an : AnalyticAt ℝ f 0) (q : ℕ) (i : Fin N) :
    iteratedDeriv q f 0 i = iteratedDeriv q (fun t => f t i) 0 :=
  (iteratedDeriv_linear_postcomp f (ContinuousLinearMap.proj i) q an.contDiffAt).symm

theorem held_free (x : Space (R.result.n+R.result.k)) (hx : x ∈ R.result.field.core.realDomain)
    (i : Fin D.k) :
    (fun t => R.held j a x t (Fin.natAdd D.n i)) =ᶠ[𝓝 0] fun _ =>
      x (Fin.natAdd R.result.n (R.complete.oldFree i)) := by
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), R.lineAt a x t ∈ R.result.field.core.realDomain := by
    apply (R.lineAt_analytic a x).continuousAt.eventually
    rw [lineAt_zero]
    exact R.result.field.core.realDomain_open.mem_nhds hx
  filter_upwards [near] with t ht
  have ne : Fin.natAdd D.n i ≠ Fin.castAdd D.k j := by
    simp only [Ne, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
    omega
  rw [R.held_other j a x t _ ne, R.complete.free_input _ ht, lineAt, Pi.add_apply, Pi.smul_apply,
    Pi.single_eq_of_ne, smul_zero, add_zero]
  simp only [Ne, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
  omega

theorem held_jets (member : p ∈ E.path) (one : extra = 1) (first : j.val = 0) (align : j.val = a.val) :
    ∀ᶠ x in R.result.sourceFilter, ∀ q, 0 < q → q ≤ order →
      ‖iteratedDeriv q (R.held j a x) 0 - iteratedDeriv q (R.held j a x) 0 (Fin.castAdd D.k X.axis) •
        (Pi.single (Fin.castAdd D.k X.axis) 1 : Space (D.n+D.k))‖ ≤
          monomialValue R.result.field R.pair.width x ^ target := by
  have early : a.val < extra := by omega
  filter_upwards [R.ordinary_line_jets a member early, R.pair.uncut.source_inside] with x jets hx q pos depth
  have hw : 0 < monomialValue R.result.field R.pair.width x := Real.exp_pos _
  have an := R.held_analytic j a x hx
  refine (pi_norm_le_iff_of_nonneg (pow_pos hw _).le).mpr fun i => ?_
  rw [Pi.sub_apply, Pi.smul_apply]
  by_cases axis : i = Fin.castAdd D.k X.axis
  · rw [axis, Pi.single_eq_same, smul_eq_mul, mul_one, sub_self, norm_zero]
    exact (pow_pos hw _).le
  rw [Pi.single_eq_of_ne axis, smul_zero, sub_zero, component _ an]
  induction i using Fin.addCases with
  | right i =>
    rw [(R.held_free j a x hx i).iteratedDeriv_eq q, iteratedDeriv_const, ite_eq_right pos.ne', norm_zero]
    exact (pow_pos hw _).le
  | left i =>
    by_cases same : i = j
    · subst i
      have eq := funext (R.held_read j a (by omega) align x)
      rw [eq, iteratedDeriv_const, ite_eq_right pos.ne', norm_zero]
      exact (pow_pos hw _).le
    have ne := Fin.val_ne_of_ne same
    have last := X.last
    have size := X.size
    have off : i.val ≠ X.axis.val := fun h => axis (congrArg (Fin.castAdd D.k) (Fin.ext h))
    let l : Fin p.before.n := ⟨i.val-extra, by omega⟩
    have eq := funext (fun t => R.held_other j a x t (Fin.castAdd D.k i) (mt Fin.castAdd_inj.mp same))
    rw [eq]
    exact jets l i (by change i.val-extra+1 < _; omega) (by change i.val = extra + (i.val-extra); omega)
      q pos depth

#print axioms held_free
#print axioms held_jets

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
