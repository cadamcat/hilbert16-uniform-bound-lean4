import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySchur
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseFiber
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The transverse curve with its passive argument held fixed -/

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

def lineAt (x : Space (R.result.n+R.result.k)) (t : ℝ) :=
  x + t • (Pi.single (Fin.castAdd R.result.k a) 1 : Space (R.result.n+R.result.k))

def held (x : Space (R.result.n+R.result.k)) (t : ℝ) :=
  R.complete.map (R.lineAt a x t) - t • (Pi.single (Fin.castAdd D.k j) 1 : Space (D.n+D.k))

@[simp] theorem lineAt_zero (x : Space (R.result.n+R.result.k)) : R.lineAt a x 0 = x := by
  simp [lineAt]

@[simp] theorem held_zero (x : Space (R.result.n+R.result.k)) : R.held j a x 0 = R.complete.map x := by
  simp [held]

theorem lineAt_analytic (x : Space (R.result.n+R.result.k)) : AnalyticAt ℝ (R.lineAt a x) 0 := by
  let v : Space (R.result.n+R.result.k) := Pi.single (Fin.castAdd R.result.k a) 1
  change AnalyticAt ℝ (fun t : ℝ => x + ((ContinuousLinearMap.id ℝ ℝ).smulRight v) t) 0
  exact analyticAt_const.add (ContinuousLinearMap.analyticAt _ _)

theorem held_analytic (x : Space (R.result.n+R.result.k)) (hx : x ∈ R.result.field.core.realDomain) :
    AnalyticAt ℝ (R.held j a x) 0 := by
  let v : Space (D.n+D.k) := Pi.single (Fin.castAdd D.k j) 1
  have smooth : AnalyticAt ℝ R.complete.map (R.lineAt a x 0) := by
    rw [lineAt_zero]
    exact R.complete.analytic _ hx
  exact (smooth.comp (R.lineAt_analytic a x)).sub
    (((ContinuousLinearMap.id ℝ ℝ).smulRight v).analyticAt 0)

theorem held_read (early : j.val < extra) (align : j.val = a.val)
    (x : Space (R.result.n+R.result.k)) (t : ℝ) :
    R.held j a x t (Fin.castAdd D.k j) = x (Fin.castAdd R.result.k a) := by
  rw [held, Pi.sub_apply, (R.extra_coordinates j a align early).1]
  simp [lineAt]

theorem held_other (x : Space (R.result.n+R.result.k)) (t : ℝ)
    (i : Fin (D.n+D.k)) (ne : i ≠ Fin.castAdd D.k j) :
    R.held j a x t i = R.complete.map (R.lineAt a x t) i := by
  rw [held, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne ne, smul_zero, sub_zero]

/-- Removing the independent passive motion leaves the width
and all the physical arguments unchanged as germs on the line.
Source: `05-elimination.tex:233–245,345–352,765–790`. -/
theorem held_width (uncut : p.before.NoCut) (regular : ScheduledTransverse p.before w)
    {μ : FlagExponent p.before.m} (eq : ν = raiseExponent X.node μ) (early : j.val < extra) :
    ∀ᶠ x in R.result.sourceFilter, ∀ᶠ t in 𝓝 (0 : ℝ),
      D.field.monomial ν (R.held j a x t) = monomialValue R.result.field R.pair.width (R.lineAt a x t) := by
  subst ν
  have inv := X.invariant_extra uncut regular μ j early
  filter_upwards [R.pair.uncut.source_inside, (R.sends.tendsto_source R.strict).eventually inv] with x hx h
  have smooth : AnalyticAt ℝ R.complete.map (R.lineAt a x 0) := by
    rw [lineAt_zero]
    exact R.complete.analytic _ hx
  have lim : Tendsto (fun t => (R.complete.map (R.lineAt a x t), R.held j a x t))
      (𝓝 0) (𝓝 (R.complete.map x, R.complete.map x)) := by
    have maps := (smooth.comp (R.lineAt_analytic a x)).continuousAt.tendsto
    have other := (R.held_analytic j a x hx).continuousAt.tendsto
    simpa only [Function.comp_apply, lineAt_zero, held_zero] using maps.prodMk_nhds other
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), R.lineAt a x t ∈ R.result.field.core.realDomain := by
    apply (R.lineAt_analytic a x).continuousAt.eventually
    rw [lineAt_zero]
    exact R.result.field.core.realDomain_open.mem_nhds hx
  filter_upwards [lim.eventually h, near] with t test ht
  have fixed (i : Fin D.k) : R.complete.map (R.lineAt a x t) (Fin.natAdd D.n i) =
      R.complete.map x (Fin.natAdd D.n i) := by
    rw [R.complete.free_input _ ht, R.complete.free_input _ hx, lineAt, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_of_ne, smul_zero, add_zero]
    simp only [Ne, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
    omega
  have keep := test fixed (fun i ne => (R.held_other j a x t i ne).symm)
  exact keep.2.symm.trans (R.width _ ht).symm

#print axioms lineAt_analytic
#print axioms held_analytic
#print axioms held_read
#print axioms held_other
#print axioms held_width

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
