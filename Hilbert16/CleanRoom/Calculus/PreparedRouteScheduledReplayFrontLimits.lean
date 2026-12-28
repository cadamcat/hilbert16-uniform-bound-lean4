import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFiberCurve
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayHeldEquation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthRatio
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.ImplicitWidthCurve
import Hilbert16.Retest.PrefixSupport
/-! # Limits of the transverse and width derivatives -/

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

/-- The selected curve keeps the fresh parameter fixed while the
width is differentiated. Its own explicit linear contribution is
then restored by the transverse equation.
Source: `05-elimination.tex:345–352,765–790`. -/
theorem front_limits (formation : ScheduledPreparedFormationOn source) (positive : 0 < ν)
    (member : p ∈ E.path) (one : extra = 1) (first : j.val = 0) (align : j.val = a.val)
    (depth : 1 < target) {c : ℝ} {z : ℕ → Space (R.result.n+R.result.k)}
    (tends : Tendsto z atTop R.result.sourceFilter)
    (inside : ∀ b, z b ∈ R.result.field.core.realDomain)
    (equation : ∀ b, R.front j a (z b) =ᶠ[𝓝 0] fun t =>
      D.field.monomial ν (R.held j a (z b) t) * (c + z b (Fin.castAdd R.result.k a) + t)) :
    let σ := monomialValue R.result.field R.pair.width ∘ z
    ∀ q, 0 < q → q ≤ order →
      Tendsto (fun b => iteratedDeriv q (R.front j a (z b)) 0 / σ b)
        atTop (𝓝 (if q=1 then 1 else 0)) ∧
      Tendsto (fun b => iteratedDeriv q (D.field.monomial ν ∘ R.held j a (z b)) 0 / σ b)
        atTop (𝓝 0) := by
  intro σ
  have pos (b : ℕ) : 0 < σ b := Real.exp_pos _
  have decay : Tendsto σ atTop (𝓝 0) := (R.pair.uncut.monomial_zero R.pair.positive).comp tends
  have lim : Tendsto (fun b => c + z b (Fin.castAdd R.result.k a)) atTop (𝓝 (c+R.result.b a)) :=
    tendsto_const_nhds.add (tendsto_pi_nhds.mp (R.result.source_ordinary.comp tends) a)
  have f := D.affineWidth_analytic ν 0 0
  rw [ScheduledPreparedEndpoint.affineWidth_zero] at f
  refine implicit_width_curve_jets (D.field.monomial ν) (fun b => R.held j a (z b))
    (fun b => R.front j a (z b)) σ (fun b => c + z b (Fin.castAdd R.result.k a))
    (Pi.single (Fin.castAdd D.k X.axis) 1) order pos decay _ lim ?_
    (fun b => (R.held_analytic j a _ (inside b)).contDiffAt) equation ?_ ?_
    (R.normalized_error j a pos decay tends (fun _ => rfl) member one first align depth)
  · intro b
    rw [held_zero]
    exact (f _ (R.complete.admissible _ (inside b))).contDiffAt
  · refine (tendsto_const_nhds (x := (1:ℝ))).congr fun b => ?_
    rw [held_zero, ← R.width _ (inside b)]
    exact (div_self (pos b).ne').symm
  · intro q _ _
    have jet := D.affineWidth_jet ν 0 0 X.uncut formation positive q
    rw [ScheduledPreparedEndpoint.affineWidth_zero] at jet
    refine (jet.comp ((R.sends.tendsto_source R.strict).comp tends)).congr fun b => ?_
    rw [held_zero]
    rfl

#print axioms front_limits

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
