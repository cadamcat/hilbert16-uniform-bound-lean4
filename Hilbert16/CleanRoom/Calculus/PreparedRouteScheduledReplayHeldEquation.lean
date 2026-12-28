import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFiberCurve
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayHeldJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySchur
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PhysicalCurveDirections
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The width equation along the held curve -/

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

def front (x : Space (R.result.n+R.result.k)) (t : ℝ) :=
  R.held j a x t (Fin.castAdd D.k X.axis)

theorem front_eq (regular : ScheduledTransverse p.before w) (early : j.val < extra) (x : Space (R.result.n+R.result.k)) (t : ℝ) :
    R.front j a x t = R.transverse (R.lineAt a x t) := by
  apply R.held_other
  intro h
  have eq : X.axis.val = j.val := congrArg Fin.val (Fin.castAdd_inj.mp h)
  have size := X.size
  have last := X.last
  obtain ⟨_, _, i, _⟩ := regular
  have := i.isLt
  omega

theorem held_equation (uncut : p.before.NoCut) (regular : ScheduledTransverse p.before w)
    {μ : FlagExponent p.before.m} (eq : ν = raiseExponent X.node μ)
    (early : j.val < extra) (align : j.val = a.val)
    {c : ℝ} (ratio : ∀ t, r t = c + t j) :
    ∀ᶠ x in R.result.sourceFilter,
      R.front j a x =ᶠ[𝓝 0] fun t =>
        D.field.monomial ν (R.held j a x t) * (c + x (Fin.castAdd R.result.k a) + t) := by
  filter_upwards [R.held_width j a uncut regular eq early, R.pair.uncut.source_inside] with x keep hx
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), R.lineAt a x t ∈ R.result.field.core.realDomain := by
    apply (R.lineAt_analytic a x).continuousAt.eventually
    rw [lineAt_zero]
    exact R.result.field.core.realDomain_open.mem_nhds hx
  filter_upwards [keep, near] with t width ht
  rw [R.front_eq j a regular early, R.transverse_identity _ ht, ScheduledRatio.amplitude, ratio, width,
    R.width _ ht]
  change (c + R.complete.map (R.lineAt a x t) (Fin.castAdd D.k j)) * _ = _
  rw [(R.extra_coordinates j a align early).1]
  simp only [lineAt, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, add_assoc,
    mul_comm]

theorem normalized_error {σ : ℕ → ℝ} (pos : ∀ b, 0 < σ b) (small : Tendsto σ atTop (𝓝 0))
    {z : ℕ → Space (R.result.n+R.result.k)} (tends : Tendsto z atTop R.result.sourceFilter)
    (value : ∀ b, σ b = monomialValue R.result.field R.pair.width (z b))
    (member : p ∈ E.path) (one : extra = 1) (first : j.val = 0) (align : j.val = a.val)
    (depth : 1 < target) (q : ℕ) (hq : 0 < q) (le : q ≤ order) :
    Tendsto (fun b => (σ b)⁻¹ • (iteratedDeriv q (R.held j a (z b)) 0 -
      iteratedDeriv q (R.front j a (z b)) 0 •
        (Pi.single (Fin.castAdd D.k X.axis) 1 : Space (D.n+D.k)))) atTop (𝓝 0) := by
  have decay : Tendsto (fun b => σ b ^ (target-1)) atTop (𝓝 0) := by
    simpa only [zero_pow (show target-1 ≠ 0 by omega)] using small.pow (target-1)
  refine squeeze_zero_norm' ?_ decay
  filter_upwards [tends.eventually (R.held_jets j a member one first align),
    tends.eventually R.pair.uncut.source_inside] with b h hx
  have proj : iteratedDeriv q (R.front j a (z b)) 0 =
      iteratedDeriv q (R.held j a (z b)) 0 (Fin.castAdd D.k X.axis) :=
    iteratedDeriv_linear_postcomp (R.held j a (z b))
      (ContinuousLinearMap.proj (Fin.castAdd D.k X.axis) : Space (D.n+D.k) →L[ℝ] ℝ) q
      (R.held_analytic j a _ hx).contDiffAt
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (pos b), proj, inv_mul_le_iff₀ (pos b),
    ← pow_succ', show target-1+1 = target by omega, value]
  exact h q hq le

#print axioms front_eq
#print axioms held_equation
#print axioms normalized_error

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
