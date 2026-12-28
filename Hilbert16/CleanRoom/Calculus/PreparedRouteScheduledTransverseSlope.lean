import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalFromReading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledResidualBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthRoom
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.InnerBarrierAngle
/-! # The transverse derivative of the signed regular equation -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} {r : ℕ} {O : OrdinaryFlag E.F r} {w : ℕ → ℝ}
  {R : ScheduledPromotionReplay E O w}

/-- A regular last partial tends to its nonzero value uniformly on
shrinking ordinary neighborhoods. Source: `04-calculus.tex:561–605,675–687`. -/
theorem ScheduledTransverse.partial_limit {i : Fin (D.d + 1)}
    (regular : ScheduledTransverse D i) (uncut : D.NoCut) :
    ∃ (z : Fin D.n) (d : ℝ), z.val + 1 = D.n ∧ d ≠ 0 ∧
      Tendsto (fun x => fderiv ℝ (D.slots i).value x (Pi.single (Fin.castAdd D.k z) 1))
        D.sourceFilter (𝓝 d) := by
  obtain ⟨g, an, z, last, coeff, _, nonzero⟩ := regular
  refine ⟨z, _, last, nonzero, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  apply uncut.source_test
  intro B
  have limit := selected_directional_jet_tendsto_frozen (B := B) (D.chain.rawReady.1.complex i)
    (D.chain.rawReady.2.2.1 i) (fun _ _ => rfl) (D.chain.solverReady.2.1 i) an coeff z 1
    B.point id strictMono_id B.ordinary_converges (fun _ => rfl)
  rw [iteratedFDeriv_one_apply] at limit
  exact limit.eventually (ball_mem_nhds _ pos)

namespace ScheduledPromotionReplay.Calibrated

variable (U : R.Calibrated)

def equation (i : Fin (E.d + 1)) (x : Space (R.result.n + R.result.k)) :=
  (R.result.slots (R.paired.slot i)).value x - lateralSign R.sign * U.width x

/-- The selected signed equation stays transverse on the full width
ball. The transverse operand can itself be a stored derivative of an
earlier equation. Source: `05-elimination.tex:120–175,233–239,710–729`. -/
theorem equation_room (uncut : E.NoCut) (formation : ScheduledPreparedFormationOn source)
    (zero : Tendsto w atTop (𝓝 0)) {i : Fin (E.d + 1)} (old : ScheduledTransverse E i) :
    ∃ (z : Fin R.result.n) (c : ℝ), z.val + 1 = R.result.n ∧ 0 < c ∧
      ∀ᶠ a in atTop, ∀ x ∈ R.result.sourceBall (U.radius a) a,
        x ∈ R.result.field.core.realDomain ∧
          c ≤ |fderiv ℝ (U.equation i) x (Pi.single (Fin.castAdd R.result.k z) 1)| := by
  have good := R.history.noCut uncut
  obtain ⟨z, d, last, nonzero, limit⟩ := (R.transverse i old).partial_limit good
  have positive := abs_pos.mpr nonzero
  have small : 0 < |d| / 4 := by positivity
  have close := R.result.source_of_radius (U.radius_tendsto zero)
    (limit.eventually (ball_mem_nhds _ small))
  refine ⟨z, |d| / 2, last, half_pos positive, ?_⟩
  filter_upwards [U.width_room uncut formation zero small, close] with a room meet x hx
  obtain ⟨inside, narrow, _⟩ := room x hx
  let v : Space (R.result.n + R.result.k) := Pi.single (Fin.castAdd R.result.k z) 1
  let f := (R.result.slots (R.paired.slot i)).value
  have field : DifferentiableAt ℝ f x :=
    ((R.result.slots (R.paired.slot i)).analytic x
      ((R.result.chain.rawReady.2.2.2 _).symm.subset inside)).differentiableAt
  have widthDiff : DifferentiableAt ℝ U.width x :=
    (R.result.affineWidth_analytic _ _ _ x inside).differentiableAt
  have eq : fderiv ℝ (U.equation i) x v =
      fderiv ℝ f x v - lateralSign R.sign * fderiv ℝ U.width x v := by
    exact congrArg (fun L : Space (R.result.n + R.result.k) →L[ℝ] ℝ => L v)
      (field.hasFDerivAt.sub (widthDiff.hasFDerivAt.const_mul (lateralSign R.sign))).fderiv
  have slope : |fderiv ℝ f x v - d| < |d| / 4 := by
    rw [← Real.dist_eq]
    exact meet x hx
  have cost : |lateralSign R.sign * fderiv ℝ U.width x v| ≤ |d| / 4 := by
    rw [abs_mul, Hilbert16.Separation.abs_lateralSign, one_mul, ← Real.norm_eq_abs]
    have estimate := (fderiv ℝ U.width x).le_opNorm v
    simpa only [v, Pi.norm_single, norm_one, mul_one] using estimate.trans
      (mul_le_mul_of_nonneg_right narrow (norm_nonneg v))
  refine ⟨inside, ?_⟩
  change _ ≤ |fderiv ℝ (U.equation i) x v|
  rw [eq]
  linarith [abs_sub_abs_le_abs_sub (fderiv ℝ f x v) (lateralSign R.sign * fderiv ℝ U.width x v),
    abs_sub_abs_le_abs_sub d (fderiv ℝ f x v), abs_sub_comm d (fderiv ℝ f x v)]

#print axioms equation_room

end ScheduledPromotionReplay.Calibrated

#print axioms ScheduledTransverse.partial_limit

end Hilbert16.CleanRoom.Route
