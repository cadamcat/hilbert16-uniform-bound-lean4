import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRoutePhysicalJetLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.Root
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Uniform estimates on the independent inputs of a prepared chart -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.LocalElimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source}

/-- Any eventual test on every regime holds throughout one fixed
ordinary ball with just the original free positions held constant.
Source: `04-calculus.tex:561–586`, `05-elimination.tex:383–400,436–443`. -/
theorem NoCut.regime_ball (uncut : D.NoCut) (test : Space (D.n + D.k) → Prop)
    (all : ∀ B : PacketRegimeWitness D.field.core, ∀ᶠ a in atTop, test (B.point a)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ x ∈ D.sourceBall r a, x ∈ D.field.core.realDomain ∧ test x := by
  obtain ⟨r, hr, room⟩ := uncut.sourceBall
  obtain ⟨δ, hδ, valid⟩ := ordinary_free_box D.anchors test all 1
  refine ⟨min r (min (δ / 2) 1), lt_min hr (lt_min (half_pos hδ) one_pos), ?_⟩
  filter_upwards [room, valid, D.anchors.ordinary_converges.eventually (ball_mem_nhds _ (half_pos hδ))]
    with a inside check old x hx
  obtain ⟨near, tiny⟩ := lt_min_iff.mp (mem_ball.mp hx.1)
  have legal : x ∈ D.field.core.realDomain := inside ⟨mem_ball.mpr near, hx.2⟩
  obtain ⟨small, bounded⟩ := lt_min_iff.mp tiny
  refine ⟨legal, check x legal (fun i => ?_) (fun i => ?_)⟩
  · have h := (dist_le_pi_dist (packetOrdinaryInput (D.anchors.point a)) D.b i).trans_lt (mem_ball.mp old)
    exact (dist_triangle _ (D.anchors.point a (Fin.castAdd D.k i)) _).trans_lt
      ((add_lt_add ((dist_le_pi_dist x (D.anchors.point a) _).trans_lt small) h).trans_eq (add_halves δ))
  · rw [← Real.dist_eq]
    exact ((dist_le_pi_dist x (D.anchors.point a) _).trans_lt bounded).le

/-- On a product where the independent inputs can move, any positive
operand with strictly positive support has uniformly small fixed jets
on a sufficiently small ordinary neighborhood.
Source: `04-calculus.tex:197–205,561–605`, `05-elimination.tex:120–182`. -/
theorem NoCut.strict_jets (uncut : D.NoCut)
    {Q : RealPacketField D.Tag D.F D.n D.b} {f : Space (D.n + D.k) → ℝ}
    (law : ComplexDatumLaw Q.core) (cut : PacketRestriction D.field.core Q.core)
    (read : EqOn Q.value f Q.core.realDomain) (positive : Q.Positive)
    (strict : ∀ sign ν, (Q.core.tree.array sign).coeff ν ≠ 0 → 0 < ν)
    (an : AnalyticOnNhd ℝ f D.field.core.realDomain) (q : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ x ∈ D.sourceBall r a,
      x ∈ D.field.core.realDomain ∧ ‖iteratedFDeriv ℝ q f x‖ < ε := by
  apply uncut.regime_ball
  intro B
  have limit := Route.selected_strict_operator_jets (B := B) law cut read positive strict
    B.point id strictMono_id B.ordinary_converges (fun _ => rfl)
    (Eventually.of_forall fun a => an _ (B.admissible a)) q
  exact (limit.eventually (ball_mem_nhds _ pos)).mono fun _ h => mem_ball_zero_iff.mp h

#print axioms NoCut.regime_ball
#print axioms NoCut.strict_jets

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
