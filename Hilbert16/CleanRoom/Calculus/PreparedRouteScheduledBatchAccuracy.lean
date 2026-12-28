import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledErrorComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixJetBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorAccuracy
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.TaylorErrors
import Hilbert16.Retest.PrefixSupport
/-! # Differentiated comparison on the solved product -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledBatch

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m n k t : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {w : Fin (D.d + 1)}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {v : Fin t → Space (D.n + D.k) → ℝ}
  (S : ScheduledBatch D.chain v)
  (G : ScheduledRatioGraph S.history.endpoint (S.kept w) ν r)

theorem forward (uncut : D.NoCut) (order : ℕ) :
    G.result.ForwardJets (S.composite G).map order := by
  rw [S.composite_map]
  obtain ⟨i, mem⟩ := G.position
  exact G.result.chain.position_forward_jets (G.uncut (S.uncut uncut)) order
    ⟨_, i, G.chart.map, G.chart.subsequence, G.chart.strictMono⟩ mem

/-- All derivatives include the dependence of the transverse
solution on the remaining inputs. The comparison is between a
literal output slot and the operand at the center with the same
other inputs. The width on the right is evaluated at the actual
arguments of the solved graph.
Source: `05-elimination.tex:264–281,307–332,334–337`. -/
theorem accuracy (uncut : D.NoCut) (form : ScheduledRatio r) (strict : 0 < ν)
    (axis : Fin D.n) (center : D.b axis = 0)
    (coordinate : ∀ x ∈ D.field.core.realDomain, (D.slots w).value x = x (Fin.castAdd D.k axis))
    (i : Fin t) {f : Space (D.n + D.k) → ℝ} (read : ScheduledPreparedState.Reading D.slots D.anchors f)
    (positive : (read.next.fields read.slot).Positive) (order target : ℕ)
    (operand : v i = reverseTaylor (Fin.castAdd D.k axis) (target + order + 1) f) :
    let M := (S.composite G).map
    let field := (G.result.slots (G.slot (S.output i))).value
    let centered := f ∘ transverseCenter (Fin.castAdd D.k axis) ∘ M
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in G.result.sourceFilter,
      ∀ j ≤ order, ‖iteratedFDeriv ℝ j (field - centered) x‖ ≤ C * D.field.monomial ν (M x) ^ target := by
  intro M field centered
  let ξ := Fin.castAdd D.k axis
  let g := reverseTaylorError ξ (target + order + 1) f
  let W := monomialValue D.field (exponentCoordinates D.m ν)
  have old := S.inputs G uncut
  have inside := (G.uncut (S.uncut uncut)).source_inside
  have strictW : 0 < exponentOfCoordinates D.m (exponentCoordinates D.m ν) := by
    rwa [exponentOfCoordinates_coordinates]
  obtain ⟨K, hK, estimate⟩ := uncut.taylor_accuracy read positive axis order target
    (show 0 < |r D.b| + 1 by positivity) (W := W)
    (Eventually.of_forall fun _ => Real.exp_pos _) (uncut.monomial_zero strictW)
  obtain ⟨_, _, an⟩ := uncut.operand_jets read positive 0
  have centeredInputs := ScheduledPreparedEndpoint.center_inputs (D := D) axis center
  obtain ⟨C, hC, applyBound⟩ := (S.forward G uncut order).error
    (inside.mono fun x hx => (S.composite G).analytic x hx)
  have inner : ∀ᶠ x in G.result.sourceFilter, AnalyticAt ℝ g (M x) ∧
      ∀ j ≤ order, ‖iteratedFDeriv ℝ j g (M x)‖ ≤ K * W (M x) ^ target := by
    filter_upwards [old.eventually estimate, S.width_bound G uncut form axis coordinate,
      old.eventually an, old.eventually (centeredInputs.eventually an)] with x bound size here there
    exact ⟨analyticAt_reverseTaylorError _ _ here.1 there.1, bound size⟩
  refine ⟨C * K, mul_pos hC hK, ?_⟩
  filter_upwards [inside, applyBound g (fun x => K * W (M x) ^ target) inner] with x hx bounds j hj
  have literal : field - centered =ᶠ[𝓝 x] g ∘ M := by
    filter_upwards [G.result.field.core.realDomain_open.mem_nhds hx] with y hy
    exact congrArg (· - centered y) ((S.outputs G i y hy).trans (congrFun operand _))
  rw [(literal.iteratedFDeriv ℝ j).eq_of_nhds, mul_assoc]
  exact bounds j hj

#print axioms forward
#print axioms accuracy

end Hilbert16.CleanRoom.Route.ScheduledBatch
