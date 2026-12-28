import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteFrozenLimit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledMonomialLimit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledMovingFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Limiting germs of the compared operands -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source} {β : Space E.m} {s : ℕ → ℕ}
  {order target : ℕ} {f : Space (D.n + D.k) → ℝ} {g : Space (E.n + E.k) → ℝ}

theorem NoCut.operand_limit (uncut : D.NoCut)
    (read : ScheduledPreparedState.Reading D.slots D.anchors f)
    (L : OrdinaryPacketLimit (read.next.fields read.slot)) :
    Tendsto f D.sourceFilter (𝓝 (L.value D.b)) := by
  refine tendsto_def.mpr fun U hU => uncut.source_test (test := fun x => f x ∈ U) ?_
  intro W
  exact (OrdinaryPacketLimit.tendsto_of_frozen (A := W) L read.restriction read.value_on_result
    W.point id strictMono_id W.ordinary_converges (fun _ => rfl)).eventually hU

/-- Two spare powers suffice to identify the full limiting germ.
The selected center inputs may have shifted at previously inserted
free positions. The original free positions remain fixed.
Source: `05-elimination.tex:319–332,439–489`. -/
theorem Compares.coefficients {σ : Fin D.n → Fin E.n} {τ : Fin D.k → Fin E.k}
    (close : E.Compares β order (target + 1 + 1) g (f ∘ select σ τ))
    (formation : Route.ScheduledPreparedFormationOn source)
    (uncut : D.NoCut) (good : E.NoCut) (strict : 0 < exponentOfCoordinates E.m β)
    (base : ∀ i, E.b (σ i) = D.b i) (hs : StrictMono s) (maps : E.SendsBalls D (select σ τ) s)
    (read : ScheduledPreparedState.Reading D.slots D.anchors f)
    (pos : (read.next.fields read.slot).Positive) (L : OrdinaryPacketLimit (read.next.fields read.slot))
    (out : ScheduledPreparedState.Reading E.slots E.anchors g) :
    let π := coordinateSelector (𝕜 := ℝ) σ
    let analytic := L.analytic_at.comp_of_eq (π.analyticAt E.b) (funext base)
    (out.next.fields out.slot).Positive ∧
      ∀ side, ((out.next.fields out.slot).core.tree.array side).coeff 0 =
        realCoefficientGerm (L.value ∘ π) analytic := by
  intro π analytic
  have limit := close.tendsto good strict ((uncut.operand_limit read L).comp (maps.tendsto_source hs))
  have positive := out.positive_of_bound (bounded_of_tendsto (D := E) limit)
  obtain ⟨K⟩ := out.ordinary_limit positive
  obtain ⟨δ, hδ, estimates⟩ :=
    OrdinaryPacketLimit.uniform_of_restriction (A := E.anchors) K out.restriction out.value_on_result
  obtain ⟨r, hr, error⟩ := source_frozen (D := E) (close.value good strict)
  have old := maps.near_samples.moving_free hs uncut read pos L
  have project : Tendsto π (𝓝 E.b) (𝓝 D.b) := by
    rw [← show π E.b = D.b from funext base]
    exact π.continuous.tendsto _
  have same : K.value =ᶠ[𝓝 E.b] L.value ∘ π := by
    filter_upwards [ball_mem_nhds _ hδ, ball_mem_nhds _ hr, project.eventually old,
      formation.strict_frozen E β strict] with t near room test small
    let x (a : ℕ) := Fin.append t (packetFreeInput (E.anchors.point a))
    have current : Tendsto (fun a => g (x a)) atTop (𝓝 (K.value t)) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      exact (estimates ε hε).mono fun _ h => by rw [Real.dist_eq]; exact h t near
    have previous : Tendsto (fun a => f (select σ τ (x a))) atTop (𝓝 (L.value (π t))) := by
      refine test.congr fun a => congrArg f ?_
      funext j
      induction j using Fin.addCases with
      | left i => simp only [x, π, Fin.append_left, select_ordinary, coordinateSelector_apply]
      | right i => simp only [x, Function.comp_apply, packetFreeInput, Fin.append_right, select_free]
    have decay : Tendsto (fun a => g (x a) - f (select σ τ (x a))) atTop (𝓝 0) := by
      have major := small.pow (target+1)
      rw [zero_pow (Nat.succ_ne_zero _)] at major
      refine squeeze_zero_norm' ?_ major
      filter_upwards [error] with a ha
      rw [Real.norm_eq_abs]
      exact ha t room
    exact sub_eq_zero.mp (tendsto_nhds_unique (current.sub previous) decay)
  refine ⟨positive, fun side => ?_⟩
  rw [K.zero_coefficient]
  apply Subtype.ext
  exact Germ.coe_eq.mpr (same.mono fun _ eq => congrArg Complex.ofReal eq)

#print axioms NoCut.operand_limit
#print axioms Compares.coefficients

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
