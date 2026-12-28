import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBackgroundBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonGerms
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RealInputs
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # The real argument neighborhoods of every analytic operation -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source} {β : Space E.m} {s : ℕ → ℕ}
  {σ : Fin D.n → Fin E.n} {τ : Fin D.k → Fin E.k}
  {q : ℕ} {G : ComplexSpace q → ℂ} {U : Set (ComplexSpace q)}
  {args : Fin q → PacketFormula (D.d + 1) D.n D.m D.k}

theorem ScheduledPreparedFormationOn.argument_limits (formation : ScheduledPreparedFormationOn source)
    (uncut : D.NoCut) (valid : Stage.wellFormed D.slots D.anchors (.analytic q G U args)) :
    ∃ c : Space q, (fun i => (c i : ℂ)) ∈ U ∧
      ∀ i, Tendsto (value D.slots (args i)) D.sourceFilter (𝓝 (c i)) := by
  obtain ⟨_, _, _, legal, bounded, z, inside, converge⟩ := valid
  have limits (i : Fin q) : ∃ t : ℝ, Tendsto (value D.slots (args i)) D.sourceFilter (𝓝 t) := by
    obtain ⟨read⟩ := formation (ScheduledPreparedRawStack.start D.chain) (args i) (legal i)
    obtain ⟨L⟩ := read.ordinary_limit (read.positive_of_bound (bounded i))
    exact ⟨_, uncut.operand_limit read L⟩
  choose c limit using limits
  refine ⟨c, ?_, limit⟩
  have anchors := (ScheduledPreparedEndpoint.near_self D).tendsto_source strictMono_id
  have actual : (fun i => (c i : ℂ)) = z := by
    apply tendsto_nhds_unique _ converge
    refine tendsto_pi_nhds.mpr fun i => ?_
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp ((limit i).comp anchors)
  rwa [actual]

/-- Every old argument tuple stays in a smaller ball in its
holomorphic evaluation domain. This is obtained from the positive
readings of the original operands before checking the new formulas.
Source: `05-elimination.tex:319–332,439–489`. -/
theorem ScheduledPreparedFormationOn.inside_selection (formation : ScheduledPreparedFormationOn source)
    (uncut : D.NoCut) (injectOrd : Function.Injective σ) (injectFree : Function.Injective τ)
    (hs : StrictMono s) (maps : E.SendsBalls D (select σ τ) s)
    {u : ℕ → ℕ} {z : ℕ → Space (E.n + E.k)} {p : ℕ} {W : ℕ → ℝ}
    (near : E.NearSamples u z) (hu : StrictMono u) (power : 1 ≤ p)
    (small : Tendsto W atTop (𝓝 0)) (f : PacketFormula (D.d + 1) D.n D.m D.k)
    (valid : Stage.wellFormed D.slots D.anchors f) :
    InsideIn z W p (frozenSlice E.oldFree z)
      (fun _ i => (D.slots i).value ∘ select σ τ)
      (fun _ => D.field.scale ∘ select σ τ) (f.map id σ τ id) := by
  induction f with
  | base _ | ordinary _ | const _ | monomial _ => exact trivial
  | add _ _ h₁ h₂ | mul _ _ h₁ h₂ => exact ⟨h₁ valid.1, h₂ valid.2⟩
  | deriv _ _ ih | freeDeriv _ _ ih => exact ih valid
  | analytic q G U args ih =>
    obtain ⟨c, inside, limit⟩ := formation.argument_limits uncut valid
    obtain ⟨openU, analytic, _, legal, _⟩ := valid
    obtain ⟨r, hr, room⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((realPoints_open openU).mem_nhds (show c ∈ realPoints U from inside))
    refine ⟨fun i => ih i (legal i), openU, analytic, c, r, hr, room, 1, one_pos, ?_⟩
    have tuple : Tendsto (fun x => fun i => value D.slots (args i) (select σ τ x))
        E.sourceFilter (𝓝 c) :=
      tendsto_pi_nhds.mpr fun i => (limit i).comp (maps.tendsto_source hs)
    have radius : Tendsto (fun a => 1 * W a ^ p) atTop (𝓝 0) := by
      simpa only [one_mul, zero_pow (show p ≠ 0 by omega)] using small.pow p
    have tests := near.on_balls hu radius (tuple.eventually (ball_mem_nhds _ (half_pos hr)))
    filter_upwards [tests] with a ha x hx
    have same (i : Fin q) := congrFun
      (eval_select injectOrd injectFree (fun j => (D.slots j).value) D.field.scale (args i)) x
    exact (congrArg (· ∈ ball c (r / 2)) (funext same)).mpr (ha x hx)

#print axioms ScheduledPreparedFormationOn.argument_limits
#print axioms ScheduledPreparedFormationOn.inside_selection

end Hilbert16.CleanRoom.Route
