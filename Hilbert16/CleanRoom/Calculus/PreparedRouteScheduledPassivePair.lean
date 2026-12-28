import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonParameter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveEntry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixAnalytic
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
/-! # One earlier input under repeated passive insertions -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

variable {p : ScheduledPreparedPosition source (E.n+E.k)}
    {q : ScheduledPreparedPosition source (D.n+D.k)} {r : ScheduledPreparedRetention E D}
    {g : ScheduledPreparedRetention p.before q.before} {s : ℕ → ℕ}
    {compare : ScheduledPreparedRetention.SlotComparison source}

/-- The earlier occurrence reads the selected external input
and no other entry of that occurrence varies in the associated
coordinate direction.
Source: `05-elimination.tex:233–269,636–658,936–968`. -/
def ScheduledPassivePair (E : ScheduledPreparedEndpoint source)
    (p : ScheduledPreparedPosition source (E.n+E.k))
    (ξ : Fin (E.n+E.k)) (η : Fin (p.before.n+p.before.k)) : Prop :=
  ∀ᶠ x in E.sourceFilter, p.input x η = x ξ ∧
    fderiv ℝ p.input x (Pi.single ξ 1) = Pi.single η 1

private theorem read_single {i : Fin (E.n+E.k)} :
    r.project (Pi.single (r.position i) (1:ℝ)) = Pi.single i 1 := by
  rw [r.project_eq]
  funext j
  simp only [coordinateSelector_apply, Pi.single_apply, r.position_injective.eq_iff]

variable {ξ : Fin (E.n+E.k)} {η : Fin (p.before.n+p.before.k)}

set_option maxHeartbeats 800000 in
theorem ScheduledPassivePair.retest (held : ScheduledPassivePair E p ξ η)
    (whole : r.Chronological s compare) (old : E.NoCut) (graph : D.GraphRecipe)
    (prior : p ∈ E.path) (member : q ∈ D.path) (ins : r.sameInsertion g)
    (germ : ∀ᶠ x in D.sourceFilter, ∀ᶠ y in 𝓝 x, g.project (q.input y) = p.input (r.project y)) :
    ScheduledPassivePair D q (r.position ξ) (g.position η) := by
  have move := r.project_source whole.1
  filter_upwards [germ, move.eventually held, move.eventually old.source_inside,
    (whole.noCut old).source_inside] with x read step hx hy
  have eq : g.project ∘ q.input =ᶠ[𝓝 x] p.input ∘ r.project := read
  have f := (E.position_analytic prior _ hx).differentiableAt
  have inside := (D.position_analytic member _ hy).differentiableAt
  constructor
  · have h := (congrFun read.self_of_nhds η).trans step.1
    rw [g.project_eq, r.project_eq] at h
    exact h
  have derivative : g.project (fderiv ℝ q.input x (Pi.single (r.position ξ) 1)) = Pi.single η 1 := by
    have single := read_single (r := r) (i := ξ)
    rw [g.project_eq, r.project_eq] at eq
    rw [r.project_eq] at f single step
    rw [g.project_eq]
    have same := eq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (ContinuousLinearMap.differentiableAt _) inside,
      fderiv_comp _ f (ContinuousLinearMap.differentiableAt _), ContinuousLinearMap.fderiv,
      ContinuousLinearMap.fderiv] at same
    have h := congrArg (fun L : Space (D.n+D.k) →L[ℝ] Space (p.before.n+p.before.k) =>
      L (Pi.single (r.position ξ) 1)) same
    simp only [ContinuousLinearMap.comp_apply, single] at h
    exact h.trans step.2
  funext j
  by_cases kept : j ∈ range g.position
  · obtain ⟨i, rfl⟩ := kept
    have hj := congrFun (derivative.trans (read_single (r := g) (i := η)).symm) i
    rw [g.project_eq] at hj
    exact hj
  obtain ⟨z, name, extra⟩ := scheduled_matching_parameter ins (scheduled_suffix_free prior).1.symm
    (scheduled_suffix_free member).1.symm whole.2.1 kept
  have other : z ≠ r.position ξ := fun h => extra ⟨ξ, h.symm⟩
  have ne : j ≠ g.position η := fun h => kept ⟨η, h.symm⟩
  rw [scheduled_passive_derivative whole graph extra member name.symm _ hy,
    Pi.single_eq_of_ne other, Pi.single_eq_of_ne ne]


#print axioms ScheduledPassivePair.retest

end Hilbert16.CleanRoom.Route
