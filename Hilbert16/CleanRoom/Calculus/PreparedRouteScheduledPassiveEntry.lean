import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonParameter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveInputs
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveSuffix
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixAnalytic
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
/-! # A passive parameter at a matched earlier position -/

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

open Hilbert16.CleanRoom.ScheduledPreparedRetention

variable {p : ScheduledPreparedRetention D E} {s : ℕ → ℕ} {compare : SlotComparison source}
  {q : ScheduledPreparedPosition source (E.n+E.k)}
  {ξ : Fin (E.n+E.k)} {η : Fin (q.before.n+q.before.k)}

theorem scheduled_added_ordinary (pass : p.Passive) {i : Fin E.n}
    (fresh : Fin.castAdd E.k i ∉ range p.position) :
    i.val < E.n - D.n := by
  by_contra! h
  let z : Fin D.n := ⟨i.val - (E.n - D.n), by omega⟩
  have eq : p.ordinary z = i := Fin.ext ((pass.1 z).trans (Nat.add_sub_of_le h))
  exact fresh ⟨Fin.castAdd D.k z, by rw [position, Fin.addCases_left, eq]⟩

/-- An inserted parameter has the same value at the earlier
independent position, for arbitrary inputs in the final domain.
It may be an ordinary remainder or a free scale.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,836–849`. -/
theorem scheduled_passive_entry (whole : p.Chronological s compare) (graph : E.GraphRecipe)
    (fresh : ξ ∉ range p.position) (member : q ∈ E.path) (name : ScheduledSameInput E q.before ξ η)
    (x : Space (E.n+E.k)) (hx : x ∈ E.field.core.realDomain) : q.input x η = x ξ := by
  rcases name with ⟨i, j, eq, rfl, rfl⟩ | ⟨i, j, eq, rfl, rfl⟩
  · exact E.chain.passive_suffix graph whole.fixesFirst q member i j eq
      (scheduled_added_ordinary whole.2.1 fresh) x
  · exact (scheduled_suffix_free member).2 x hx i j eq

theorem scheduled_passive_derivative (whole : p.Chronological s compare) (graph : E.GraphRecipe)
    (fresh : ξ ∉ range p.position) (member : q ∈ E.path) (name : ScheduledSameInput E q.before ξ η)
    (x : Space (E.n+E.k)) (hx : x ∈ E.field.core.realDomain) (v : Space (E.n+E.k)) :
    fderiv ℝ q.input x v η = v ξ := by
  let P : Space (q.before.n+q.before.k) →L[ℝ] ℝ := .proj η
  let Q : Space (E.n+E.k) →L[ℝ] ℝ := .proj ξ
  have eq : P ∘ q.input =ᶠ[𝓝 x] Q := by
    filter_upwards [E.field.core.realDomain_open.mem_nhds hx] with y hy
    exact scheduled_passive_entry whole graph fresh member name y hy
  have same := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ P.differentiableAt (E.position_analytic member x hx).differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv] at same
  exact congrArg (fun L : Space (E.n+E.k) →L[ℝ] ℝ => L v) same


#print axioms scheduled_added_ordinary
#print axioms scheduled_passive_entry
#print axioms scheduled_passive_derivative

end Hilbert16.CleanRoom.Route
