import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterIterated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterAdvance
/-! # Propagation of an earlier equation through a change of inputs -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

open Hilbert16.FlagSequences ScheduledComparedLift


/-- Read the original equation on the independent product, before
the later unknowns are solved. The monomial in this comparison
measures the cost of the old part of the calculation.
Source: `05-elimination.tex:233–269,387–400,436–461,653–673`. -/
structure Passage (V : C.VisibleCall) (E D : ScheduledPreparedEndpoint source)
    (f : Space (D.n+D.k) → Space (E.n+E.k)) (β : Space E.m) (γ : Space D.m) : Prop where
  moves : Tendsto f D.sourceFilter E.sourceFilter
  local_map : ∀ᶠ x in D.sourceFilter, ContinuousAt f x
  factor : ∀ᶠ x in D.sourceFilter, monomialValue D.field γ x = monomialValue E.field β (f x)
  marks : ∀ M : Mark V E, M.Paid β →
    ∃ Q : Mark V D, Q.Paid γ ∧ ∀ᶠ x in D.sourceFilter, Q.input =ᶠ[𝓝 x] M.input ∘ f

namespace Passage

variable {D J : ScheduledPreparedEndpoint source}
    {f : Space (D.n+D.k) → Space (E.n+E.k)} {g : Space (J.n+J.k) → Space (D.n+D.k)}
    {β : Space E.m} {γ : Space D.m} {α : Space J.m}

theorem trans (first : Passage V E D f β γ) (second : Passage V D J g γ α) :
    Passage V E J (f ∘ g) β α := by
  refine ⟨first.moves.comp second.moves, ?_, ?_, ?_⟩
  · filter_upwards [second.local_map, second.moves.eventually first.local_map] with x h j
    exact j.comp h
  · filter_upwards [second.factor, second.moves.eventually first.factor] with x h j
    exact h.trans j
  intro M paid
  obtain ⟨P, cost, read⟩ := first.marks M paid
  obtain ⟨Q, charge, kept⟩ := second.marks P cost
  refine ⟨Q, charge, ?_⟩
  filter_upwards [kept, second.local_map, second.moves.eventually read] with x h cont j
  exact h.trans (cont.eventually j)

open private ScheduledComparedLift.before from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast

theorem correct (Z : E.Correction) (uncut : E.NoCut) :
    Passage V E Z.result id β β := by
  refine ⟨ScheduledComparedLift.before Z uncut, Eventually.of_forall fun _ => continuousAt_id,
    Eventually.of_forall fun _ => rfl, ?_⟩
  intro M paid
  obtain ⟨Q, eq, cost⟩ := M.advance (.plain (correction_plain Z)) paid (γ := β) HEq.rfl
  exact ⟨Q, cost, Eventually.of_forall fun _ => Filter.EventuallyEq.of_eq eq⟩

theorem retested (formation : ScheduledPreparedFormationOn source) (old : E.NoCut)
    {p : ScheduledPreparedRetention E D} (history : ScheduledPreparedRetention.Iterated E p)
    (reads : ∀ᶠ x in D.sourceFilter, ∀ᶠ y in 𝓝 x, p.AtPoint y) :
    Passage V E D p.project β (extendScaleCoefficient p.node β) := by
  refine ⟨history.maps, Eventually.of_forall fun x => (p.project_analytic x).continuousAt, ?_, ?_⟩
  · filter_upwards [reads] with x h
    simp only [monomialValue, extendScaleCoefficient_sum, h.self_of_nhds.scale]
  intro M paid
  obtain ⟨P, read, costs⟩ := M.iterated_retest formation old history
  exact ⟨P, costs _ paid, read⟩

theorem current (uncut : E.NoCut) {p : ScheduledPreparedRetention E D} {s : ℕ → ℕ}
    (whole : p.Chronological s (fun _ _ g => g.LeadingComparison)) :
    Passage V E D p.project β (extendScaleCoefficient p.node β) := by
  refine ⟨p.project_source whole.1, Eventually.of_forall fun x => (p.project_analytic x).continuousAt, ?_, ?_⟩
  · filter_upwards [p.source_readings whole.1 uncut (whole.noCut uncut)] with x h
    simp only [monomialValue, extendScaleCoefficient_sum, h.self_of_nhds.scale]
  intro M paid
  obtain ⟨P, read, costs⟩ := M.retest whole uncut
  exact ⟨P, costs _ paid, read⟩

end Passage

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
