import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRealizedMonomial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedTrace
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPendingBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInheritedFit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReturnedPower
/-! # The power at the independent earlier position -/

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


variable {Tag' : Type} {m' k' n' d' : ℕ} {F' : FlagSignature m' k'} {free' : Fin k₀ ↪o Fin k'}
    {b' : Space n'} {u' : Space 1}
    {Y' : Fin (d'+1) → RealPacketField Tag' F' (n'+1) (Fin.append b' u')}
    {B' : PacketRegimeWitness (Y' 0).core} {H' : ScheduledPreparedChain source free' Y' B'}
    {i' : Fin (d'+1)} {p' l' : ℕ} {C' : ScheduledEvenCenter H' i' p' l'} {V' : C'.VisibleCall}


namespace Terminal.Records

variable {T₀ : Terminal V} {D : T₀.Supply} {I : T₀.Occurrence D}
    {R} (J : Records I R) {μ : FlagExponent I.position.before.m}

theorem matched_width (formation : ScheduledPreparedFormationOn source) (ok : E.NoCut) (pos : 0 < μ)
    (same : HEq (exponentCoordinates I.position.before.m μ) (exponentCoordinates D.chart.m D.exponent))
    {a : ℕ} (depth : 1 ≤ a) (accuracy : J.Accurate a) :
    ∃ W : J.Width μ, HEq (exponentCoordinates R.position.before.m (raiseExponent J.g.node μ))
      (exponentCoordinates E.m W.ν) := by
  have positive := raiseExponent_strictMono J.g.node pos
  change raiseExponentAdd J.g.node 0 < _ at positive
  rw [map_zero] at positive
  obtain ⟨ν, high, read, coords⟩ := scheduled_later_width (E := E) R.position R.member positive
  refine ⟨⟨ν, high, read, (J.realized_limit formation pos same depth accuracy).congr' ?_⟩, coords⟩
  have move := (E.chain.suffix_balls ok R.position R.member).near_samples.tendsto_source R.position.strict
  filter_upwards [move.eventually J.reads] with b h
  exact congrArg (· / J.ρ b) ((read _ (E.anchors.admissible b)).trans (h.self_of_nhds.monomial μ)).symm

theorem Width.previous {J : Records I R} (W : J.Width μ) (M : ℕ) (hl : 0 < l)
    (same : HEq (exponentCoordinates R.position.before.m (raiseExponent J.g.node μ))
      (exponentCoordinates E.m W.ν))
    (F₁ : R.Fit (W.exponent M) 0) :
    ∀ᶠ x in R.position.before.sourceFilter,
      R.position.before.field.monomial (scheduledWidthExponent F₁.node (W.exponent M) l) x =
        I.position.before.field.monomial μ (J.g.project x) ^ (M+1) := by
  obtain ⟨_, _, _, _, start, _⟩ := E.chain.suffix_map _ R.member
  have size := R.position.before.chain.initial_signature
  rw [start] at size
  filter_upwards [J.reads] with x h
  exact (scheduled_returned_power (D := R.position.before) F₁.node F₁.keeps
    (E.chain.initial_signature.1.symm.trans size.1) hl same M x).trans
    (congrArg (· ^ (M+1)) (h.self_of_nhds.monomial μ))

end Terminal.Records

namespace Terminal.Parent.Location

variable {T₀ : Terminal V} {Q : V'.Past H.endpoint} {β : Space m} {S : T₀.Parent Q β}
    {D : S.terminal.Supply} {I : S.terminal.Occurrence D} {K : T₀.Occurrence (S.lower D)}
    {R} {L : S.Location I K} {J : Records K R} (Z : L.Trace J)

theorem at_earlier (L : S.Location I K) {μ : FlagExponent I.position.before.m} {ν : FlagExponent K.position.before.m}
    (pos : 0 < μ) (same : HEq (exponentCoordinates I.position.before.m μ)
      (exponentCoordinates K.position.before.m ν))
    (x : Space (K.position.before.n+K.position.before.k))
    (hx : x ∈ K.position.before.field.core.realDomain) :
    I.position.before.field.monomial μ (L.input x) = K.position.before.field.monomial ν x := by
  obtain ⟨η, _, read, eq⟩ := scheduled_later_width (E := K.position.before) _ L.member pos
  have h : η = ν := by
    rw [← exponentOfCoordinates_coordinates _ η, eq_of_heq (eq.symm.trans same),
      exponentOfCoordinates_coordinates]
  subst η
  exact (read _ hx).symm

theorem Trace.returned_width {μ : FlagExponent I.position.before.m} {ν : FlagExponent K.position.before.m}
    (pos : 0 < μ) (same : HEq (exponentCoordinates I.position.before.m μ)
      (exponentCoordinates K.position.before.m ν)) :
    ∀ᶠ x in R.position.before.sourceFilter,
      I.position.before.field.monomial μ (Z.g.project (Z.prior.position.input x)) =
        K.position.before.field.monomial ν (J.g.project x) := by
  filter_upwards [Z.read, J.history.maps.eventually (uncut K).source_inside] with x read hx
  rw [read.self_of_nhds]
  exact at_earlier L pos same _ hx

end Terminal.Parent.Location

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
