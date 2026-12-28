import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthRatio
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The width at the physical input and the lower reference records -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E : ScheduledPreparedEndpoint source}

/-- Choose the physical inputs on the same earlier chart that reads
the selected root of the lower monomial at the center. All the
reference records can remain at their actual values from the lower
map. No scale is evaluated at a displaced approximate hit.
Source: `05-elimination.tex:233–269,387–400,750–767`. -/
theorem scheduled_fitted_input (formation : ScheduledPreparedFormationOn source)
    (family : ScheduledRetestFamily E) (graph : E.GraphRecipe) (uncut : E.NoCut)
    (p : ScheduledPreparedPosition source (E.n + E.k)) (hp : p ∈ E.path)
    (ν : FlagExponent E.m) (positive : 0 < ν) (l : ℕ) (hl : 0 < l)
    (t : ℕ → ℕ) (ht : StrictMono t) (y : ℕ → Space (p.before.n + p.before.k))
    {K : ℝ} (pos : 0 < K)
    (close : ∀ᶠ a in atTop, dist (y a) (p.input (E.anchors.point (t a))) ≤
      K * preparedCenterRoot E.field ν l (E.anchors.point (t a)))
    (fixed : ∀ᶠ a in atTop, ∀ i, y a (Fin.natAdd p.before.n (p.before.oldFree i)) =
      p.input (E.anchors.point (t a)) (Fin.natAdd p.before.n (p.before.oldFree i)))
    {ok : ℕ → Prop} (late : ∀ᶠ a in atTop, ok a) :
    ∃ (e : Fin E.m ↪o Fin p.before.m) (s : ℕ → ℕ) (C : p.before.Correction),
      (∀ i, (e i).val = i.val) ∧ StrictMono s ∧ C.index = p.index ∘ t ∘ s ∧
      (∀ a, ok (s a)) ∧ (∀ a, C.result.anchors.point a = y (s a)) ∧
      C.result.chain.index = E.chain.index ∘ t ∘ s ∧ C.result.chain.initial = E.chain.initial ∧
      C.result.GraphRecipe ∧ C.result.NoCut ∧ ScheduledCurrentRetest C.result ∧
      0 < scheduledWidthExponent e ν l ∧
      (∀ x ∈ E.field.core.realDomain, p.before.field.monomial (scheduledWidthExponent e ν l)
        (p.input x) = preparedCenterRoot E.field ν l x) ∧
      Tendsto (fun a => C.result.field.monomial (scheduledWidthExponent e ν l) (C.result.anchors.point a) /
        preparedCenterRoot E.field ν l (E.anchors.point (t (s a)))) atTop (𝓝 1) := by
  obtain ⟨e, keep, initial, recipe, free, clock, _, sends, strict, reads⟩ :=
    scheduled_earlier_width graph uncut p hp ν positive l hl
  let x := p.input ∘ E.anchors.point ∘ t
  have near : p.before.NearSamples (p.index ∘ t) x :=
    fun r hr => ht.tendsto_atTop.eventually (sends.near_samples r hr)
  have read (a : ℕ) : p.before.field.monomial (scheduledWidthExponent e ν l) (x a) =
      preparedCenterRoot E.field ν l (E.anchors.point (t a)) :=
    (reads _ (E.anchors.admissible _)).2.2
  have bound : ∀ᶠ a in atTop, dist (y a) (x a) ≤ K * p.before.field.monomial
      (scheduledWidthExponent e ν l) (x a) :=
    close.mono fun a h => by rw [read]; exact h
  obtain ⟨actual, ratio⟩ := near.width_ratio (p.strict.comp ht) free formation strict pos bound fixed
  obtain ⟨s, C, hs, idx, points, good⟩ := actual.correct (p.strict.comp ht) free late
  have start := C.initial.trans initial
  refine ⟨e, s, C, keep, hs, idx, good, points, ?_, start, C.graph recipe, C.uncut free,
    family _ start (C.graph recipe) (C.uncut free), strict, fun z hz => (reads z hz).2.2, ?_⟩
  · rw [C.clock, idx, clock]
    rfl
  · refine (ratio.comp hs.tendsto_atTop).congr fun a => ?_
    rw [Function.comp_apply, points, read]
    rfl

#print axioms scheduled_fitted_input

end Hilbert16.CleanRoom.Route
