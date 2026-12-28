import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibrationCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledMarkExposure
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveEntry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveNear
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixIterated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # A single added argument at an earlier independent position -/

set_option autoImplicit false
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


namespace Mark

variable {D W : ScheduledPreparedEndpoint source} (M : Mark V E)

/-- The lift of an earlier equation through a single insertion.
Every coordinate outside the old block is the given new argument.
Source: `05-elimination.tex:233–269,345–378,653–673`. -/
structure Adjoined (M : Mark V E)
    (D : ScheduledPreparedEndpoint source) (f : Space (D.n+D.k) → Space (E.n+E.k))
    (u : Space (D.n+D.k) → ℝ) (node : Fin E.m ↪o Fin D.m) where
  prior : Mark V D
  g : ScheduledPreparedRetention M.position.before prior.position.before
  history : ScheduledPreparedRetention.Iterated M.position.before g
  names : prior.paired = M.paired.comp g
  read : ∀ᶠ x in D.sourceFilter, ∀ᶠ y in 𝓝 x,
    g.project (prior.position.input y) = M.position.input (f y)
  extra : ∀ᶠ x in D.sourceFilter, ∀ᶠ y in 𝓝 x, ∀ i, i ∉ range g.position →
    prior.position.input y i = u y
  pay : ∀ β, M.Paid β → prior.Paid (extendScaleCoefficient node β)

theorem adjoin {p : ScheduledPreparedRetention E D} {s : ℕ → ℕ}
    (whole : p.Chronological s (fun _ _ g => g.LeadingComparison))
    (old : E.NoCut) (graph : D.GraphRecipe) (one : D.n+D.k = E.n+E.k+1)
    {ξ : Fin (D.n+D.k)} (fresh : ξ ∉ range p.position) :
    Nonempty (M.Adjoined D p.project (fun x => x ξ) p.node) := by
  obtain ⟨I⟩ := M.insertion whole old fresh
  have good := whole.noCut old
  refine ⟨⟨I.mark old good, I.paired, (I.deep.chronological I.same I.matched.2.2.1).iterated,
    rfl, I.germ, ?_, I.costs⟩⟩
  have only := scheduled_only_extra _ (I.size one) I.extra
  filter_upwards [good.source_inside] with x hx
  filter_upwards [D.field.core.realDomain_open.mem_nhds hx] with y hy i hi
  obtain rfl := only i hi
  exact scheduled_passive_entry whole graph fresh I.member I.name y hy

open private ScheduledCalibratedInput.extended from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibrationCharge

theorem expose {w : Fin (E.d+1)} {ν : FlagExponent E.m} {r : Space E.n → ℝ}
    (A₀ : ScheduledCalibratedInput E w ν r) (old : E.NoCut) (graph : E.GraphRecipe) :
    Nonempty (M.Adjoined A₀.result A₀.openInput.input
      (fun x => x (Fin.castAdd A₀.result.k A₀.openInput.axis)) A₀.openInput.node) := by
  obtain ⟨J, p, t, f, s, hs, retest, _, plain, map, moves, cont, _, count, keep,
    _, size, ξ, fresh, axis⟩ := A₀.history
  obtain ⟨P⟩ := M.adjoin retest old (retest.graphRecipe graph) size fresh
  let z : ScheduledPreparedPosition source (A₀.result.n+A₀.result.k) :=
    ⟨P.prior.position.before, P.prior.position.instruction, P.prior.position.input ∘ f,
      P.prior.position.index ∘ s, P.prior.position.strict.comp hs⟩
  let N : Mark V A₀.result :=
    ⟨z, plain.prior _ P.prior.member, P.prior.paired, P.prior.readings, P.prior.transverse,
      P.prior.solved, P.prior.passive, P.prior.history⟩
  refine ⟨⟨N, P.g, P.history, P.names, ?_, ?_, ?_⟩⟩
  · rw [map]
    filter_upwards [moves.eventually P.read, cont] with x on smooth
    exact smooth.eventually on
  · filter_upwards [moves.eventually P.extra, cont, A₀.openInput.uncut.source_inside] with x on smooth hx
    filter_upwards [smooth.eventually on, A₀.result.field.core.realDomain_open.mem_nhds hx]
      with y h hy i hi
    exact (h i hi).trans (axis _ hy)
  · intro β paid
    exact ((P.pay _ paid).plain plain).change
      (ScheduledCalibratedInput.extended p.node A₀.openInput.node count keep _)


end Mark

#print axioms Mark.adjoin
#print axioms Mark.expose

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
