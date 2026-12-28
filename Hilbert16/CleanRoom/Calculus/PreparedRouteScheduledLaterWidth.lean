import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorUnitStore
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The strict width at a later point of the same calculation -/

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

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest

theorem scheduled_later_width (p : ScheduledPreparedPosition source (E.n+E.k)) (member : p ∈ E.path)
    {μ : FlagExponent p.before.m} (pos : 0 < μ) :
    ∃ ν : FlagExponent E.m, 0 < ν ∧
      (∀ x ∈ E.field.core.realDomain, E.field.monomial ν x = p.before.field.monomial μ (p.input x)) ∧
      HEq (exponentCoordinates p.before.m μ) (exponentCoordinates E.m ν) := by
  obtain ⟨M, maps, keep, _, start, _⟩ := E.chain.suffix_map p member
  have count : p.before.m = E.m := by
    have old := p.before.chain.initial_signature
    rw [start] at old
    exact old.1.symm.trans E.chain.initial_signature.1
  have positive := raiseExponent_strictMono M.oldNode pos
  change raiseExponentAdd M.oldNode 0 < _ at positive
  rw [map_zero] at positive
  refine ⟨raiseExponent M.oldNode μ, positive, ?_, ?_⟩
  · intro x hx
    rw [← maps]
    simpa only [RealPacketField.monomial, raiseExponent, exponentCoordinates_ofCoordinates,
      monomialValue] using scheduled_monomial_map (D := p.before) (E := E) M
        (exponentCoordinates p.before.m μ) x hx
  · rw [raiseExponent, exponentCoordinates_ofCoordinates]
    suffices h : ∀ {a b : ℕ} (e : Fin a ↪o Fin b), a = b → (∀ j, (e j).val = j.val) →
        ∀ β : Space a, HEq β (extendScaleCoefficient e β) from h M.oldNode count keep _
    intro a b e size same β
    subst b
    apply heq_of_eq
    funext j
    have eq := extendScaleCoefficient_old e β j
    rw [show e j = j from Fin.ext (same j)] at eq
    exact eq.symm


#print axioms scheduled_later_width

end Hilbert16.CleanRoom.Route
