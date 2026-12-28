import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayInventory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorUnitStore
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # Power bounds at the selected lower samples -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ChargedSince

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest

variable {p q : ScheduledPreparedPosition source (E.n+E.k)}

private theorem count (hp : p ∈ E.path) : p.before.m = E.m := by
  obtain ⟨_, _, _, _, start, _⟩ := E.chain.suffix_map p hp
  have eq := p.before.chain.initial_signature
  rw [start] at eq
  exact eq.1.symm.trans E.chain.initial_signature.1

private theorem matching {m l : ℕ} (same : m = l) (γ : Space m) :
    ∃ δ : Space l, HEq γ δ ∧ (⟨m, γ⟩ : Σ n, Space n) = ⟨l, δ⟩ ∧
      (exponentOfCoordinates m γ < 0 → exponentOfCoordinates l δ < 0) := by
  subst l
  exact ⟨γ, HEq.rfl, rfl, id⟩

private theorem extend {m l : ℕ} (same : m = l) {γ : Space m} {δ : Space l} (eq : HEq γ δ)
    (e : Fin m ↪o Fin l) (keep : ∀ i, (e i).val = i.val) : extendScaleCoefficient e γ = δ := by
  subst l
  obtain rfl := eq_of_heq eq
  funext j
  have read := extendScaleCoefficient_old e γ j
  rw [show e j = j from Fin.ext (keep j)] at read
  exact read

theorem at_position (hp : p ∈ E.path)
    {γ : Space p.before.m} {δ : Space E.m} (eq : HEq γ δ)
    {x : Space (E.n+E.k)} (hx : x ∈ E.field.core.realDomain) :
    monomialValue p.before.field γ (p.input x) = monomialValue E.field δ x := by
  obtain ⟨M, maps, keep, _⟩ := E.chain.suffix_map p hp
  have h := scheduled_monomial_map (D := p.before) (E := E) M γ x hx
  rw [extend (count hp) eq M.oldNode keep, maps] at h
  exact h.symm

/-- Each reciprocal in the finite suffix has a denominator lower
bound at the earlier reference supplied by the lower calculation.
The estimate is obtained by projecting from the position at which
that occurrence was used.
Source: `05-elimination.tex:264–281,436–461,495–526`. -/
theorem samples {β : Space E.m}
    (paid : ChargedSince E (p.before.path.length+1) β)
    (uncut : E.NoCut) (hp : p ∈ E.path)
    (γ : Space p.before.m) (used : γ ∈ ScheduledReplayTail.inventory E p p.before.m)
    (neg : exponentOfCoordinates p.before.m γ < 0) :
    ∃ N : ℕ, ∀ᶠ a in atTop, monomialValue E.field β (E.anchors.point a) ^ N ≤
      p.before.field.monomial (exponentOfCoordinates p.before.m (-γ))
        (p.input (E.anchors.point a)) := by
  obtain ⟨q, hq, after, member⟩ := used
  obtain ⟨δ, eq, pair, strict⟩ := matching ((count hp).trans (count hq).symm) γ
  rw [pair] at member
  obtain ⟨b, hb, N, on⟩ := paid q hq after δ member (strict neg)
  obtain ⟨ν, same, _⟩ := matching (count hp) γ
  have inputs := (E.chain.suffix_balls uncut q hq).tendsto_source q.strict
  refine ⟨N, ?_⟩
  filter_upwards [(E.near_self.tendsto_source strictMono_id).eventually (inputs.eventually on)] with a bound
  have hx := E.anchors.admissible a
  have current := (at_position hp same hx).trans (at_position hq (eq.symm.trans same) hx).symm
  rw [← at_position hq hb hx]
  simp only [RealPacketField.monomial, exponentCoordinates_ofCoordinates]
  exact bound.2.trans_eq ((congrArg Inv.inv current.symm).trans
    (Factors.exponential_neg γ (p.before.field.scale (p.input (E.anchors.point a)))).symm)

#print axioms at_position
#print axioms samples

end Hilbert16.CleanRoom.Route.ChargedSince
