import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.PreparedRouteBalancedFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteFlagComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteNestedRootClock
import Hilbert16.CleanRoom.Calculus.PreparedRouteNestedRootRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteNestedRootTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.FlagOperations
/-! # The common initial room of nested prepared retests -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.OneRateLayers
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)} {D : FlagSaturation S.flag}
  {C : RealFlagCoordinates F n b} {flag : T = FlagLift F} {e : Joint.Presented T C}
  {C' : RealFlagCoordinates F n b} {flag' : T = FlagLift F} {e' : Joint.Presented T C'}
  {u : Fin k ↪o Fin S.freeCount} {v : Fin S.freeCount ↪o Fin D.freeCount}
  {source : RootCertificate P A}

variable (old : Joint.PreparedTested (P := P) (A := A) flag e S u)
  (new : Joint.PreparedTested (P := P) (A := A) flag' e' (prepared_compose_saturation S D) (u.trans v))
  (oldEligible : FloorPlan.eligible S u) (eligible : FloorPlan.eligible D v)
  (newEligible : FloorPlan.eligible (prepared_compose_saturation S D) (u.trans v))

/-- The literal initial endpoint of one selected prepared retest. -/
abbrev scheduledRetestedStart {C : RealFlagCoordinates F n b} {flag : T = FlagLift F} {e : Joint.Presented T C}
    {U : FlagSaturation (packetOrdinaryFlag P.core A)}
    {free : Fin k ↪o Fin U.freeCount} (J : Joint.PreparedTested (P := P) (A := A) flag e U free)
    (legal : FloorPlan.eligible U free)
    (served : ScheduledPreparedRecorded J.field.core (fun _ : Fin 1 => J.field.core)) :
    ScheduledPreparedEndpoint source :=
  (ScheduledPreparedChain.startRetested (source := source) (.ofTest legal J) served).endpoint

variable (prior : ScheduledPreparedRecorded old.field.core (fun _ : Fin 1 => old.field.core))
  (current : ScheduledPreparedRecorded new.field.core (fun _ : Fin 1 => new.field.core))

/-- The selected native roots of two successive eligible flags keep all
the old names, including those introduced by the first insertion.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–239`. -/
def scheduled_nested_root_retention :
    ScheduledPreparedRetention (scheduledRetestedStart (source := source) old oldEligible prior)
      (scheduledRetestedStart (source := source) new newEligible current) where
  node := D.oldNode
  free := v
  ordinary := D.retainedOrdinary
  slot := (OrderIso.refl _).toOrderEmbedding
  zero := rfl
  base := congrFun (prepared_saturation_ordinary_limit S D)
  original _ := rfl
  originalFree _ := rfl
  freeNode := eligible.1
  dependent := D.old_dependent
  coefficients := D.old_coefficient
  unused := D.no_new_old_terms

/-- A later native test starts the relative chronological comparison to
the earlier native test at its exact retained hits. On the common room,
the actual scalar and scale values and both signed arrays agree under
the retained projection.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–239,254–269`. -/
theorem scheduled_nested_root_chronological
    (retained : PreparedRetainedFlagChart D)
    (tail : ∀ a, old.offset ≤ D.subsequence (a + new.offset)) :
    let s (a : ℕ) := D.subsequence (a + new.offset) - old.offset
    (scheduled_nested_root_retention (source := source)
      old new oldEligible eligible newEligible prior current).Chronological s := by
  let p := scheduled_nested_root_retention (source := source)
    old new oldEligible eligible newEligible prior current
  let s (a : ℕ) := D.subsequence (a + new.offset) - old.offset
  change p.Chronological s
  obtain ⟨strict, hits, clocks⟩ := prepared_nested_retest_hits old new eligible tail
  have project (x : Space (D.ordinaryCount + D.freeCount)) :
      p.project x = coordinatePullback D.retainedOrdinary v x := rfl
  refine ⟨⟨strict, Eventually.of_forall fun a => ?_, Eventually.of_forall fun a => congrFun clocks a,
    ?_, ?_⟩, ⟨eligible.2.2.1, eligible.2.2.2.1⟩, 0, Nat.zero_le _,
    fun h => (Nat.zero_ne_one h).elim, List.Forall₂.nil⟩
  · exact (project (new.regime.point a)).trans (hits a)
  · let ordinary := coordinateSelector (𝕜 := ℝ) D.retainedOrdinary
    let free := coordinateSelector (𝕜 := ℝ) v
    let Q : RealPacketField new.tested.1 D.signature D.ordinaryCount D.flag.ordinaryLimit := new.field
    have ordinary_project (x : Space (D.ordinaryCount + D.freeCount)) :
        packetOrdinaryInput (coordinatePullback D.retainedOrdinary v x) = ordinary (packetOrdinaryInput x) :=
      funext fun j => Fin.append_left
        (fun i : Fin S.ordinaryCount => x (Fin.castAdd D.freeCount (D.retainedOrdinary i)))
        (fun l : Fin S.freeCount => x (Fin.natAdd D.ordinaryCount (v l))) j
    have free_project (x : Space (D.ordinaryCount + D.freeCount)) :
        packetFreeInput (coordinatePullback D.retainedOrdinary v x) = free (packetFreeInput x) :=
      funext fun j => Fin.append_right
        (fun i : Fin S.ordinaryCount => x (Fin.castAdd D.freeCount (D.retainedOrdinary i)))
        (fun l : Fin S.freeCount => x (Fin.natAdd D.ordinaryCount (v l))) j
    have limit : ordinary D.flag.ordinaryLimit = S.flag.ordinaryLimit := prepared_saturation_ordinary_limit S D
    have ordinaryTends : Tendsto ordinary (𝓝 D.flag.ordinaryLimit) (𝓝 S.flag.ordinaryLimit) := by
      rw [← limit]
      exact ordinary.continuous.continuousAt.tendsto
    have newOrdinary : ∀ᶠ t in 𝓝 D.flag.ordinaryLimit, t ∈ Q.core.ordinaryDomain :=
      Q.core.ordinaryDomain_open.mem_nhds Q.core.ordinary_contains
    have crowd : ∀ᶠ t in 𝓝 D.flag.ordinaryLimit,
        t ∈ Q.core.ordinaryDomain ∧ ordinary t ∈ old.field.core.ordinaryDomain := newOrdinary.and
      (ordinaryTends.eventually (old.field.core.ordinaryDomain_open.mem_nhds old.field.core.ordinary_contains))
    obtain ⟨r, hr, ordinaryRoom⟩ := Metric.mem_nhds_iff.mp
      (crowd.and (prepared_nested_retest_scales old new eligible retained))
    refine ⟨r, hr, Eventually.of_forall fun a => ?_⟩
    let z : Space D.freeCount := packetFreeInput (new.regime.point a)
    have zIn : z ∈ Q.core.freeDomain :=
      ((new.field.core.real_domain_product _).mp (new.regime.admissible a)).2
    have zOld : free z ∈ old.field.core.freeDomain := by
      have prior : packetFreeInput (old.regime.point (s a)) ∈ old.field.core.freeDomain :=
        ((old.field.core.real_domain_product _).mp (old.regime.admissible (s a))).2
      exact (free_project (new.regime.point a)) ▸ ((hits a).symm ▸ prior)
    have newFree : ∀ᶠ w in 𝓝 z, w ∈ Q.core.freeDomain := Q.core.freeDomain_open.mem_nhds zIn
    have freeTends : Tendsto free (𝓝 z) (𝓝 (free z)) := free.continuous.continuousAt.tendsto
    obtain ⟨ε, hε, freeRoom⟩ := Metric.mem_nhds_iff.mp
      (newFree.and (freeTends.eventually (old.field.core.freeDomain_open.mem_nhds zOld)))
    refine ⟨ε, hε, fun x ord fr => ?_⟩
    have ht := ordinaryRoom (mem_ball.mpr ord)
    have hz := freeRoom (mem_ball.mpr fr)
    have hx : x ∈ Q.core.realDomain := (Q.core.real_domain_product _).mpr ⟨ht.1.1, hz.1⟩
    have hy : coordinatePullback D.retainedOrdinary v x ∈ old.field.core.realDomain := by
      apply (old.field.core.real_domain_product _).mpr
      change packetOrdinaryInput (coordinatePullback D.retainedOrdinary v x) ∈ old.field.core.ordinaryDomain ∧
        packetFreeInput (coordinatePullback D.retainedOrdinary v x) ∈ old.field.core.freeDomain
      exact ⟨(ordinary_project x).symm ▸ ht.1.2, (free_project x).symm ▸ hz.2⟩
    have pAdmits : p.project x ∈ old.field.core.realDomain :=
      (congrArg (fun y : Space (S.ordinaryCount + S.freeCount) => y ∈ old.field.core.realDomain) (project x)).mpr hy
    have inputs : Refinement.project (prepared_compose_saturation S D) (u.trans v) x =
        Refinement.project S u (p.project x) := (prepared_nested_retest_project x).trans
          (congrArg (Refinement.project S u) (project x).symm)
    refine ⟨hx, pAdmits, inputs, ?_, ?_⟩
    · intro i
      exact (ht.2 x hx hy rfl i).trans (congrArg (fun y => old.field.scale y i) (project x).symm)
    · intro _
      exact (new.anchorMap.actual_pullback x hx).trans
        ((congrArg P.value inputs).trans (old.anchorMap.actual_pullback (p.project x) pAdmits).symm)
  · intro j
    exact prepared_nested_terminal_germs old.tested.2.2.property.2.2.2.1.1
      new.tested.2.2.property.2.2.2.1.1

#print axioms scheduled_nested_root_retention
#print axioms scheduled_nested_root_chronological

end Hilbert16.CleanRoom.Route
