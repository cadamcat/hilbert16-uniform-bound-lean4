import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.PreparedRouteBalancedFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteBalancedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteFlagComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteNestedRootClock
import Hilbert16.CleanRoom.Calculus.PreparedRoutePromotionRoot
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedGraphRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledRootRecords
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.PrefixSupport
/-! # The single new degree in a retested promotion -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.OneRateLayers Hilbert16.Retest
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m n k d l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The relative flag and the observed transverse samples have a common
clock. The extra independent coordinate is retained at the retested
endpoint before the transverse equation is imposed.
Source: `05-elimination.tex:103–155,233–269,725–729`. -/
structure ScheduledPromotionReplay (E : ScheduledPreparedEndpoint source)
    {r : ℕ} (O : OrdinaryFlag E.F r) (w : ℕ → ℝ) where
  extension : FlagSaturation O
  free : Fin E.k ↪o Fin extension.freeCount
  eligible : FloorPlan.eligible extension free
  exponent : Space extension.scaleCount
  constant : ℝ
  remainder : Space extension.ordinaryCount
  residual : PreparedResidualChain extension exponent constant remainder
  strict_order : 0 < exponentOfCoordinates extension.scaleCount exponent
  sign : Bool
  clock : ℕ → ℕ
  strict : StrictMono clock
  signed : ∀ a, w (clock a) = lateralSign sign * Real.exp
    (-(∑ j, exponent j * extension.flag.sequence.scale a j) -
      (constant + ∑ j, remainder j * extension.flag.ordinary a j))
  result : ScheduledPreparedEndpoint source
  paired : ScheduledPreparedRetention E result
  selected : ℕ → ℕ
  grows : StrictMono selected
  graph : result.GraphRecipe
  fixed : E.chain.FixedFreeAlong clock → result.chain.FixedFreeAlong id
  history : paired.Chronological (clock ∘ selected) (fun _ _ h => h.LeadingComparison)
  samples : paired.ExactSamples (clock ∘ selected)
  nodes : HEq paired.node extension.oldNode
  frees : HEq paired.free free
  scale_count : result.m = extension.scaleCount
  free_count : result.k = extension.freeCount
  signature : HEq result.F extension.signature
  size : result.n = extension.ordinaryCount - r + E.n
  balance : result.n + result.k = E.n + E.k + 1
  addedOrdinary : ∀ a (i : Fin result.n) (j : Fin extension.ordinaryCount), i.val = j.val →
    i.val < extension.ordinaryCount - r →
      result.anchors.point a (Fin.castAdd result.k i) = extension.flag.ordinary (selected a) j
  addedFree : ∀ a (i : Fin result.k) (j : Fin extension.freeCount), i.val = j.val → i ∉ range paired.free →
    result.anchors.point a (Fin.natAdd result.n i) =
      extension.flag.sequence.scale (selected a) (extension.signature.freeNode j)

namespace ScheduledPromotionReplay

variable {E : ScheduledPreparedEndpoint source} {r : ℕ} {O : OrdinaryFlag E.F r} {w : ℕ → ℝ}
  (R : ScheduledPromotionReplay E O w)

/-- There is precisely one new input, ordinary or free. -/
theorem degree :
    (R.result.n = E.n + 1 ∧ R.result.k = E.k) ∨ (R.result.n = E.n ∧ R.result.k = E.k + 1) := by
  have ordinary : E.n ≤ R.result.n := by
    simpa using Fintype.card_le_of_injective R.paired.ordinary R.paired.ordinary.injective
  have free : E.k ≤ R.result.k := by
    simpa using Fintype.card_le_of_injective R.paired.free R.paired.free.injective
  have balance := R.balance
  omega

theorem through (hit : E.chain.Through) : R.result.chain.Through :=
  R.samples.through hit

/-- On the retested list the selected slot reads the original signed
width, with the exponent and residual evaluated on the reference flag.
Source: `05-elimination.tex:103–118,233–245`. -/
theorem signed_slot (i : Fin (E.d + 1))
    (old : ∀ a, (E.slots i).value (E.anchors.point a) = w a) (a : ℕ) :
    (R.result.slots (R.paired.slot i)).value (R.result.anchors.point a) = lateralSign R.sign * Real.exp
      (-(∑ j, R.exponent j * R.extension.flag.sequence.scale (R.selected a) j) -
        (R.constant + ∑ j, R.remainder j * R.extension.flag.ordinary (R.selected a) j)) :=
  (R.samples.scalar a i).trans ((old _).trans (R.signed _))

theorem replay_control (old : E.chain.FixedFreeAlong id ∨ E.NoCut) :
    R.result.chain.FixedFreeAlong id ∨ R.result.NoCut := by
  rcases old with fixed | uncut
  · exact Or.inl (R.fixed (E.chain.fixedFreeAlong_comp (v := id) (t := R.clock) fixed R.strict))
  · exact Or.inr (R.history.noCut uncut)

#print axioms replay_control
#print axioms degree
#print axioms signed_slot

end ScheduledPromotionReplay

variable {recipe : RootCertificate.Recipe P A} (records : ScheduledRootRecords recipe)
  (uniform : UniformRootLaws P.core) (positive : P.Positive)

section Initial

variable {c : Space l} {Y : Fin (d + 1) → RealPacketField Tag F l c}
  {B : PacketRegimeWitness (Y 0).core}

/-- Promote over the original initial chart. Keep the actual primitive
test of the new history for subsequent insertions.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:103–155,233–269`. -/
theorem ScheduledRootRecords.first_promotion
    (recorded : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (laws : ScheduledPreparedRouteLaws (recipe.certificate uniform))
    (H : ScheduledPreparedChain (recipe.certificate uniform)
      (OrderIso.refl (Fin k)).toOrderEmbedding Y B)
    (start : H.initial = (records.start uniform positive recorded).endpoint)
    (graph : H.endpoint.GraphRecipe)
    (w : ℕ → ℝ) (zero : Tendsto w atTop (𝓝 0)) (ne : ∀ᶠ a in atTop, w a ≠ 0) :
    ∃ (R : ScheduledPromotionReplay H.endpoint (packetOrdinaryFlag P.core A) w)
      (test : Joint.PreparedTested (P := P) (A := A) recipe.frame.1 recipe.expression R.extension R.free)
      (served : ScheduledPreparedRecorded test.field.core (fun _ : Fin 1 => test.field.core)),
      R.result.chain.initial = scheduledRetestedStart test R.eligible served ∧
        R.extension.subsequence = H.index ∘ R.clock := by
  obtain ⟨Q, balance, ⟨residual⟩⟩ :=
    prepared_chain_root_promotion_exists (P := P) (A := A) H.index H.strict w zero ne
  obtain ⟨W, p, s, hs, size, good, fixFree, matching, samples, _, nodes, frees, ⟨test, legal, served, init⟩, ord, free⟩ :=
    records.retest_graph_recipe uniform positive recorded laws H start graph Q.extension Q.free
      Q.eligible Q.strict Q.original_indices
  have sig := W.chain.initial_signature
  rw [init] at sig
  have count : W.k = Q.extension.freeCount := sig.2.1.symm
  have old : n ≤ Q.extension.ordinaryCount := by
    simpa using Fintype.card_le_of_injective Q.extension.retainedOrdinary Q.extension.retainedOrdinary.injective
  have degree : W.n + W.k = l + k + 1 := by omega
  let R : ScheduledPromotionReplay H.endpoint (packetOrdinaryFlag P.core A) w :=
    ⟨Q.extension, Q.free, legal, Q.exponent, Q.constant, Q.remainder, residual, Q.exponent_pos,
      Q.sign, Q.clock, Q.strict, Q.signed, W, p, s, hs, good, fun _ => fixFree, matching, samples, nodes, frees,
      sig.1.symm, count, sig.2.2.1.symm, size, degree, ord, free⟩
  exact ⟨R, test, served, init, Q.original_indices⟩

#print axioms ScheduledRootRecords.first_promotion

end Initial

section Nested

variable {S : FlagSaturation (packetOrdinaryFlag P.core A)}
  {u₀ : Fin k ↪o Fin S.freeCount} {C₀ : RealFlagCoordinates F n b}
  {flag : T = FlagLift F} {e : Joint.Presented T C₀}
  (old : Joint.PreparedTested (P := P) (A := A) flag e S u₀)
  (oldEligible : FloorPlan.eligible S u₀)
  (prior : ScheduledPreparedRecorded old.field.core (fun _ : Fin 1 => old.field.core))
  {c : Space l} {Y : Fin (d + 1) → RealPacketField Tag S.signature l c}
  {B : PacketRegimeWitness (Y 0).core}

include records positive in
/-- Promote relative to an already tested flag, preserving the earlier
clock and the earlier free inputs through the selected old corrections.
In the absence of explicit cuts the retained free residuals may move.
The retest at the composed flag has exactly one more independent input.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:103–155,233–269,818–852`. -/
theorem ScheduledRootRecords.next_promotion
    (laws : ScheduledPreparedRouteLaws (recipe.certificate uniform))
    (H : ScheduledPreparedChain (recipe.certificate uniform) u₀ Y B)
    (start : H.initial = scheduledRetestedStart old oldEligible prior)
    (graph : H.endpoint.GraphRecipe) (control : H.FixedFreeAlong id ∨ H.endpoint.NoCut)
    (w : ℕ → ℝ) (zero : Tendsto w atTop (𝓝 0)) (ne : ∀ᶠ a in atTop, w a ≠ 0) :
    ∃ (R : ScheduledPromotionReplay H.endpoint S.flag w)
      (test : Joint.PreparedTested (P := P) (A := A) recipe.frame.1 recipe.expression
        (prepared_compose_saturation S R.extension) (u₀.trans R.free))
      (legal : FloorPlan.eligible (prepared_compose_saturation S R.extension) (u₀.trans R.free))
      (served : ScheduledPreparedRecorded test.field.core (fun _ : Fin 1 => test.field.core)),
      R.result.chain.initial = scheduledRetestedStart test legal served ∧
        S.subsequence ∘ R.extension.subsequence = H.index ∘ R.clock := by
  obtain ⟨index, grows, root⟩ := H.index_through_initial
  rw [start] at root
  obtain ⟨D, v, ν, c₁, r, sign, clock, strict, selected, retained, relative, _, balance,
    order, signed, ⟨residual⟩⟩ :=
    prepared_nested_root_promotion S old.offset index grows w oldEligible zero ne
  have onClock : S.subsequence ∘ D.subsequence = H.index ∘ clock := by
    rw [root, selected]
    rfl
  have tail (a : ℕ) : old.offset ≤ D.subsequence a := by
    rw [selected]
    exact Nat.le_add_left _ _
  obtain ⟨W, p, s, hs, size, good, fixFree, matching, samples, _, nodes, frees, ⟨test, legal, served, init⟩, ord, free⟩ :=
    records.retest_nested_graph_recipe uniform positive old oldEligible prior laws H start graph relative
      retained strict onClock tail
      (control.imp_left (fun fixed => H.fixedFreeAlong_comp (v := id) (t := clock) fixed strict))
  have sig := W.chain.initial_signature
  rw [init] at sig
  have count : W.k = D.freeCount := sig.2.1.symm
  have more : S.ordinaryCount ≤ D.ordinaryCount := by
    simpa using Fintype.card_le_of_injective D.retainedOrdinary D.retainedOrdinary.injective
  have degree : W.n + W.k = l + S.freeCount + 1 := by omega
  let R : ScheduledPromotionReplay H.endpoint S.flag w :=
    ⟨D, v, relative, ν, c₁, r, residual, order, sign, clock, strict, signed,
      W, p, s, hs, good, fixFree, matching, samples, nodes, frees,
      sig.1.symm, count, sig.2.2.1.symm, size, degree, ord, free⟩
  exact ⟨R, test, legal, served, init, onClock⟩

#print axioms ScheduledRootRecords.next_promotion

end Nested

end Hilbert16.CleanRoom.Route
