import Mathlib.Order.Preorder.Finite
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteBalancedFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteGraphMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionWeights
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # Current scale values at a retested promotion -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledPromotionReplay

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E : ScheduledPreparedEndpoint source} {r : ℕ} {O : OrdinaryFlag E.F r} {w : ℕ → ℝ}
  (R : ScheduledPromotionReplay E O w)

def freeIndex : Fin R.extension.freeCount ↪o Fin R.result.k :=
  Fin.castLEOrderEmb R.free_count.symm.le

private theorem cast_free_index {m n k : ℕ} (same : m = n)
    {e : Fin k ↪o Fin m} {f : Fin k ↪o Fin n} (indices : HEq e f) (j : Fin k) :
    Fin.castLEOrderEmb same.symm.le (f j) = e j := by
  subst n
  cases eq_of_heq indices
  rfl

theorem freeIndex_old (j : Fin E.k) : R.freeIndex (R.free j) = R.paired.free j :=
  cast_free_index R.free_count R.frees j

private theorem cast_free_node {m M k K : ℕ} (hm : m = M) (hk : k = K)
    {G : FlagSignature m k} {D : FlagSignature M K} (sig : HEq G D) (j : Fin K) :
    Fin.castLEOrderEmb hm.symm.le (D.freeNode j) = G.freeNode (Fin.castLEOrderEmb hk.symm.le j) := by
  subst M K
  cases eq_of_heq sig
  rfl

theorem scaleIndex_free (j : Fin R.extension.freeCount) :
    R.scaleIndex (R.extension.signature.freeNode j) = R.result.F.freeNode (R.freeIndex j) :=
  cast_free_node R.scale_count R.free_count R.signature j

/-- A new free node reads exactly the added independent coordinate,
including after all intervening regular solves.
Source: `05-elimination.tex:103–118,138–155,233–239`. -/
theorem inserted_free_scale (a : ℕ) (j : Fin R.extension.freeCount)
    (fresh : R.extension.signature.freeNode j ∉ range R.extension.oldNode) :
    R.result.field.scale (R.result.anchors.point a) (R.scaleIndex (R.extension.signature.freeNode j)) =
      R.extension.flag.sequence.scale (R.selected a) (R.extension.signature.freeNode j) := by
  have unused : R.freeIndex j ∉ range R.paired.free := by
    rintro ⟨i, hi⟩
    have eq : R.free i = j := R.freeIndex.injective ((R.freeIndex_old i).trans hi)
    exact fresh ⟨E.F.freeNode i, (R.eligible.1 i).trans (congrArg R.extension.signature.freeNode eq)⟩
  have hx : R.result.anchors.point a ∈ R.result.field.core.realDomain := R.result.anchors.admissible a
  rw [R.scaleIndex_free, RealPacketField.scale, dite_eq_left hx]
  exact (packet_real_free_scale R.result.field.core (R.result.anchors.admissible a) _).trans
    (R.addedFree a (R.freeIndex j) j rfl unused)

/-- At the retained nodes the comparison needed is with the
input flag of this particular promotion. -/
def RetainedScales : Prop :=
  ∀ a i, E.field.scale (E.anchors.point (R.clock (R.selected a))) i =
    O.sequence.scale (R.extension.subsequence (R.selected a)) i

theorem anchor_scale (D : RealPacketField T F n b) (Z : PacketRegimeWitness D.core)
    (a : ℕ) (i : Fin m) : D.scale (Z.point a) i = Z.flag.scale a i := by
  rw [RealPacketField.scale, dite_eq_left (Z.admissible a)]
  exact (Z.flag_scale a i).symm

/-- Before any insertion the physical anchor determines the full
input scale tuple on the very same clock.
Source: `05-elimination.tex:103–118,233–239,623–626`. -/
theorem retainedScales_first {Tag : Type} {l d : ℕ} {c : Space l}
    {Y : Fin (d + 1) → RealPacketField Tag F l c} {B : PacketRegimeWitness (Y 0).core}
    {free : Fin k ↪o Fin k} {H : ScheduledPreparedChain source free Y B}
    (Q : ScheduledPromotionReplay H.endpoint (packetOrdinaryFlag P.core A) w)
    (hit : H.Through) (clock : Q.extension.subsequence = H.index ∘ Q.clock) :
    Q.RetainedScales := by
  intro a i
  let t := Q.clock (Q.selected a)
  have read := H.rootMap.current_scale _ (B.admissible t) i
  have same : H.rootMap.oldNode i = i := H.rootMap.oldNode.strictMono.apply_eq
  rw [same, hit t] at read
  rw [clock]
  exact read.trans (anchor_scale P A (H.index t) i)

/-- Only the first fresh scale in the logarithmic chain can
contribute a new term to the scalar exponent. -/
def FirstDependent : Prop :=
  ∀ a j, j ∉ range R.extension.oldNode → j ∉ range R.extension.signature.freeNode →
    (∀ i, i ∉ range R.extension.oldNode → j ≤ i) →
    R.result.field.scale (R.result.anchors.point a) (R.scaleIndex j) =
      R.extension.flag.sequence.scale (R.selected a) j

def actualExponent : FlagExponent R.result.m :=
  raiseExponent R.scaleIndex (exponentOfCoordinates R.extension.scaleCount R.exponent)

theorem actualExponent_positive : 0 < R.actualExponent := by
  have h := raiseExponent_strictMono R.scaleIndex R.strict_order
  change raiseExponentAdd R.scaleIndex 0 < R.actualExponent at h
  rwa [map_zero] at h

theorem scale_sum (old : R.RetainedScales) (dep : R.FirstDependent) (a : ℕ) :
    (∑ j, exponentCoordinates R.result.m R.actualExponent j *
      R.result.field.scale (R.result.anchors.point a) j) =
      ∑ j, R.exponent j * R.extension.flag.sequence.scale (R.selected a) j := by
  rw [actualExponent, raiseExponent, exponentCoordinates_ofCoordinates,
    exponentCoordinates_ofCoordinates, extendScaleCoefficient_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases kept : j ∈ range R.extension.oldNode
  · obtain ⟨i, rfl⟩ := kept
    rw [R.retained_scale, old a i, R.extension.old_scale]
  by_cases free : j ∈ range R.extension.signature.freeNode
  · obtain ⟨i, rfl⟩ := free
    rw [R.inserted_free_scale a i kept]
  rcases R.residual.scalar with ⟨all, _⟩ | ⟨first, _, _, order, _⟩
  · exact (kept (all j)).elim
  by_cases eq : j = first
  · subst j
    rw [dep a first kept free (fun i hi => (order i hi).1)]
  · rw [(order j kept).2 eq, zero_mul, zero_mul]

/-- Recover the signed transverse samples at the actual retested
anchors by the strictly positive monomial and its bounded remainder.
Source: `05-elimination.tex:103–118,138–155,725–729`. -/
theorem signed_monomial (old : R.RetainedScales) (dep : R.FirstDependent) :
    ∃ weights : Space R.result.n, (∀ i, weights (R.paired.ordinary i) = 0) ∧
      (∀ a, w (R.clock (R.selected a)) = lateralSign R.sign *
        (R.result.field.monomial R.actualExponent (R.result.anchors.point a) *
          Real.exp (-(R.constant + ∑ j, weights j * packetOrdinaryInput (R.result.anchors.point a) j)))) ∧
      ((Function.Surjective R.extension.oldNode ∧
        ∃ j, j ∉ range R.paired.ordinary ∧ weights = Pi.single j 1) ∨
        (¬ Function.Surjective R.extension.oldNode ∧ weights = 0)) := by
  obtain ⟨weights, read, zero, cases⟩ := R.remainder_weights
  refine ⟨weights, zero, fun a => ?_, cases⟩
  rw [RealPacketField.monomial, R.scale_sum old dep, read, ← Real.exp_add, ← sub_eq_add_neg]
  exact R.signed (R.selected a)

#print axioms inserted_free_scale
#print axioms retainedScales_first
#print axioms actualExponent_positive
#print axioms scale_sum
#print axioms signed_monomial

end Hilbert16.CleanRoom.Route.ScheduledPromotionReplay
