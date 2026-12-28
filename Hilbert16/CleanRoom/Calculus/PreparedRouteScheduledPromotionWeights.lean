import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteBalancedFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAt
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
/-! # The retained logarithmic remainder of the promotion -/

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

theorem ordinary_before_retained (j : Fin R.extension.ordinaryCount)
    (fresh : j ∉ range R.extension.retainedOrdinary) : j.val < R.extension.ordinaryCount - r := by
  have more : r ≤ R.extension.ordinaryCount := by
    simpa using Fintype.card_le_of_injective R.extension.retainedOrdinary R.extension.retainedOrdinary.injective
  by_contra! h
  let i : Fin r := ⟨j.val - (R.extension.ordinaryCount - r), by omega⟩
  apply fresh
  refine ⟨i, Fin.ext ?_⟩
  rw [R.eligible.2.2.1]
  change R.extension.ordinaryCount - r + (j.val - (R.extension.ordinaryCount - r)) = _
  omega

/-- At the refined points the logarithmic remainder uses only a
new ordinary coordinate. A vanishing sequence of such values still
retains that coordinate. For a new scale the remainder weights vanish.
Source: `05-elimination.tex:103–118,138–155`. -/
theorem remainder_weights :
    ∃ weights : Space R.result.n,
      (∀ a, ∑ j, weights j * packetOrdinaryInput (R.result.anchors.point a) j =
        ∑ j, R.remainder j * R.extension.flag.ordinary (R.selected a) j) ∧
      (∀ i, weights (R.paired.ordinary i) = 0) ∧
      ((Function.Surjective R.extension.oldNode ∧
        ∃ j, j ∉ range R.paired.ordinary ∧ weights = Pi.single j 1) ∨
        (¬ Function.Surjective R.extension.oldNode ∧ weights = 0)) := by
  rcases R.residual.scalar with ⟨all, j, atJ, eq⟩ | ⟨first, fresh, _, _, _, eq⟩
  · have hj := R.ordinary_before_retained j (R.residual.ordinaryFresh j atJ)
    have size := R.size
    let i : Fin R.result.n := ⟨j.val, by omega⟩
    have unused : i ∉ range R.paired.ordinary := by
      apply R.history.2.1.fresh
      change j.val < R.result.n - E.n
      omega
    refine ⟨Pi.single i 1, fun a => ?_, fun l => ?_, Or.inl ⟨all, i, unused, rfl⟩⟩
    · rw [eq]
      simp [Pi.single_apply, ite_mul]
      exact R.addedOrdinary a i j rfl hj
    · exact Pi.single_eq_of_ne (fun h => unused ⟨l, h⟩) _
  · refine ⟨0, fun a => ?_, fun _ => rfl, Or.inr ⟨fun all => fresh (all first), rfl⟩⟩
    simp [eq]

def scaleIndex : Fin R.extension.scaleCount ↪o Fin R.result.m :=
  Fin.castLEOrderEmb R.scale_count.symm.le

private theorem cast_index {m n k : ℕ} (same : m = n) {e : Fin k ↪o Fin m} {f : Fin k ↪o Fin n}
    (indices : HEq e f) (j : Fin k) : Fin.castLEOrderEmb same.symm.le (f j) = e j := by
  subst n
  cases eq_of_heq indices
  rfl

theorem scaleIndex_old (j : Fin E.m) : R.scaleIndex (R.extension.oldNode j) = R.paired.node j :=
  cast_index R.scale_count R.nodes j

/-- All retained scales of the actual graph at the selected point
are the old endpoint scales on the prescribed sequence. -/
theorem retained_scale (a : ℕ) (j : Fin E.m) :
    R.result.field.scale (R.result.anchors.point a) (R.scaleIndex (R.extension.oldNode j)) =
      E.field.scale (E.anchors.point (R.clock (R.selected a))) j := by
  rw [R.scaleIndex_old]
  exact R.samples.scale a j

#print axioms remainder_weights
#print axioms scaleIndex_old
#print axioms retained_scale

end Hilbert16.CleanRoom.Route.ScheduledPromotionReplay
