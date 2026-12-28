import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedNativeContour
import Hilbert16.CleanRoom.Calculus.PreparedNativeGapModulus
import Hilbert16.CleanRoom.Calculus.PreparedNativeRealTransfer
import Hilbert16.CleanRoom.Calculus.PreparedReferenceFloor
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Common numerical thresholds for a native contour -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours
open scoped ContDiff Topology

variable {Tag : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n₀ b₀} {R : PacketRequest m n k b} {ι : Type}

/-- The extra contour thresholds depend on the previously selected common
constant and power. Both the local real floor and the gap ratio use the
same native determination and the original numerical comparisons.
Source: `02-flags.tex:636–697`; `04-calculus.tex:46–77,795–812`. -/
theorem controlledFamily_preparedContourThresholds (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) {M K : ℝ} (backgroundBound : 0 < M) (constantNonnegative : 0 ≤ K)
    (power : ℕ) (requestedFloor : ℝ) :
    ∃ (H : RateThreshold m) (gap : VanishingModulus), CommonFar A H ∧
      ∀ a (Q : FreePath F) (t : ℝ), (A.test a).workingAnchor - R.backstep < t →
        H.Ready (A.test a).path t → Q.start < t → Q.freeLog = (A.test a).path.freeLog →
        (∀ l, |Q.referenceBackground t l| ≤ M ∧ |deriv (fun u => Q.referenceBackground u l) t| ≤ M) →
        (∀ i, requestedFloor ≤ Q.referenceLog i t ∧ 4 ≤ Q.rate i t) ∧
        ∀ i j, i < j →
          requestedFloor ≤ Q.referenceLog i t - Q.referenceLog j t ∧
          2 * Real.exp (-(Q.referenceLog i t - Q.referenceLog j t)) *
            (1 + 4 * K * (Q.referenceLog i t - Q.referenceLog j t) *
              (1 + Real.log (Q.referenceLog i t - Q.referenceLog j t)) ^ power) ≤ gap.value t := by
  let floor := max 4 requestedFloor
  have positive : 0 < floor := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _)
  obtain ⟨H₁, common₁, bounds⟩ := controlledFamily_preparedAllFloors anchors A backgroundBound positive
  obtain ⟨H₂, gap, common₂, ratio⟩ :=
    controlledFamily_preparedGapRatio anchors A backgroundBound constantNonnegative power
  refine ⟨⟨H₁.comparisons ++ H₂.comparisons⟩, gap, common₁.append common₂, ?_⟩
  intro a Q t past ready qPast free bounded
  obtain ⟨ready₁, ready₂⟩ := (RateThreshold.ready_append H₁ H₂).mp ready
  let P := FreePath.withReferenceBackground (A.test a).path Q.referenceBackground Q.referenceBackground_smooth
  have pPast : P.start < t := (A.test a).path_backstep.trans_lt past
  have native (i : Fin m) := FreePath.native_log_rate_eq P Q free.symm rfl pPast qPast i
  have cost : requestedFloor ≤ floor := le_max_right _ _
  obtain ⟨nodes, gaps⟩ := bounds a t past ready₁ Q.referenceBackground Q.referenceBackground_smooth bounded
  have small := ratio a t past ready₂ Q.referenceBackground Q.referenceBackground_smooth bounded
  refine ⟨fun i => ?_, fun i j ordered => ?_⟩
  · rw [← (native i).1, ← (native i).2]
    exact ⟨cost.trans (nodes i).1, (le_max_left _ _).trans (nodes i).2⟩
  · rw [← (native i).1, ← (native j).1]
    exact ⟨cost.trans (gaps i j ordered).1, small i j ordered⟩

/-- One start pays the two absolute error budgets of the family, after
its three common contour error moduli are chosen.
Source: `02-flags.tex:636–697,793–835`; `04-calculus.tex:49–57`. -/
theorem nativeContour_errors_after (angular exceptional ratio : VanishingModulus) :
    ∃ clock : ℝ, ∀ u, clock < u → angular.value u ≤ 1 / 100 ∧
      (nativeContourError angular exceptional ratio).value u < 1 / 4 := by
  have jets := angular.tends_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))
  have all := (nativeContourError angular exceptional ratio).tends_zero.eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨clock, earlier⟩ := eventually_atTop.mp (jets.and all)
  exact ⟨clock, fun u hu => ⟨(earlier u hu.le).1.le, (earlier u hu.le).2⟩⟩

#print axioms controlledFamily_preparedContourThresholds
#print axioms nativeContour_errors_after

end Hilbert16.CleanRoom
