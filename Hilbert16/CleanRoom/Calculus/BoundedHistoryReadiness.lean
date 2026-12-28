import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BoundedHistoryRates
import Hilbert16.CleanRoom.Calculus.PreparedNativeRealTransfer
import Hilbert16.CleanRoom.Calculus.PreparedReferenceFloor
import Hilbert16.CleanRoom.Calculus.RateGapLevels
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Forward rate comparisons for selected bounded histories -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint

variable {Tag : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n₀ b₀} {R W : PacketRequest m n k b} {ι κ : Type}

/-- The selected family's two bounded real background jets pay arbitrary
rate and gap levels at all points of its physical forward rays. A single
comparison threshold on the original family pays each requested level.
Source: `02-flags.tex:366–387,409–424`; `04-calculus.tex:46–77,795–812`. -/
theorem boundedFamily_levelsFrom (regime : PacketRegimeWitness C) (A : ControlledPacketTests F b W ι)
    (B : ControlledPacketTests F b R κ) (index : κ → ι)
    (free : ∀ a, (B.test a).path.freeLog = (A.test (index a)).path.freeLog)
    (cut : ∀ a, (A.test (index a)).workingAnchor - W.backstep ≤ (B.test a).workingAnchor - R.backstep)
    (level : ℕ) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a u, (B.test a).workingAnchor - R.backstep < u → H.Ready (A.test (index a)).path u →
        (rateGapLevel m level).Ready (B.test a).path u := by
  have level0 : 0 < (level : ℝ) + 1 := by positivity
  obtain ⟨H, common, floors⟩ := controlledFamily_preparedAllFloors regime A B.commonBound_positive level0
  refine ⟨H, common, fun a u past ready => ?_⟩
  let P := (A.test (index a)).path
  let Q := (B.test a).path
  let U := FreePath.withReferenceBackground P Q.referenceBackground Q.referenceBackground_smooth
  have pastA := (cut a).trans_lt past
  have same (j : Fin m) := FreePath.native_log_rate_eq U Q (free a).symm rfl
    ((A.test (index a)).path_backstep.trans_lt pastA) ((B.test a).path_backstep.trans_lt past) j
  obtain ⟨nodes, gaps⟩ := floors (index a) u pastA ready Q.referenceBackground Q.referenceBackground_smooth
    (boundedFamily_realBackgroundBounds B a past)
  intro e mem
  have lower : (level : ℝ) ≤ (level : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
  have levelEq : e.2 = (level : ℝ) := by
    simp only [rateGapLevel, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at mem
    rcases mem with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩ <;> rfl
  rw [levelEq]
  rcases rateGapLevel_rateGap (m := m) level e mem with ⟨j, eq⟩ | ⟨j, eq⟩ | ⟨i, j, ordered, eq⟩ | ⟨i, j, ordered, eq⟩
  · rw [eq]
    change (level : ℝ) ≤ Q.referenceLog j u
    rw [← (same j).1]
    exact lower.trans (nodes j).1
  · rw [eq]
    change (level : ℝ) ≤ Q.rate j u
    rw [← (same j).2]
    exact lower.trans (nodes j).2
  · rw [eq]
    simp only [RateExpression.eval, neg_one_mul, ← sub_eq_add_neg]
    change (level : ℝ) ≤ Q.referenceLog i u - Q.referenceLog j u
    rw [← (same i).1, ← (same j).1]
    exact lower.trans (gaps i j ordered).1
  · rw [eq]
    simp only [RateExpression.eval, neg_one_mul, ← sub_eq_add_neg]
    change (level : ℝ) ≤ Q.rate i u - Q.rate j u
    rw [← (same i).2, ← (same j).2]
    exact lower.trans (gaps i j ordered).2

/-- The selected histories are uniformly ready from their physical cuts
with the one extra unit. The original reply provided the background jets
on the larger forward rays before the final restriction.
Source: `03-separation.tex:91–112,1335–1392`; `04-calculus.tex:46–77,795–812`. -/
theorem boundedFamily_uniformFrom (regime : PacketRegimeWitness C) (A : ControlledPacketTests F b W ι)
    (B : ControlledPacketTests F b R κ) (index : κ → ι)
    (free : ∀ a, (B.test a).path.freeLog = (A.test (index a)).path.freeLog)
    (cut : ∀ a, (A.test (index a)).workingAnchor - W.backstep ≤ (B.test a).workingAnchor - R.backstep)
    (D : ControlledPacketTests F b R ℕ) (select : ℕ → κ)
    (same : ∀ q, (D.test q).path = (B.test (select q)).path)
    (delay : ∀ q, (B.test (select q)).workingAnchor - R.backstep + 1 < (D.test q).workingAnchor - R.backstep)
    (shape : ∀ e ∈ D.threshold.comparisons, RateGapExpression e.1)
    (ready : ∀ H : RateThreshold m, CommonFar A H →
      ∀ᶠ q in atTop, ∀ u, (D.test q).workingAnchor - R.backstep - 1 ≤ u →
        H.Ready (A.test (index (select q))).path u) :
    D.UniformClockFreeThresholds := by
  intro G _ names back le
  obtain ⟨level, bound⟩ := G.exists_rateGapLevel (fun e he => by
    obtain ⟨t, ht, eq⟩ := names e he
    rw [eq]
    exact shape t ht)
  obtain ⟨H, common, transfer⟩ := boundedFamily_levelsFrom regime A B index free cut level
  obtain ⟨first, paid⟩ := eventually_atTop.mp (ready H common)
  refine ⟨first, fun q after u past => ?_⟩
  have ready := paid q after u (by linarith)
  have held := transfer (select q) u (by linarith [delay q]) ready
  rw [same q]
  exact bound _ _ held

#print axioms boundedFamily_levelsFrom
#print axioms boundedFamily_uniformFrom

end Hilbert16.CleanRoom.JointGrowth
