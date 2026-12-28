import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.Separation.JoinEnvelope
/-! # Raising the existing comparisons of a controlled family -/

noncomputable section

namespace Hilbert16.OneRateLayers.PrefixLeadModulus

open Set Filter Hilbert16.Blueprint Hilbert16.Separation

theorem common_level (levels : List ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x ∈ levels, x ≤ L := by
  induction levels with
  | nil => exact ⟨1, le_rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨L, hL, hxs⟩ := ih
    refine ⟨max x L, hL.trans (le_max_right _ _), ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_max_left _ _
    · exact (hxs y hy).trans (le_max_right _ _)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

theorem raised_expressions (T : ControlledPacketTests F b R ι) (base : RateThreshold m)
    (hbase : ∀ e ∈ base.comparisons, ChartComparison e) (L : ℝ) :
    ∀ e ∈ (raiseComparisonThreshold base T.threshold L).comparisons,
      ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · rcases hbase e he with ⟨j, hj⟩ | ⟨i, j, hij, heq⟩
    · obtain ⟨t, ht, hteq⟩ := T.logarithm_comparisons j
      exact ⟨t, ht, hj.trans hteq.symm⟩
    · obtain ⟨t, ht, hteq⟩ := T.gap_comparisons i j hij
      exact ⟨t, ht, heq.trans hteq.symm⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    exact ⟨t, ht, rfl⟩

theorem raised_ready_log (T : ControlledPacketTests F b R ι) (base : RateThreshold m)
    {L : ℝ} {t : ι} {u : ℝ}
    (h : (raiseComparisonThreshold base T.threshold L).Ready (T.test t).path u)
    (j : Fin m) : L ≤ (T.test t).path.referenceLog j u := by
  obtain ⟨e, he, heq⟩ := T.logarithm_comparisons j
  have hr := raiseComparisonThreshold_level h he
  rw [heq] at hr
  exact hr

theorem raised_ready_speed (T : ControlledPacketTests F b R ι) (base : RateThreshold m)
    {L : ℝ} {t : ι} {u : ℝ}
    (h : (raiseComparisonThreshold base T.threshold L).Ready (T.test t).path u)
    (j : Fin m) : L ≤ (T.test t).path.rate j u := by
  obtain ⟨e, he, heq⟩ := T.speed_comparisons j
  have hr := raiseComparisonThreshold_level h he
  rw [heq] at hr
  exact hr

theorem raised_ready_gap (T : ControlledPacketTests F b R ι) (base : RateThreshold m)
    {L : ℝ} {t : ι} {u : ℝ}
    (h : (raiseComparisonThreshold base T.threshold L).Ready (T.test t).path u)
    (i j : Fin m) (hij : i < j) :
    L ≤ (T.test t).path.referenceLog i u - (T.test t).path.referenceLog j u := by
  obtain ⟨e, he, heq⟩ := T.gap_comparisons i j hij
  have hr := raiseComparisonThreshold_level h he
  rw [heq] at hr
  simpa only [RateExpression.eval, neg_mul, one_mul, ← sub_eq_add_neg] using hr

end Hilbert16.OneRateLayers.PrefixLeadModulus
