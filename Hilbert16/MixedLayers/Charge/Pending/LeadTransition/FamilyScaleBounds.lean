import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.FamilyFringeScale
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.FringeScaleBounds
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.Pending.GapComparisons
/-! # Common modulus bounds for evaluated band scales -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

/-- One threshold controls the logarithmic error, all retained scale moduli, the leading
modulus below, and every later-to-leading modulus ratio at a prescribed fixed gap. -/
theorem eventually_family_scale_bounds {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (hm : 0 < m) (gap : ℝ) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1) ∧
      ∀ i sign j z, z ∈ ((T.test i).geometry.room sign j).domain →
        H.Ready (T.test i).path z.re →
        (T.test i).geometry.error.value z.re ≤ 1 ∧
        (∀ l, j ≤ l → ‖((T.test i).geometry.determination sign j).scale l z‖ ≤
          Real.exp ((T.test i).path.referenceLog j z.re + 1)) ∧
        Real.exp ((T.test i).path.referenceLog j z.re - 1) ≤
          ‖((T.test i).geometry.determination sign j).scale j z‖ ∧
        (∀ l, j < l → ‖((T.test i).geometry.determination sign j).scale l z‖ ≤
          Real.exp (2 - gap) * ‖((T.test i).geometry.determination sign j).scale j z‖) := by
  obtain ⟨U, hU⟩ := eventually_atTop.1
    (T.geometry_error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  let cut := max 1 (max gap (Real.exp U))
  let H : RateThreshold m := ⟨T.threshold.comparisons.map (fun q => (q.1, max q.2 cut))⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    exact ⟨q, hq, rfl⟩
  intro i sign j z hz hready
  have hread (e : RateExpression m) (he : ∃ q ∈ T.threshold.comparisons, q.1 = e) :
      cut ≤ e.eval (T.test i).path z.re := by
    obtain ⟨q, hq, hqe⟩ := he
    have hr := hready (q.1, max q.2 cut) (List.mem_map.mpr ⟨q, hq, rfl⟩)
    change max q.2 cut ≤ q.1.eval (T.test i).path z.re at hr
    rw [hqe] at hr
    exact (le_max_right _ _).trans hr
  let last : Fin m := ⟨m - 1, by omega⟩
  have hlast : (T.test i).path.smallestNode = last := by
    apply Fin.ext
    have h := (T.test i).path.smallest_last
    dsimp only [last]
    omega
  have hpath : (T.test i).path.start < z.re := by
    have hstart := hz.1
    rw [(T.test i).geometry.common_start] at hstart
    exact lt_of_le_of_lt (T.test i).geometry.path_start hstart
  have hlastlog := hread (.logarithm last) (T.logarithm_comparisons last)
  change cut ≤ (T.test i).path.referenceLog last z.re at hlastlog
  have hzU : U ≤ z.re := by
    have hcutU : Real.exp U ≤ cut := (le_max_right _ _).trans (le_max_right _ _)
    have h := hcutU.trans hlastlog
    rw [← hlast, (T.test i).path.smallest_log z.re hpath, Real.exp_le_exp] at h
    exact h
  have he : (T.test i).geometry.error.value z.re ≤ 1 :=
    (T.geometry_error_bound i z.re ((T.test i).cut_le_re_of_mem_room hz)).trans (hU z.re hzU).le
  have hg (l : Fin m) (hl : j < l) : cut ≤
      (T.test i).path.referenceLog j z.re - (T.test i).path.referenceLog l z.re := by
    have h := hread (gapExpression j l) (T.gap_comparisons j l hl)
    simpa only [gapExpression, RateExpression.eval, neg_one_mul, sub_eq_add_neg] using h
  refine ⟨he, ?_, ?_, ?_⟩
  · intro l hjl
    apply retained_scale_norm_le (T.test i).geometry hjl hz he
    rcases eq_or_lt_of_le hjl with rfl | hjl
    · exact le_rfl
    · have hcut1 : 1 ≤ cut := le_max_left _ _
      linarith [hg l hjl]
  · simp only [BandDetermination.scale, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    linarith [(abs_le.mp ((T.test i).geometry.angular_real sign j j z (le_refl j) hz)).1]
  · intro l hl
    apply later_scale_norm_ratio (T.test i).geometry hl hz he
    have hcutgap : gap ≤ cut := (le_max_left _ _).trans (le_max_right _ _)
    linarith [hg l hl]

end Hilbert16.MixedLayers.ChargeLeadTransition
