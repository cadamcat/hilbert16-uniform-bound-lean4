import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ExactPrefixFar
/-!
# Finite thresholds on receding target windows

The family's clock-free readiness and receding target offsets cover every
fixed backward window. The actual selected parents retain the same paths,
so their earlier-child estimates apply on those windows as well.
Source: 03-separation.tex:91–112,1128–1147,1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}

/-- Every permitted finite threshold is ready on late members from one fixed distance after the working anchors on:
its clock-free comparisons by the family's forward readiness, its clock comparisons past their largest value. -/
theorem leaf_family_threshold_past
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (H : RateThreshold m)
    (expressions : ∀ e ∈ H.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ q in atTop, ∀ u : ℝ, (S.family.test q).workingAnchor + L ≤ u →
      H.Ready (S.family.test q).path u := by
  classical
  let free : RateThreshold m := ⟨H.comparisons.filter (fun e => e.1.ClockFree)⟩
  have hfree : free.ClockFree := by
    intro e he
    simpa only [decide_eq_true_eq] using (List.mem_filter.mp he).2
  have hfree_expr : ∀ e ∈ free.comparisons,
      ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1 := by
    intro e he
    exact expressions e (List.mem_filter.mp he).1
  obtain ⟨N, hN⟩ := S.forward free hfree hfree_expr 0 (by linarith [R.backstep_nonnegative])
  have finite_bound (es : List (RateExpression m × ℝ)) :
      ∃ L : ℝ, ∀ e ∈ es, e.2 ≤ L := by
    induction es with
    | nil => exact ⟨0, by simp⟩
    | cons e es ih =>
      obtain ⟨L, hL⟩ := ih
      refine ⟨max e.2 L, ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact le_max_left _ _
      · exact (hL t ht).trans (le_max_right _ _)
  -- only the anchor-clock comparisons cost a length; the clock-free ones are paid by the forward readiness
  obtain ⟨L, hL⟩ := finite_bound (H.comparisons.filter fun e => decide (e.1 = RateExpression.sinceAnchor))
  refine ⟨max 0 L, le_max_left _ _, ?_⟩
  filter_upwards [eventually_ge_atTop N] with q hq
  intro u hu e he
  have hworking : (S.family.test q).workingAnchor ≤ u := by
    linarith [le_max_left (0 : ℝ) L]
  obtain ⟨t, ht, het⟩ := expressions e he
  rcases S.clock_split t ht with hclockfree | hclock
  · have hefree : e ∈ free.comparisons := List.mem_filter.mpr
      ⟨he, by simpa only [decide_eq_true_eq] using (het.symm ▸ hclockfree)⟩
    exact hN q hq u (by simpa using hworking) e hefree
  · have heclock : e.1 = RateExpression.sinceAnchor := het.trans hclock
    rw [heclock]
    change e.2 ≤ u - (S.family.test q).path.anchor
    linarith [hL e (List.mem_filter.mpr ⟨he, by simpa using heclock⟩), le_max_right (0 : ℝ) L,
      (S.family.test q).working_anchor_after_tuning]


/-- Every permitted finite threshold of a successor family is ready on late members from one fixed distance after the
earlier family's working anchors on. -/
theorem leaf_successor_threshold_past
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    {R₂ : PacketRequest m n k b}
    (S₂ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₂) {shift : ℝ}
    (successor : S.Successor shift S₂) (H : RateThreshold m)
    (expressions : ∀ e ∈ H.comparisons, ∃ t ∈ S₂.family.threshold.comparisons, e.1 = t.1) :
    ∃ L : ℝ, ∀ᶠ q in atTop, ∀ u : ℝ, (S.family.test q).workingAnchor + L ≤ u →
      H.Ready (S₂.family.test q).path u := by
  obtain ⟨L, -, hL⟩ := leaf_family_threshold_past S₂ H expressions
  refine ⟨L + shift, ?_⟩
  filter_upwards [hL] with q hq
  intro u hu
  have h := (successor q).2.1
  exact hq u (by linarith)

/-- The actual selected parents retain the same paths: a far threshold of the parent coupling is ready on late
members from one fixed distance after the working anchors on. -/
theorem leaf_selected_threshold_past
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    {p : Fin m} {ell : Space m} {G : CoupledFamily S.family S.evaluation p ell}
    (P : SelectedCoupledFamily D.pathSupply G) (H : CoupledFarThreshold G) :
    ∃ L : ℝ, ∀ᶠ q in atTop, ∀ u : ℝ, (S.family.test q).workingAnchor + L ≤ u →
      H.threshold.Ready (P.selected q).test.path u := by
  obtain ⟨L, -, hL⟩ := leaf_family_threshold_past S H.threshold H.expressions
  refine ⟨L, ?_⟩
  filter_upwards [hL] with q hq
  intro u hu
  rw [leaf_test_path_of_heq (P.request q) (P.tests q)]
  exact hq u hu

/-- The actual earlier-child fringe is covered and its raw value decays on late members from one fixed distance after
the working anchors on, without a remaining readiness premise. -/
theorem leaf_earlier_bounds_past
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    {p : Fin m} {ell : Space m} {G : CoupledFamily S.family S.evaluation p ell}
    (P : SelectedCoupledFamily D.pathSupply G) (H : CoupledFarThreshold G) {a : ℝ}
    (Z : ∀ q, EarlierChildUpgrade (P.selected q) a) (K c : ℝ)
    (constants : ∀ q, (Z q).constant = K ∧ (Z q).precision = c ∧
      (Z q).far.threshold = H.threshold) :
    ∃ L : ℝ, ∀ᶠ q in atTop, ∀ sign (z : ℂ), (S.family.test q).workingAnchor + L ≤ z.re →
      z ∈ ((Z q).selected.geometry.room sign p).fringe →
      ((Z q).selected.geometry.room sign p).good z.re +
        ((Z q).selected.geometry.room sign p).collarWidth z.re < signedHeight sign z →
      z ∈ (Z q).domain sign ∧ ‖((Z q).raw sign).jet [] z‖ ≤
        K * Real.exp (-c * (P.selected q).test.path.joinCost p z.re) := by
  obtain ⟨L, hL⟩ := leaf_selected_threshold_past S P H
  refine ⟨L, ?_⟩
  filter_upwards [hL] with q hq
  intro sign z hz hfr hgt
  have hr : (Z q).far.threshold.Ready (P.selected q).test.path z.re := by
    rw [(constants q).2.2]
    exact hq z.re hz
  have hb := (Z q).bound sign z hfr hgt hr
  rw [(constants q).1, (constants q).2.1] at hb
  exact ⟨(Z q).covers_fringe sign z hfr hgt hr, hb⟩

/-- Every permitted finite threshold is ready on each fixed backward window
about centers receding from the working anchors. -/
theorem leaf_receding_family_threshold
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (center : ℕ → ℝ)
    (receding : Tendsto (fun q => center q - (S.family.test q).workingAnchor) atTop atTop)
    (H : RateThreshold m)
    (expressions : ∀ e ∈ H.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1)
    (backstep : ℝ) :
    ∀ᶠ q in atTop, ∀ u : ℝ, center q - backstep ≤ u →
      H.Ready (S.family.test q).path u := by
  classical
  let free : RateThreshold m := ⟨H.comparisons.filter (fun e => e.1.ClockFree)⟩
  have hfree : free.ClockFree := by
    intro e he
    simpa only [decide_eq_true_eq] using (List.mem_filter.mp he).2
  have hfree_expr : ∀ e ∈ free.comparisons,
      ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1 := by
    intro e he
    exact expressions e (List.mem_filter.mp he).1
  obtain ⟨N, hN⟩ := S.forward free hfree hfree_expr 0 (by linarith [R.backstep_nonnegative])
  have finite_bound (es : List (RateExpression m × ℝ)) :
      ∃ L : ℝ, ∀ e ∈ es, e.2 ≤ L := by
    induction es with
    | nil => exact ⟨0, by simp⟩
    | cons e es ih =>
      obtain ⟨L, hL⟩ := ih
      refine ⟨max e.2 L, ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact le_max_left _ _
      · exact (hL t ht).trans (le_max_right _ _)
  -- only the anchor-clock comparisons cost a length; the clock-free ones are paid by the forward readiness
  obtain ⟨L, hL⟩ := finite_bound (H.comparisons.filter fun e => decide (e.1 = RateExpression.sinceAnchor))
  filter_upwards [eventually_ge_atTop N,
    receding.eventually_ge_atTop (backstep + max 0 L)] with q hq hcenter
  intro u hu e he
  have hworking : (S.family.test q).workingAnchor ≤ u := by
    linarith [le_max_left (0 : ℝ) L]
  obtain ⟨t, ht, het⟩ := expressions e he
  rcases S.clock_split t ht with hclockfree | hclock
  · have hefree : e ∈ free.comparisons := List.mem_filter.mpr
      ⟨he, by simpa only [decide_eq_true_eq] using (het.symm ▸ hclockfree)⟩
    exact hN q hq u (by simpa using hworking) e hefree
  · have heclock : e.1 = RateExpression.sinceAnchor := het.trans hclock
    rw [heclock]
    change e.2 ≤ u - (S.family.test q).path.anchor
    linarith [hL e (List.mem_filter.mpr ⟨he, by simpa using heclock⟩), le_max_right (0 : ℝ) L,
      (S.family.test q).working_anchor_after_tuning]

/-- Restricting to the actual selected parent preserves every numerical
threshold on the same target window. -/
theorem leaf_receding_selected_threshold
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    {p : Fin m} {ell : Space m} {G : CoupledFamily S.family S.evaluation p ell}
    (P : SelectedCoupledFamily D.pathSupply G) (center : ℕ → ℝ)
    (receding : Tendsto (fun q => center q - (S.family.test q).workingAnchor) atTop atTop)
    (H : CoupledFarThreshold G) (backstep : ℝ) :
    ∀ᶠ q in atTop, ∀ u : ℝ, center q - backstep ≤ u →
      H.threshold.Ready (P.selected q).test.path u := by
  filter_upwards [leaf_receding_family_threshold S center receding H.threshold
    H.expressions backstep] with q hq
  intro u hu
  rw [leaf_test_path_of_heq (P.request q) (P.tests q)]
  exact hq u hu

/-- The actual earlier-child fringe is covered and its raw value decays
on every fixed backward target window, without a remaining readiness premise. -/
theorem leaf_receding_earlier_bounds
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    {p : Fin m} {ell : Space m} {G : CoupledFamily S.family S.evaluation p ell}
    (P : SelectedCoupledFamily D.pathSupply G) (center : ℕ → ℝ)
    (receding : Tendsto (fun q => center q - (S.family.test q).workingAnchor) atTop atTop)
    (H : CoupledFarThreshold G) {a : ℝ}
    (Z : ∀ q, EarlierChildUpgrade (P.selected q) a) (K c : ℝ)
    (constants : ∀ q, (Z q).constant = K ∧ (Z q).precision = c ∧
      (Z q).far.threshold = H.threshold) (backstep : ℝ) :
    ∀ᶠ q in atTop, ∀ sign (z : ℂ), center q - backstep ≤ z.re →
      z ∈ ((Z q).selected.geometry.room sign p).fringe →
      ((Z q).selected.geometry.room sign p).good z.re +
        ((Z q).selected.geometry.room sign p).collarWidth z.re < signedHeight sign z →
      z ∈ (Z q).domain sign ∧ ‖((Z q).raw sign).jet [] z‖ ≤
        K * Real.exp (-c * (P.selected q).test.path.joinCost p z.re) := by
  filter_upwards [leaf_receding_selected_threshold S P center receding H backstep] with q hq
  intro sign z hz hfr hgt
  have hr : (Z q).far.threshold.Ready (P.selected q).test.path z.re := by
    rw [(constants q).2.2]
    exact hq z.re hz
  have hb := (Z q).bound sign z hfr hgt hr
  rw [(constants q).1, (constants q).2.1] at hb
  exact ⟨(Z q).covers_fringe sign z hfr hgt hr, hb⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
