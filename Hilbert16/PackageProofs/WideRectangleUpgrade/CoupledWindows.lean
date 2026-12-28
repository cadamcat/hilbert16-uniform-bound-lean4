import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedSlopeSuppression.LeftHeights
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.SourceRatios.BackwardWindows
import Hilbert16.PackageProofs.WideRectangleUpgrade.BackwardStops
import Hilbert16.PackageProofs.WideRectangleUpgrade.ForwardStops
import Hilbert16.Separation.ClockValue
/-!
# Common finite windows for preceding logarithms

The original quantitative control supplies one anchor margin (the clock value of a far threshold and the
length over which the preceding logarithm grows by two), one far position and a numerical threshold
before all family members. The resulting earlier column and
stopped window retain readiness, Taylor margins and a positive slope floor
on the entire closed interval. Source: 03-separation.tex:959–981,1396–1407.
-/

open Set Filter Hilbert16.Blueprint
open Hilbert16.Separation (clockValue clockValue_nonneg clock_positions_of_working)
open scoped Topology

namespace Hilbert16.PackageProofs.WideRectangleUpgrade

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The common angular start is nonnegative, as follows from its smallest
reference logarithm. -/
theorem commonStart_nonneg (geometry : AngularGeometry P) :
    0 ≤ geometry.commonStart := by
  by_contra hneg
  push Not at hneg
  set u := geometry.commonStart / 2 with hu
  have hu1 : geometry.commonStart < u := by simp only [hu]; linarith
  have hu0 : u < 0 := by simp only [hu]; linarith
  have h1 := geometry.reference_positive true P.smallestNode P.smallestNode u
    (by rw [geometry.common_start]; exact hu1)
  rw [P.smallest_log u (lt_of_le_of_lt geometry.path_start hu1)] at h1
  have hexp : Real.exp u < 1 := (Real.exp_lt_exp.mpr hu0).trans_eq Real.exp_zero
  linarith

/-- A Taylor margin at one real point persists on its entire forward ray. -/
theorem reference_taylor_margin_of_le {start t u : ℝ}
    (ht : start + Real.exp (-t) / 32 < t) (htu : t ≤ u) :
    start + Real.exp (-u) / 32 < u := by
  have hexp := Real.exp_le_exp.mpr (neg_le_neg htu)
  linarith only [ht, htu, hexp]

variable {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- One common margin after the working anchor and one far position produce an actual admissible
earlier column, with readiness and a small geometry error on its entire forward ray. -/
theorem exists_coupled_earlier_columns (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G)
    (hstart : ∀ i, (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor)
    (base : CoupledFarThreshold G) :
    ∃ margin : ℝ, 0 ≤ margin ∧ ∃ (far : CoupledFarThreshold G) (position : ℝ),
      (∀ i u, far.threshold.Ready (A.test i).path u →
        base.threshold.Ready (A.test i).path u) ∧
      ∀ i (hp : 0 < p.val) (z : ℂ), (A.test i).workingAnchor + margin ≤ z.re → position ≤ z.re →
        ∃ t : ℝ, (A.test i).workingAnchor ≤ t ∧ t < z.re ∧
          (B.narrowing i).geometry.commonStart < t ∧
          (A.test i).geometry.commonStart + Real.exp (-t) / 32 < t ∧
          (∀ u, t ≤ u → far.threshold.Ready (A.test i).path u) ∧
          (∀ u, t ≤ u → (A.test i).geometry.error.value u ≤ 1 / 4) ∧
          (A.test i).path.referenceLog (previousLevel p hp) t ≤
            (A.test i).path.referenceLog (previousLevel p hp) z.re - 2 := by
  by_cases hp : 0 < p.val
  · obtain ⟨T, hT⟩ := eventually_atTop.mp
      (A.geometry_error.tends_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
    obtain ⟨far, hbase, hfloor⟩ :=
      Hilbert16.PackageProofs.HolomorphicProxies.exists_coupled_threshold_real_floor base T
    obtain ⟨Tf, hTf⟩ := Q.forward_ready hp far.threshold far.expressions
    set V := clockValue far.threshold with hV
    have hV0 : 0 ≤ V := clockValue_nonneg _
    let margin := V + 2 * A.commonBound + 2
    refine ⟨margin, by dsimp only [margin]; linarith [A.commonBound_positive], far,
      Tf + 2 * A.commonBound + 2, hbase, ?_⟩
    intro i hp' z hanchor hposition
    let t := max ((A.test i).workingAnchor + V + 1) (Tf + 1)
    have ht₁ : (A.test i).workingAnchor + V + 1 ≤ t := le_max_left _ _
    have ht₂ : Tf + 1 ≤ t := le_max_right _ _
    have htz : t ≤ z.re - 2 * A.commonBound - 1 := by
      apply max_le
      · dsimp only [margin] at hanchor
        linarith
      · linarith
    have hleft : (A.test i).workingAnchor ≤ t := by linarith
    have hright : t < z.re := by linarith [A.commonBound_positive]
    have hnarrow : (B.narrowing i).geometry.commonStart < t := by
      linarith [hstart i]
    have hcommonAnchor : (A.test i).geometry.commonStart < (A.test i).workingAnchor := by
      exact (A.test i).commonStart_lt_workingAnchor
    have hcommonT : (A.test i).geometry.commonStart < t := by
      linarith [hcommonAnchor]
    have htaylor : (A.test i).geometry.commonStart + Real.exp (-t) / 32 < t := by
      have hgap : (A.test i).geometry.commonStart + 1 < t := by
        linarith [hcommonAnchor]
      have hcommonNonneg := commonStart_nonneg (A.test i).geometry
      have hexp : Real.exp (-t) < 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr (by linarith only [hgap, hcommonNonneg])
      have hexp32 : Real.exp (-t) / 32 < 1 := by nlinarith only [hexp]
      linarith only [hgap, hexp32]
    have hreadyRay : ∀ u, t ≤ u → far.threshold.Ready (A.test i).path u := by
      intro u htu
      exact hTf i u (by linarith [hcommonAnchor]) (by linarith)
        (clock_positions_of_working (by linarith))
    have htT : T < t := hfloor i t ((A.test i).geometry.path_start.trans hcommonT.le)
      (hreadyRay t le_rfl)
    have herrorRay : ∀ u, t ≤ u → (A.test i).geometry.error.value u ≤ 1 / 4 := by
      intro u htu
      exact (A.geometry_error_bound i u
        ((A.test i).cut_lt_of_commonStart_lt (hcommonT.trans_le htu)).le).trans
          (hT u (htT.le.trans htu)).le
    have hlen : 2 * A.commonBound ≤ z.re - t := by
      linarith only [htz]
    have hlogpos : 1 < (A.test i).path.referenceLog (previousLevel p hp') t :=
      (A.test i).geometry.reference_positive true (previousLevel p hp')
        (previousLevel p hp') t (by rwa [(A.test i).geometry.common_start])
    have hreciprocal : 1 / A.commonBound ≤
        (A.test i).path.referenceLog (previousLevel p hp') t / (A.test i).geometry.constant := by
      have hdenom : 1 / A.commonBound ≤ 1 / (A.test i).geometry.constant := by
        rw [div_le_div_iff₀ A.commonBound_positive (A.test i).geometry.constant_positive]
        nlinarith [A.geometry_bound i]
      exact hdenom.trans (div_le_div_of_nonneg_right (by linarith only [hlogpos])
        (A.test i).geometry.constant_positive.le)
    have hlogGrowth := Hilbert16.PackageProofs.SourceRatios.referenceLog_sub_ge
      (A.test i).geometry (previousLevel p hp') hcommonT hright.le
    have hproduct : 2 ≤
        ((A.test i).path.referenceLog (previousLevel p hp') t /
          (A.test i).geometry.constant) * (z.re - t) := by
      calc
        2 = (1 / A.commonBound) * (2 * A.commonBound) := by
          field_simp [ne_of_gt A.commonBound_positive]
        _ ≤ _ := mul_le_mul hreciprocal hlen
          (mul_nonneg (by norm_num) A.commonBound_positive.le)
          (div_pos (by linarith only [hlogpos]) (A.test i).geometry.constant_positive).le
    refine ⟨t, hleft, hright, hnarrow, htaylor, hreadyRay, herrorRay, ?_⟩
    linarith only [hproduct, hlogGrowth]
  · exact ⟨0, le_rfl, base, 0, fun _ _ h => h, fun _ hp' _ _ _ => (hp hp').elim⟩

/-- The original family data produce both finite columns of the stopped
preceding-reference window, with every guard on its entire closed interval. -/
theorem exists_coupled_stopped_reference_windows (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G)
    (hstart : ∀ i, (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor)
    (base : CoupledFarThreshold G) {μ B₁ : ℝ} (hμ : 0 < μ) (hB₁ : 2 ≤ B₁) :
    ∃ M margin : ℝ, 0 < M ∧ 0 ≤ margin ∧ ∃ (far : CoupledFarThreshold G) (position : ℝ),
      (∀ i u, far.threshold.Ready (A.test i).path u →
        base.threshold.Ready (A.test i).path u) ∧
      ∀ i (hp : 0 < p.val) (z : ℂ), (A.test i).workingAnchor + margin ≤ z.re → position ≤ z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        ∃ left right : ℝ, (A.test i).workingAnchor ≤ left ∧ left < z.re ∧ z.re < right ∧
          (A.test i).path.referenceLog (previousLevel p hp) left =
            (A.test i).path.referenceLog (previousLevel p hp) z.re - 2 ∧
          (∀ u ∈ Icc left right, (B.narrowing i).geometry.commonStart < u ∧
            far.threshold.Ready (A.test i).path u ∧
            (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
            μ ≤ precedingSlope (A.test i).path p hp u ∧
            (A.test i).path.referenceLog (previousLevel p hp) u ≤
              B₁ * (A.test i).path.referenceLog (previousLevel p hp) z.re + 1) ∧
          (precedingSlope (A.test i).path p hp right = μ ∨
            (A.test i).path.referenceLog (previousLevel p hp) right =
              B₁ * (A.test i).path.referenceLog (previousLevel p hp) z.re + 1) := by
  obtain ⟨margin, hmargin, far, position, hbase, hearlier⟩ :=
    exists_coupled_earlier_columns Q B hstart base
  let M := (1 + μ) * Real.exp 1
  have hM : 0 < M := mul_pos (by linarith only [hμ]) (Real.exp_pos _)
  have hμM : μ < M := by
    have hfactor : 1 + μ ≤ M := by
      dsimp only [M]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)) (by linarith only [hμ] : 0 ≤ 1 + μ)
    linarith only [hfactor]
  refine ⟨M, margin, hM, hmargin, far, position, hbase, ?_⟩
  intro i hp z hanchor hposition hslope
  obtain ⟨t, htAnchor, htz, htNarrow, htMargin, htReady, htError, htSlack⟩ :=
    hearlier i hp z hanchor hposition
  have ht : (A.test i).geometry.commonStart < t := by
    linarith only [htMargin, Real.exp_pos (-t)]
  have hz : (A.test i).geometry.commonStart < z.re := ht.trans htz
  have hlarge : (1 + μ) * Real.exp (2 * ((1 : ℝ) / 4) * 2) ≤
      1 + precedingSlope (A.test i).path p hp z.re := by
    norm_num only [show 2 * ((1 : ℝ) / 4) * 2 = 1 by norm_num]
    change (1 + μ) * Real.exp 1 ≤ precedingSlope (A.test i).path p hp z.re at hslope
    linarith only [hslope]
  obtain ⟨left, hleft, hleftReference, hbackward⟩ := exists_backward_preceding_window
    (A.test i).geometry p hp ht htz (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (0 : ℝ) < 2) (fun u hu => htError u hu.1) htSlack hlarge
  let X₀ := (A.test i).path.referenceLog (previousLevel p hp) z.re
  have hX₀ : 1 < X₀ := (A.test i).geometry.reference_positive true
    (previousLevel p hp) (previousLevel p hp) z.re (by rwa [(A.test i).geometry.common_start])
  have hexit : X₀ < B₁ * X₀ + 1 := by nlinarith only [hB₁, hX₀]
  obtain ⟨right, hright, hforward, hrightExit⟩ := exists_forward_preceding_stop
    (A.test i).geometry p hp hz (hμM.trans_le hslope) hexit
  refine ⟨left, right, htAnchor.trans hleft.1, hleft.2, hright, hleftReference, ?_, hrightExit⟩
  intro u hu
  have htu : t ≤ u := hleft.1.trans hu.1
  refine ⟨htNarrow.trans_le htu, htReady u htu, reference_taylor_margin_of_le htMargin htu, ?_⟩
  rcases le_total u z.re with hua | hau
  · have hback := hbackward u ⟨hu.1, hua⟩
    refine ⟨hback.1, ?_⟩
    have hmono := (Hilbert16.PackageProofs.BoundedSlopeSuppression.strictMonoOn_referenceLog
      (A.test i).geometry (previousLevel p hp)).monotoneOn (ht.le.trans htu) hz.le hua
    exact hmono.trans (by change X₀ ≤ B₁ * X₀ + 1; nlinarith only [hB₁, hX₀])
  · exact hforward u ⟨hau, hu.2⟩

end Hilbert16.PackageProofs.WideRectangleUpgrade
