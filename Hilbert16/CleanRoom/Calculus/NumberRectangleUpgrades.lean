import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumberBoundedSlopePackage
import Hilbert16.CleanRoom.Calculus.NumberStoppedRectangle
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.InnerMaximum
import Hilbert16.Separation.OuterPacket
import Hilbert16.Separation.PrecedingTubeAdmissible
/-! # The preceding-transition upgrade with its precision displayed

The bounded-slope raw suppression of the preceding-fringe targets at the displayed fringe rate, and the
preceding-transition upgrade at every admissible preceding node, dependent or free with its continuation rule, whose
precision is displayed (`upgradeRate`): the smaller of the stopped rectangle rate and the bounded fringe rate at the
slope `(1 + S) e`, `S` the stopped slope cutoff. It reads the source precision, a common lower bound of the angles, the
central precision and slope threshold, and the two rates of the bounded-slope suppression.
Source: `03-separation.tex:909–1058,1396–1407`. -/

set_option autoImplicit false

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

namespace Hilbert16.CleanRoom

/-- The precision of the preceding-transition upgrade, from the source precision `σ`, a lower bound `elow` of the angles,
the central precision `ν` and slope threshold `s`, and the central and fringe rates of the bounded-slope suppression. -/
noncomputable def upgradeRate (m : ℕ) (σ elow ν s : ℝ) (central : ℝ → ℝ → ℝ) (fringe : ℝ → ℝ) : ℝ :=
  min (stoppedRate σ elow ν (central (stoppedSlope m ν s) (stoppedSlope m ν s)))
    (fringe ((1 + stoppedSlope m ν s) * Real.exp 1))

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The bounded-slope suppression controls the raw preceding-fringe target at its displayed fringe rate. -/
theorem exists_bounded_slope_raw_suppression_displayed {G : CoupledFamily A E p ell} (B : CoupledProxyFamily G)
    (bounded : ExplicitBoundedSuppression G B) {M : ℝ} (hM : 0 < M) :
    ∃ K c : ℝ, c = bounded.fringeRate M ∧ 0 < K ∧ 0 < c ∧ ∃ far : CoupledFarThreshold G,
      ∀ i sign (hp : 0 < p.val) z, z ∈ precedingFringeTargets B i sign hp →
        (A.test i).workingAnchor ≤ z.re → far.threshold.Ready (A.test i).path z.re →
        precedingSlope (A.test i).path p hp z.re ≤ M →
        ‖((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z‖ ≤
          K * Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp) z.re) := by
  obtain ⟨K, hK, far, hbound⟩ := bounded.fringe M hM
  refine ⟨K, bounded.fringeRate M, rfl, hK, bounded.fringeRate_positive M hM, far, ?_⟩
  intro i sign hp z hz hanchor hready hslope
  rw [← proxyValue_eq_raw_on_precedingFringe B hp hz
    ⟨(sub_le_self _ R.backstep_nonnegative).trans hanchor, far.packet_ready i z.re hready⟩]
  exact hbound i sign hp z hz hanchor hready hslope

private theorem hasDerivAt_referenceLog_upgrade (P : FreePath F) (i : Fin m) (u : ℝ) :
    HasDerivAt (P.referenceLog i) (P.rate i u) u :=
  ((P.referenceLog_smooth i).differentiable (by simp)).differentiableAt.hasDerivAt

private theorem referenceLog_strictMonoOn_upgrade {P : FreePath F}
    (geometry : AngularGeometry P) (i : Fin m) :
    StrictMonoOn (P.referenceLog i) (Ioi geometry.commonStart) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun u _ => (hasDerivAt_referenceLog_upgrade P i u).continuousAt.continuousWithinAt)
  intro u hu
  rw [interior_Ioi] at hu
  rw [(hasDerivAt_referenceLog_upgrade P i u).deriv]
  exact geometry.rates_positive true i u (by rw [geometry.common_start]; exact hu)

private theorem referenceLog_sub_ge_upgrade {P : FreePath F} (geometry : AngularGeometry P)
    (i : Fin m) {s u : ℝ} (hs : geometry.commonStart < s) (hsu : s ≤ u) :
    P.referenceLog i s / geometry.constant * (u - s) ≤
      P.referenceLog i u - P.referenceLog i s := by
  have hmono := referenceLog_strictMonoOn_upgrade geometry i
  apply (convex_Icc s u).mul_sub_le_image_sub_of_le_deriv
    (fun v _ => (hasDerivAt_referenceLog_upgrade P i v).continuousAt.continuousWithinAt)
    (fun v _ => (hasDerivAt_referenceLog_upgrade P i v).differentiableAt.differentiableWithinAt)
  · intro v hv
    rw [interior_Icc] at hv
    rw [(hasDerivAt_referenceLog_upgrade P i v).deriv]
    have hv0 : geometry.commonStart < v := hs.trans hv.1
    have hrate := (geometry.real_rate_bounds true i i v
      (by rw [geometry.common_start]; exact hv0)).1
    have hle : P.referenceLog i s ≤ P.referenceLog i v := (hmono hs hv0 hv.1).le
    exact (div_le_div_of_nonneg_right hle geometry.constant_positive.le).trans hrate
  · exact ⟨le_rfl, hsu⟩
  · exact ⟨hsu, le_rfl⟩
  · exact hsu

private theorem commonStart_nonneg_upgrade {P : FreePath F} (geometry : AngularGeometry P) :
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

/-- The preceding-transition upgrade when every member admits the wide tube at the preceding node, with its precision
displayed. -/
theorem admissible_preceding_transition_upgrade_displayed (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (bounded : ExplicitBoundedSuppression G B) (central : LargeSlopeCentralSuppression G B)
    (elow : ℝ) (helow : 0 < elow) (hepslow : ∀ i j, elow ≤ (A.test i).geometry.epsilon j)
    (hstart : ∀ i, (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor)
    (hadm : ∀ i (hp : 0 < p.val), PrecedingTubeAdmissible A p i hp) :
    ∃ U : PrecedingTransitionUpgrade G B,
      U.precision = upgradeRate m G.sourcePrecision elow central.precision central.slopeThreshold
        bounded.centralRate bounded.fringeRate := by
  obtain ⟨K, c, M, hcEq, hMEq, hK, hc, hM, rectangleFar, hrectangleBase, hrectangle⟩ :=
    exists_dependent_admissible_rectangle_suppression_displayed Q B bounded central Q.far elow helow hepslow
  obtain ⟨K', c', hc'Eq, hK', hc', boundedFar, hbounded⟩ :=
    exists_bounded_slope_raw_suppression_displayed B bounded hM
  by_cases hp : 0 < p.val
  · skip
    let far := combineCoupledFarThreshold rectangleFar boundedFar
    have hfarBase : ∀ i u, far.threshold.Ready (A.test i).path u →
        Q.far.threshold.Ready (A.test i).path u := by
      intro i u hready
      exact hrectangleBase i u (combineCoupledFarThreshold_ready hready).1
    obtain ⟨s, hs, hready⟩ := Q.forward_ready_onset hp far.threshold far.expressions
    let anchorMargin := s + 2 * A.commonBound + 2
    have hanchorMargin : 0 ≤ anchorMargin := by
      dsimp [anchorMargin]
      have hcb : 0 ≤ 2 * A.commonBound :=
        mul_nonneg (by norm_num) A.commonBound_positive.le
      linarith
    refine ⟨{
      constant := max K K'
      constant_positive := lt_of_lt_of_le hK (le_max_left _ _)
      precision := min c c'
      precision_positive := lt_min hc hc'
      anchorMargin := anchorMargin
      anchorMargin_nonnegative := hanchorMargin
      far := far
      bound := ?_
    }, by show min c c' = _; rw [hcEq, hc'Eq, hMEq] <;> rfl⟩
    intro i sign hp' z hz hanchor hfarReady
    have hthresholds := combineCoupledFarThreshold_ready hfarReady
    have hboundedExponent :
        Real.exp (-c' * (A.test i).path.joinCost (previousLevel p hp') z.re) ≤
          Real.exp (-min c c' * (A.test i).path.joinCost (previousLevel p hp') z.re) := by
      apply Real.exp_le_exp.mpr
      have hmin := min_le_right c c'
      have hcost : 0 ≤ (A.test i).path.joinCost (previousLevel p hp') z.re := by
        have hroom := hz.2.1.1.1
        have hrate := (A.test i).geometry.rates_positive sign (previousLevel p hp') z.re hroom
        change 0 ≤ Real.exp ((A.test i).path.referenceLog (previousLevel p hp') z.re) /
          (A.test i).path.rate (previousLevel p hp') z.re
        exact div_nonneg (Real.exp_pos _).le hrate.le
      nlinarith [mul_nonneg (sub_nonneg.mpr hmin) hcost]
    have hrectangleExponent :
        Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp') z.re) ≤
          Real.exp (-min c c' * (A.test i).path.joinCost (previousLevel p hp') z.re) := by
      apply Real.exp_le_exp.mpr
      have hmin := min_le_left c c'
      have hcost : 0 ≤ (A.test i).path.joinCost (previousLevel p hp') z.re := by
        have hroom := hz.2.1.1.1
        have hrate := (A.test i).geometry.rates_positive sign (previousLevel p hp') z.re hroom
        change 0 ≤ Real.exp ((A.test i).path.referenceLog (previousLevel p hp') z.re) /
          (A.test i).path.rate (previousLevel p hp') z.re
        exact div_nonneg (Real.exp_pos _).le hrate.le
      nlinarith [mul_nonneg (sub_nonneg.mpr hmin) hcost]
    by_cases hslope : precedingSlope (A.test i).path p hp' z.re ≤ M
    · have hanchor' : (A.test i).workingAnchor ≤ z.re :=
        (le_add_of_nonneg_right hanchorMargin).trans hanchor
      have hraw := hbounded i sign hp' z hz hanchor' hthresholds.2 hslope
      calc
        _ ≤ K' * Real.exp (-c' * (A.test i).path.joinCost (previousLevel p hp') z.re) := hraw
        _ ≤ K' * Real.exp (-min c c' * (A.test i).path.joinCost (previousLevel p hp') z.re) :=
          mul_le_mul_of_nonneg_left hboundedExponent hK'.le
        _ ≤ max K K' * Real.exp (-min c c' * (A.test i).path.joinCost (previousLevel p hp') z.re) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.exp_nonneg _)
    · have hslope' : M ≤ precedingSlope (A.test i).path p hp' z.re := le_of_not_ge hslope
      let t := (A.test i).workingAnchor + s + 1
      have hleft : (A.test i).workingAnchor ≤ t := by
        dsimp [t]
        linarith
      have hright : t < z.re := by
        dsimp [t, anchorMargin] at hanchor ⊢
        linarith [A.commonBound_positive]
      have hnarrow : (B.narrowing i).geometry.commonStart < t := by
        dsimp [t]
        linarith [hstart i, hs]
      have hcommonAnchor := (A.test i).commonStart_lt_workingAnchor
      have hcommonT : (A.test i).geometry.commonStart < t := by
        dsimp [t]
        linarith [hcommonAnchor, hs]
      have htaylor : (A.test i).geometry.commonStart + Real.exp (-t) / 32 < t := by
        have hgap : (A.test i).geometry.commonStart + 1 < t := by
          dsimp [t]
          linarith [hcommonAnchor, hs]
        have hcommonNonneg := commonStart_nonneg_upgrade (A.test i).geometry
        have hexp : Real.exp (-t) < 1 := by
          rw [← Real.exp_zero]
          apply Real.exp_lt_exp.mpr
          linarith [hgap, hcommonNonneg]
        have hexp32 : Real.exp (-t) / 32 < 1 := by
          nlinarith
        linarith
      have hreadyRay : ∀ u, t ≤ u → rectangleFar.threshold.Ready (A.test i).path u := by
        intro u htu
        exact (combineCoupledFarThreshold_ready (hready i u (by
          dsimp [t] at htu ⊢
          linarith [hstart i, hs]))).1
      have hlen : 2 * A.commonBound ≤ z.re - t := by
        dsimp [t, anchorMargin] at hanchor ⊢
        linarith
      have hlogpos : 1 < (A.test i).path.referenceLog (previousLevel p hp') t :=
        (A.test i).geometry.reference_positive true (previousLevel p hp')
          (previousLevel p hp') t (by rwa [(A.test i).geometry.common_start])
      have hreciprocal : 1 / A.commonBound ≤
          (A.test i).path.referenceLog (previousLevel p hp') t /
            (A.test i).geometry.constant := by
        have hdenom : 1 / A.commonBound ≤ 1 / (A.test i).geometry.constant := by
          rw [div_le_div_iff₀ A.commonBound_positive (A.test i).geometry.constant_positive]
          nlinarith [A.geometry_bound i]
        exact hdenom.trans (div_le_div_of_nonneg_right (by linarith [hlogpos])
          (A.test i).geometry.constant_positive.le)
      have hlogGrowth := referenceLog_sub_ge_upgrade (A.test i).geometry (previousLevel p hp')
        hcommonT hright.le
      have hlogDrop : 2 ≤
          (A.test i).path.referenceLog (previousLevel p hp') z.re -
            (A.test i).path.referenceLog (previousLevel p hp') t := by
        have hratio_nonneg : 0 ≤
            (A.test i).path.referenceLog (previousLevel p hp') t /
              (A.test i).geometry.constant :=
          (div_pos (by linarith [hlogpos]) (A.test i).geometry.constant_positive).le
        have hlength_nonneg : 0 ≤ 2 * A.commonBound :=
          mul_nonneg (by norm_num) A.commonBound_positive.le
        have hproduct : 2 ≤
            ((A.test i).path.referenceLog (previousLevel p hp') t /
              (A.test i).geometry.constant) * (z.re - t) := by
          calc
            2 = (1 / A.commonBound) * (2 * A.commonBound) := by
              field_simp [ne_of_gt A.commonBound_positive]
            _ ≤ _ := mul_le_mul hreciprocal hlen hlength_nonneg hratio_nonneg
        exact hproduct.trans hlogGrowth
      have hlogSlack :
          (A.test i).path.referenceLog (previousLevel p hp') t ≤
            (A.test i).path.referenceLog (previousLevel p hp') z.re - 2 := by
        linarith [hlogDrop]
      have hraw := hrectangle i sign hp' z t hz (hadm i hp')
        hleft hright hnarrow htaylor hreadyRay hlogSlack hslope'
      calc
        _ ≤ K * Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp') z.re) := hraw
        _ ≤ K * Real.exp (-min c c' * (A.test i).path.joinCost (previousLevel p hp') z.re) :=
          mul_le_mul_of_nonneg_left hrectangleExponent hK.le
        _ ≤ max K K' * Real.exp (-min c c' * (A.test i).path.joinCost (previousLevel p hp') z.re) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.exp_nonneg _)
  · refine ⟨{
      constant := 1
      constant_positive := by norm_num
      precision := min c c'
      precision_positive := lt_min hc hc'
      anchorMargin := 0
      anchorMargin_nonnegative := le_rfl
      far := Q.far
      bound := ?_
    }, by show min c c' = _; rw [hcEq, hc'Eq, hMEq] <;> rfl⟩
    intro i sign hp' z hz hanchor hfarReady
    exact (hp hp').elim

/-- The preceding-transition upgrade at a dependent preceding node, with its precision displayed. -/
theorem dependent_preceding_transition_upgrade_displayed (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (bounded : ExplicitBoundedSuppression G B) (central : LargeSlopeCentralSuppression G B)
    (elow : ℝ) (helow : 0 < elow) (hepslow : ∀ i j, elow ≤ (A.test i).geometry.epsilon j)
    (hstart : ∀ i, (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor)
    (hdep : ∀ hp : 0 < p.val, previousLevel p hp ∉ Set.range F.freeNode) :
    ∃ U : PrecedingTransitionUpgrade G B,
      U.precision = upgradeRate m G.sourcePrecision elow central.precision central.slopeThreshold
        bounded.centralRate bounded.fringeRate :=
  admissible_preceding_transition_upgrade_displayed G Q B bounded central elow helow hepslow hstart
    (fun _ hp => Or.inl (hdep hp))

/-- The wide-rectangle upgrade under the free continuation rules, dependent or free preceding node, with its precision
displayed. -/
theorem wide_rectangle_upgrade_displayed (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (bounded : ExplicitBoundedSuppression G B) (central : LargeSlopeCentralSuppression G B)
    (elow : ℝ) (helow : 0 < elow) (hepslow : ∀ i j, elow ≤ (A.test i).geometry.epsilon j)
    (hstart : ∀ i, (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor)
    (hrule : A.PrecedingFreeRules p) :
    ∃ U : PrecedingTransitionUpgrade G B,
      U.precision = upgradeRate m G.sourcePrecision elow central.precision central.slopeThreshold
        bounded.centralRate bounded.fringeRate :=
  admissible_preceding_transition_upgrade_displayed G Q B bounded central elow helow hepslow hstart
    (fun i hp => ControlledPacketTests.PrecedingFreeRules.admissible hrule i hp)

#print axioms exists_bounded_slope_raw_suppression_displayed
#print axioms admissible_preceding_transition_upgrade_displayed
#print axioms dependent_preceding_transition_upgrade_displayed
#print axioms wide_rectangle_upgrade_displayed

end Hilbert16.CleanRoom
