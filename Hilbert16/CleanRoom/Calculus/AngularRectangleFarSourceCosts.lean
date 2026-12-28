import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMeasuredRectanglePayment
import Hilbert16.CleanRoom.Calculus.NumberRectangleCosts
import Hilbert16.CleanRoom.Calculus.NumberTubeGeometry
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.PrecedingTubeAdmissible
import Hilbert16.Separation.RectangleEarlyCutoffCosts
import Hilbert16.Separation.RectangleLargeReferenceCosts
import Hilbert16.Separation.SecondaryCosine
/-! # Cutoff costs far beyond the preceding rectangle scale

An earlier positive child or a sufficiently large reference logarithm
lets the far threshold absorb any prescribed cost coefficient. These
terms do not need a common numerical source floor across requests.
Source: 03-separation.tex:959–1053,1335–1389.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A large cutoff reference pays any prescribed multiple of the preceding scale over its rate. -/
theorem exists_large_reference_cutoffSource_arbitrary_cost
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {d : ℝ} (hd : 0 < d) {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), M = max (bandRetainedSlope W 1) (admissibleTubeSlope m W ε) ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount)
        (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sign).sourceBand q)
        (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0)
        (cosineNode : Option (Fin m))
        (hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l),
        ((G.packet i sign).source q).mechanism =
          .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ child : Fin m, 0 < F.coefficient r child →
          (∀ l, l < child → F.coefficient r l = 0) → p ≤ child → ∀ z : ℂ,
          z ∈ coupledDomain (B.narrowing i).geometry sign p →
          PrecedingTubeAdmissible A p i hp →
          (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
          (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
          M ≤ precedingSlope (A.test i).path p hp z.re →
          |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          Real.rpow ((A.test i).path.referenceLog (previousLevel p hp) z.re) ((3 : ℝ) / 2) <
            (A.test i).path.referenceLog r z.re →
          ((G.packet i sign).source q).value z ≠ 0 →
          d * (Real.exp (B.logarithm i (previousLevel p hp) z).re /
            (A.test i).path.rate (previousLevel p hp) z.re) ≤
              ((G.packet i sign).source q).cost z := by
  obtain ⟨c, hc, costFar, Mc, hMcEq, hMc, _, hbase, hcost⟩ :=
    exists_later_cutoffSource_exponential_reference_bound_displayed Q base hW
  obtain ⟨T₀, hT₀, habsorb⟩ := exists_three_halves_linear_absorption hc (ε + Real.log d)
  let reference := enlargeCoupledFarThreshold costFar T₀
  obtain ⟨far, Mg, hMgEq, hMg, hMg64, hreferenceReady, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible_displayed B Q reference hW hε hεW
  let M := max Mc Mg
  refine ⟨far, M, by simp only [M, hMcEq, hMgEq], hMg.trans_le (le_max_right _ _), hMg64.trans (le_max_right _ _),
    fun i u h => hbase i u (raiseComparisonThreshold_ready_base (hreferenceReady i u h)), ?_⟩
  intro i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore hpchild z hz hdep hstart hready hmargin hslope hheight hlarge hactive
  have hreadyReference := hreferenceReady i z.re hready
  have hgeometryData := hgeometry i hp z hdep hstart hready hmargin
    ((le_max_right _ _).trans hslope) hheight
  have hlog : T₀ ≤ (A.test i).path.referenceLog (previousLevel p hp) z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (previousLevel p hp)
    have h := raiseComparisonThreshold_level hreadyReference he
    rwa [hexpr] at h
  have hrateOne : 1 ≤ (A.test i).path.rate (previousLevel p hp) z.re := by
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons (previousLevel p hp)
    have h := raiseComparisonThreshold_level hreadyReference he
    rw [hexpr] at h
    exact hT₀.trans h
  have hre := (abs_le.mp hgeometryData.2.1).2
  have hreferenceBound := habsorb _ _ hlog hlarge.le
  have hexp : d * Real.exp (B.logarithm i (previousLevel p hp) z).re ≤
      Real.exp (c * (A.test i).path.referenceLog r z.re) := by
    rw [← Real.exp_log hd, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hre, hreferenceBound]
  have hsource := hcost i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore hpchild z ((B.narrowing i).coupled_subset sign hz)
    (raiseComparisonThreshold_ready_base hreadyReference)
    ((le_max_left _ _).trans hslope) hheight hactive
  rw [← mul_div_assoc]
  exact (div_le_self (mul_nonneg hd.le (Real.exp_pos _).le) hrateOne).trans (hexp.trans hsource)

/-- A cutoff with an early leading child pays the same arbitrary multiple. -/
theorem exists_early_cutoffSource_arbitrary_cost (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {d : ℝ} (hd : 0 < d) {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), M = admissibleTubeSlope m W ε ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount)
        (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sign).sourceBand q)
        (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0)
        (cosineNode : Option (Fin m))
        (hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l),
        ((G.packet i sign).source q).mechanism =
          .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ child : Fin m, 0 < F.coefficient r child →
          (∀ l, l < child → F.coefficient r l = 0) → child < p → ∀ z : ℂ,
          z ∈ coupledDomain (B.narrowing i).geometry sign p →
          PrecedingTubeAdmissible A p i hp →
          (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
          (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
          M ≤ precedingSlope (A.test i).path p hp z.re →
          |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          ((G.packet i sign).source q).value z ≠ 0 →
          d * (Real.exp (B.logarithm i (previousLevel p hp) z).re /
            (A.test i).path.rate (previousLevel p hp) z.re) ≤
              ((G.packet i sign).source q).cost z := by
  obtain ⟨costFar, hbase, hcost⟩ := exists_active_cutoffSource_cost_threshold Q base
  let level := max 1 (ε + Real.log d)
  let reference := enlargeCoupledFarThreshold costFar level
  obtain ⟨far, M, hMEq, hM, hM64, hreferenceReady, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible_displayed B Q reference hW hε hεW
  refine ⟨far, M, hMEq, hM, hM64,
    fun i u h => hbase i u (raiseComparisonThreshold_ready_base (hreferenceReady i u h)), ?_⟩
  intro i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore hchildp z hz hdep hstart hready hmargin hslope hheight hactive
  have hreadyReference := hreferenceReady i z.re hready
  have hgeometryData := hgeometry i hp z hdep hstart hready hmargin hslope hheight
  have hrate := rate_pos_of_proxy_mem B (previousLevel p hp) hgeometryData.1
  have horder := referenceLog_antitone_of_enlarged_ready costFar
    (zero_le_one.trans (le_max_left _ _)) hreadyReference
  have hchildprev : child ≤ previousLevel p hp := by
    change child.val ≤ p.val - 1
    change child.val < p.val at hchildp
    omega
  have hlogOrder := horder hchildprev
  have hlog : ε + Real.log d ≤ (A.test i).path.referenceLog (previousLevel p hp) z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (previousLevel p hp)
    have h := raiseComparisonThreshold_level hreadyReference he
    rw [hexpr] at h
    exact (le_max_right _ _).trans h
  have hrateOne : 1 ≤ (A.test i).path.rate (previousLevel p hp) z.re := by
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons (previousLevel p hp)
    have h := raiseComparisonThreshold_level hreadyReference he
    rw [hexpr] at h
    exact (le_max_left _ _).trans h
  have hre := (abs_le.mp hgeometryData.2.1).2
  have hexp : d * Real.exp (B.logarithm i (previousLevel p hp) z).re ≤
      Real.exp (2 * (A.test i).path.referenceLog child z.re) := by
    rw [← Real.exp_log hd, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hre, hlog, hlogOrder]
  have hsource := hcost i sign q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore z ((B.narrowing i).coupled_subset sign hz)
    (raiseComparisonThreshold_ready_base hreadyReference) hactive
  rw [← mul_div_assoc]
  exact (div_le_self (mul_nonneg hd.le (Real.exp_pos _).le) hrateOne).trans (hexp.trans hsource)

#print axioms exists_large_reference_cutoffSource_arbitrary_cost
#print axioms exists_early_cutoffSource_arbitrary_cost

end Hilbert16.CleanRoom
