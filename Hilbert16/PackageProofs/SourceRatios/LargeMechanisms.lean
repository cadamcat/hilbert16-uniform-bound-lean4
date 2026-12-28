import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceEnvelope.Top.JoinEnvelope
import Hilbert16.PackageProofs.SourceEnvelope.Top.SecondaryCosine
import Hilbert16.PackageProofs.SourceRatios.CutoffEqLarge
import Hilbert16.PackageProofs.SourceRatios.CutoffGtLarge
import Hilbert16.PackageProofs.SourceRatios.CutoffLtLarge
import Hilbert16.PackageProofs.SourceRatios.JoinSlopeRatios
import Hilbert16.PackageProofs.SourceRatios.PrecedingTargets
import Hilbert16.PackageProofs.SourceRatios.ScalarThresholds
import Hilbert16.PackageProofs.SourceRatios.Targets
/-!
# Large source ratios over all source mechanisms

Source: 03-separation.tex:700–760.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Large-slope ratio `U/x ≥ e^{c g_0}` at central targets for cutoff sources whose leading child is at most the outer index.
Source: 03-separation.tex:544–548, 700–760, 632–700. -/
theorem exists_large_slope_ratio_cutoff_le (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (far : CoupledFarThreshold G) :
    ∀ ρ : ℝ, 0 < ρ → ∃ M c : ℝ, 0 < M ∧ 0 < c ∧
      ∃ H : CoupledFarThreshold G,
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
          H.threshold.Ready (A.test i).path a.re →
          M ≤ precedingSlope (A.test i).path p hp a.re →
          ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
            ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
            ∀ (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sourceSign).sourceBand q)
            (hr : r ∉ Set.range F.freeNode)
            (hbefore : ∀ l, l < (G.packet i sourceSign).sourceBand q → F.coefficient r l = 0)
            (cosineNode : Option (Fin m))
            (hlater : ∀ l, cosineNode = some l → (G.packet i sourceSign).sourceBand q ≤ l),
            ((G.packet i sourceSign).source q).mechanism =
              .cutoff rule r hrj hr hbefore cosineNode hlater →
            ∀ child : Fin m, 0 < F.coefficient r child →
              (∀ l, l < child → F.coefficient r l = 0) → child ≤ p →
            Real.exp (c * precedingGap (A.test i).path p hp a.re) * B.x i z ≤
              ((G.packet i sourceSign).source q).cost z := by
  intro ρ hρ
  obtain ⟨M₁, c₁, hM₁, hc₁, H₁, h₁, hlt⟩ := exists_large_slope_ratio_cutoff_lt_of_window G Q B far ρ hρ
  obtain ⟨M₂, c₂, hM₂, hc₂, H₂, _, heq⟩ := exists_large_slope_ratio_cutoff_eq_of_window G Q B far ρ hρ
  let H := enlargeCoupledFarThreshold (combineCoupledFarThreshold H₁ H₂) 0
  refine ⟨max M₁ M₂, min c₁ c₂, lt_max_of_lt_left hM₁, lt_min hc₁ hc₂, H,
    fun i u h => h₁ i u (combineCoupledFarThreshold_ready (raiseComparisonThreshold_ready_base h)).1, ?_⟩
  intro i hp a ha hready hslope sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode hlater
    hmech child hpositive hchildbefore hchild
  have hb := combineCoupledFarThreshold_ready (raiseComparisonThreshold_ready_base hready)
  have horder := referenceLog_antitone_of_enlarged_ready _ le_rfl hready
  have hgap : 0 ≤ precedingGap (A.test i).path p hp a.re := by
    have hlt : previousLevel p hp ≤ p := by change p.val - 1 ≤ p.val; omega
    have := horder hlt
    unfold precedingGap
    linarith
  have hxa := B.positive i a ha.1
  have hxz : 0 ≤ B.x i z := le_trans (mul_pos hρ hxa).le hx
  have hmono : ∀ c, min c₁ c₂ ≤ c →
      Real.exp (min c₁ c₂ * precedingGap (A.test i).path p hp a.re) * B.x i z ≤
        Real.exp (c * precedingGap (A.test i).path p hp a.re) * B.x i z := fun c hc =>
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc hgap)) hxz
  rcases lt_or_eq_of_le hchild with hlt' | heq'
  · exact (hmono c₁ (min_le_left _ _)).trans (hlt i hp a ha hb.1 ((le_max_left _ _).trans hslope)
      sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode hlater hmech child hpositive
      hchildbefore hlt')
  · exact (hmono c₂ (min_le_right _ _)).trans (heq i hp a ha hb.2 ((le_max_right _ _).trans hslope)
      sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode hlater hmech child hpositive
      hchildbefore heq')


/-- Large-slope source ratio, assembled over the source mechanisms. -/
theorem exists_large_slope_source_ratio_of_mechanisms (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (far : CoupledFarThreshold G) :
    ∀ ρ : ℝ, 0 < ρ → ∃ M c : ℝ, 0 < M ∧ 0 < c ∧
      ∃ H : CoupledFarThreshold G,
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
          H.threshold.Ready (A.test i).path a.re →
          M ≤ precedingSlope (A.test i).path p hp a.re →
          ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
            (A.test i).geometry.commonStart + 1 ≤ z.re →
            ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
            Real.exp (c * precedingGap (A.test i).path p hp a.re) * B.x i z ≤
              ((G.packet i sourceSign).source q).cost z := by
  intro ρ hρ
  obtain ⟨M₁, c₁, hM₁, hc₁, H₁, h₁, hjoin⟩ := exists_large_slope_ratio_join_of_window G Q B far ρ hρ
  obtain ⟨M₂, c₂, hM₂, hc₂, H₂, _, hle⟩ := exists_large_slope_ratio_cutoff_le G Q S B growth far ρ hρ
  obtain ⟨M₃, c₃, hM₃, hc₃, H₃, _, hgt⟩ := exists_large_slope_ratio_cutoff_gt_of_window G Q B far ρ hρ
  let H := enlargeCoupledFarThreshold
    (combineCoupledFarThreshold H₁ (combineCoupledFarThreshold H₂ H₃)) 0
  refine ⟨max M₁ (max M₂ M₃), min c₁ (min c₂ c₃), lt_max_of_lt_left hM₁,
    lt_min hc₁ (lt_min hc₂ hc₃), H,
    fun i u h => h₁ i u (combineCoupledFarThreshold_ready
      (raiseComparisonThreshold_ready_base h)).1, ?_⟩
  intro i hp a ha hready hslope sourceSign q z hz hmz hnz hx
  have hbase := raiseComparisonThreshold_ready_base hready
  have hr₁ := combineCoupledFarThreshold_ready hbase
  have hr₂ := combineCoupledFarThreshold_ready hr₁.2
  have horder := referenceLog_antitone_of_enlarged_ready _ le_rfl hready
  have hgap : 0 ≤ precedingGap (A.test i).path p hp a.re := by
    have hlt : previousLevel p hp ≤ p := by change p.val - 1 ≤ p.val; omega
    have := horder hlt
    unfold precedingGap
    linarith
  have hadom : a ∈ B.domain i := ha.1
  have hxa := B.positive i a hadom
  have hxz : 0 ≤ B.x i z := le_trans (mul_pos hρ hxa).le hx
  have hmono : ∀ c, min c₁ (min c₂ c₃) ≤ c →
      Real.exp (min c₁ (min c₂ c₃) * precedingGap (A.test i).path p hp a.re) * B.x i z ≤
        Real.exp (c * precedingGap (A.test i).path p hp a.re) * B.x i z := fun c hc =>
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc hgap)) hxz
  cases hmech : ((G.packet i sourceSign).source q).mechanism with
  | cutoff rule r hrj hr hbefore cosineNode hlater =>
    obtain ⟨child, _, hpositive, hchildbefore⟩ := F.leading r hr
    rcases le_or_gt child p with hchild | hchild
    · exact (hmono c₂ ((min_le_right _ _).trans (min_le_left _ _))).trans
        (hle i hp a ha hr₂.1 ((le_max_left _ _).trans ((le_max_right _ _).trans hslope))
          sourceSign q z hz hnz hx rule r hrj hr hbefore
          cosineNode hlater hmech child hpositive hchildbefore hchild)
    · exact (hmono c₃ ((min_le_right _ _).trans (min_le_right _ _))).trans
        (hgt i hp a ha hr₂.2 ((le_max_right _ _).trans ((le_max_right _ _).trans hslope))
          sourceSign q z hz hmz hnz hx rule r hrj hr hbefore
          cosineNode hlater hmech child hpositive hchildbefore hchild)
  | join t ht =>
    exact (hmono c₁ (min_le_left _ _)).trans
      (hjoin i hp a ha hr₁.1 ((le_max_left _ _).trans hslope) sourceSign q z hz hnz hx t ht hmech)

end Hilbert16.PackageProofs.SourceRatios
