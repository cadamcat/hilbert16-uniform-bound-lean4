import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceRatios.BoundedCentralJoinRatios
import Hilbert16.PackageProofs.SourceRatios.BoundedFringeJoinRatios
import Hilbert16.PackageProofs.SourceRatios.CutoffEqTargets
import Hilbert16.PackageProofs.SourceRatios.CutoffGtTargets
import Hilbert16.PackageProofs.SourceRatios.CutoffLtCentral
import Hilbert16.PackageProofs.SourceRatios.CutoffLtFringe
import Hilbert16.PackageProofs.SourceRatios.DomainStart
import Hilbert16.PackageProofs.SourceRatios.PrecedingTargets
import Hilbert16.PackageProofs.SourceRatios.ScalarThresholds
import Hilbert16.PackageProofs.SourceRatios.Targets
/-!
# Bounded source ratios over all source mechanisms

Source: 03-separation.tex:535–543,574–700.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The preceding gap speed is positive on every proxy point. -/
theorem precedingGapSpeed_pos_of_proxy (B : CoupledProxyFamily G) {i : ι} (hp : 0 < p.val)
    {z : ℂ} (hz : z ∈ B.domain i) : 0 < precedingGapSpeed (A.test i).path p hp z.re := by
  obtain ⟨sign, hsign⟩ := hz
  have hcommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry
    ((B.narrowing i).coupled_subset sign hsign)
  have hstart : ((A.test i).geometry.room true (previousLevel p hp)).start < z.re := by
    rw [(A.test i).geometry.common_start]; exact hcommon
  have hlt : previousLevel p hp < p := by change p.val - 1 < p.val; omega
  have := (A.test i).geometry.real_rate_order true (previousLevel p hp) (previousLevel p hp) p z.re
    hstart hlt
  unfold precedingGapSpeed
  linarith


/-- Bounded-slope ratio at preceding-fringe targets for cutoff sources whose leading child is at most the outer index.
Source: 03-separation.tex:535–541, 574–616, 632–700. -/
theorem exists_bounded_slope_ratio_cutoff_le (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (far : CoupledFarThreshold G) :
    ∀ ρ M : ℝ, 0 < ρ → 0 < M →
      ∃ c : ℝ, 0 < c ∧ ∃ H : CoupledFarThreshold G,
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i sign (hp : 0 < p.val) a,
          a ∈ precedingFringeTargets B i sign hp → H.threshold.Ready (A.test i).path a.re →
          precedingSlope (A.test i).path p hp a.re ≤ M →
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
            c * Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                ((G.packet i sourceSign).source q).cost z := by
  intro ρ M hρ hM
  obtain ⟨c₁, hc₁, H₁, h₁, hlt⟩ := exists_bounded_slope_ratio_cutoff_lt_of_window G Q B far ρ M hρ hM
  obtain ⟨c₂, hc₂, H₂, _, heq⟩ := exists_bounded_slope_ratio_cutoff_eq G Q S B growth far ρ M hρ hM
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, combineCoupledFarThreshold H₁ H₂,
    fun i u h => h₁ i u (combineCoupledFarThreshold_ready h).1, ?_⟩
  intro i sign hp a ha hready hslope sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode hlater
    hmech child hpositive hchildbefore hchild
  have hb := combineCoupledFarThreshold_ready hready
  have hadom : a ∈ B.domain i := ⟨sign, ha.1⟩
  have hxa := B.positive i a hadom
  have hxz : 0 ≤ B.x i z := le_trans (mul_pos hρ hxa).le hx
  have hfactor : 0 ≤ Real.exp (precedingGap (A.test i).path p hp a.re) /
      precedingGapSpeed (A.test i).path p hp a.re * B.x i z :=
    mul_nonneg (div_nonneg (Real.exp_pos _).le
      (precedingGapSpeed_pos_of_proxy B hp hadom).le) hxz
  have hmono : ∀ c, min c₁ c₂ ≤ c →
      min c₁ c₂ * Real.exp (precedingGap (A.test i).path p hp a.re) /
        precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
      c * Real.exp (precedingGap (A.test i).path p hp a.re) /
        precedingGapSpeed (A.test i).path p hp a.re * B.x i z := by
    intro c hc
    have := mul_le_mul_of_nonneg_right hc hfactor
    calc _ = min c₁ c₂ * (Real.exp (precedingGap (A.test i).path p hp a.re) /
          precedingGapSpeed (A.test i).path p hp a.re * B.x i z) := by ring
      _ ≤ c * (Real.exp (precedingGap (A.test i).path p hp a.re) /
          precedingGapSpeed (A.test i).path p hp a.re * B.x i z) := this
      _ = _ := by ring
  rcases lt_or_eq_of_le hchild with hlt' | heq'
  · exact (hmono c₁ (min_le_left _ _)).trans (hlt i sign hp a ha hb.1 hslope sourceSign q z hz hnz hx
      rule r hrj hr hbefore cosineNode hlater hmech child hpositive hchildbefore hlt')
  · exact (hmono c₂ (min_le_right _ _)).trans (heq i sign hp a ha hb.2 hslope sourceSign q z hz hnz hx
      rule r hrj hr hbefore cosineNode hlater hmech child hpositive hchildbefore heq')

/-- Bounded-slope ratio at central targets with slope bounded above and below,
for cutoff sources whose leading child is at most the outer index. Source: 03-separation.tex:542–543, 574–616, 632–700. -/
theorem exists_bounded_central_slope_ratio_cutoff_le (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (far : CoupledFarThreshold G) :
    ∀ ρ low high : ℝ, 0 < ρ → 0 < low → low ≤ high →
      ∃ c : ℝ, 0 < c ∧ ∃ H : CoupledFarThreshold G,
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
          H.threshold.Ready (A.test i).path a.re →
          low ≤ precedingSlope (A.test i).path p hp a.re →
          precedingSlope (A.test i).path p hp a.re ≤ high →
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
            c * Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                ((G.packet i sourceSign).source q).cost z := by
  intro ρ low high hρ hlow hle'
  obtain ⟨c₁, hc₁, H₁, h₁, hlt⟩ := exists_bounded_central_slope_ratio_cutoff_lt_of_window G Q B far ρ low high hρ hlow hle'
  obtain ⟨c₂, hc₂, H₂, _, heq⟩ := exists_bounded_central_slope_ratio_cutoff_eq G Q S B growth far ρ low high hρ hlow hle'
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, combineCoupledFarThreshold H₁ H₂,
    fun i u h => h₁ i u (combineCoupledFarThreshold_ready h).1, ?_⟩
  intro i hp a ha hready hlowslope hhighslope sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode hlater
    hmech child hpositive hchildbefore hchild
  have hb := combineCoupledFarThreshold_ready hready
  have hadom : a ∈ B.domain i := ha.1
  have hxa := B.positive i a hadom
  have hxz : 0 ≤ B.x i z := le_trans (mul_pos hρ hxa).le hx
  have hfactor : 0 ≤ Real.exp (precedingGap (A.test i).path p hp a.re) /
      precedingGapSpeed (A.test i).path p hp a.re * B.x i z :=
    mul_nonneg (div_nonneg (Real.exp_pos _).le
      (precedingGapSpeed_pos_of_proxy B hp hadom).le) hxz
  have hmono : ∀ c, min c₁ c₂ ≤ c →
      min c₁ c₂ * Real.exp (precedingGap (A.test i).path p hp a.re) /
        precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
      c * Real.exp (precedingGap (A.test i).path p hp a.re) /
        precedingGapSpeed (A.test i).path p hp a.re * B.x i z := by
    intro c hc
    have := mul_le_mul_of_nonneg_right hc hfactor
    calc _ = min c₁ c₂ * (Real.exp (precedingGap (A.test i).path p hp a.re) /
          precedingGapSpeed (A.test i).path p hp a.re * B.x i z) := by ring
      _ ≤ c * (Real.exp (precedingGap (A.test i).path p hp a.re) /
          precedingGapSpeed (A.test i).path p hp a.re * B.x i z) := this
      _ = _ := by ring
  rcases lt_or_eq_of_le hchild with hlt' | heq'
  · exact (hmono c₁ (min_le_left _ _)).trans (hlt i hp a ha hb.1 hlowslope hhighslope sourceSign q z hz hnz hx
      rule r hrj hr hbefore cosineNode hlater hmech child hpositive hchildbefore hlt')
  · exact (hmono c₂ (min_le_right _ _)).trans (heq i hp a ha hb.2 hlowslope hhighslope sourceSign q z hz hnz hx
      rule r hrj hr hbefore cosineNode hlater hmech child hpositive hchildbefore heq')

/-- Bounded-slope source ratio, assembled over the source mechanisms. -/
theorem exists_bounded_slope_source_ratio_of_mechanisms (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (far : CoupledFarThreshold G) :
    ∀ ρ M : ℝ, 0 < ρ → 0 < M →
      ∃ c : ℝ, 0 < c ∧ ∃ H : CoupledFarThreshold G,
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i sign (hp : 0 < p.val) a,
          a ∈ precedingFringeTargets B i sign hp → H.threshold.Ready (A.test i).path a.re →
          precedingSlope (A.test i).path p hp a.re ≤ M →
          ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
            (A.test i).geometry.commonStart + 1 ≤ z.re →
            ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
            c * Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                ((G.packet i sourceSign).source q).cost z := by
  intro ρ M hρ hM
  obtain ⟨c₁, hc₁, H₁, h₁, hjoin⟩ := exists_bounded_slope_ratio_join_of_window G Q B far ρ M hρ hM
  obtain ⟨c₂, hc₂, H₂, _, hle⟩ := exists_bounded_slope_ratio_cutoff_le G Q S B growth far ρ M hρ hM
  obtain ⟨c₃, hc₃, H₃, _, hgt⟩ := exists_bounded_slope_ratio_cutoff_gt G Q S B growth far ρ M hρ hM
  refine ⟨min c₁ (min c₂ c₃), lt_min hc₁ (lt_min hc₂ hc₃),
    combineCoupledFarThreshold H₁ (combineCoupledFarThreshold H₂ H₃),
    fun i u h => h₁ i u (combineCoupledFarThreshold_ready h).1, ?_⟩
  intro i sign hp a ha hready hslope sourceSign q z hz hmz hnz hx
  have hr₁ := combineCoupledFarThreshold_ready hready
  have hr₂ := combineCoupledFarThreshold_ready hr₁.2
  have hadom : a ∈ B.domain i := ⟨sign, ha.1⟩
  have hxa := B.positive i a hadom
  have hxz : 0 ≤ B.x i z := le_trans (mul_pos hρ hxa).le hx
  have hfactor : 0 ≤ Real.exp (precedingGap (A.test i).path p hp a.re) /
      precedingGapSpeed (A.test i).path p hp a.re * B.x i z :=
    mul_nonneg (div_nonneg (Real.exp_pos _).le
      (precedingGapSpeed_pos_of_proxy B hp hadom).le) hxz
  have hmono : ∀ c, min c₁ (min c₂ c₃) ≤ c →
      min c₁ (min c₂ c₃) * Real.exp (precedingGap (A.test i).path p hp a.re) /
        precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
      c * Real.exp (precedingGap (A.test i).path p hp a.re) /
        precedingGapSpeed (A.test i).path p hp a.re * B.x i z := by
    intro c hc
    have := mul_le_mul_of_nonneg_right hc hfactor
    calc _ = min c₁ (min c₂ c₃) * (Real.exp (precedingGap (A.test i).path p hp a.re) /
          precedingGapSpeed (A.test i).path p hp a.re * B.x i z) := by ring
      _ ≤ c * (Real.exp (precedingGap (A.test i).path p hp a.re) /
          precedingGapSpeed (A.test i).path p hp a.re * B.x i z) := this
      _ = _ := by ring
  cases hmech : ((G.packet i sourceSign).source q).mechanism with
  | cutoff rule r hrj hr hbefore cosineNode hlater =>
    obtain ⟨child, _, hpositive, hchildbefore⟩ := F.leading r hr
    rcases le_or_gt child p with hchild | hchild
    · exact (hmono c₂ ((min_le_right _ _).trans (min_le_left _ _))).trans
        (hle i sign hp a ha hr₂.1 hslope sourceSign q z hz hnz hx rule r hrj hr hbefore
          cosineNode hlater hmech child hpositive hchildbefore hchild)
    · exact (hmono c₃ ((min_le_right _ _).trans (min_le_right _ _))).trans
        (hgt i sign hp a ha hr₂.2 hslope sourceSign q z hz hmz hnz hx rule r hrj hr hbefore
          cosineNode hlater hmech child hpositive hchildbefore hchild)
  | join t ht =>
    exact (hmono c₁ (min_le_left _ _)).trans
      (hjoin i sign hp a ha hr₁.1 hslope sourceSign q z hz hnz hx t ht hmech)

/-- Bounded central-slope source ratio, assembled over the source mechanisms. -/
theorem exists_bounded_central_slope_source_ratio_of_mechanisms (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (far : CoupledFarThreshold G) :
    ∀ ρ low high : ℝ, 0 < ρ → 0 < low → low ≤ high →
      ∃ c : ℝ, 0 < c ∧ ∃ H : CoupledFarThreshold G,
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
          H.threshold.Ready (A.test i).path a.re →
          low ≤ precedingSlope (A.test i).path p hp a.re →
          precedingSlope (A.test i).path p hp a.re ≤ high →
          ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
            (A.test i).geometry.commonStart + 1 ≤ z.re →
            ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
            c * Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                ((G.packet i sourceSign).source q).cost z := by
  intro ρ low high hρ hlow hle'
  obtain ⟨c₁, hc₁, H₁, h₁, hjoin⟩ := exists_bounded_central_slope_ratio_join_of_window G Q B far ρ low high hρ hlow hle'
  obtain ⟨c₂, hc₂, H₂, _, hle⟩ := exists_bounded_central_slope_ratio_cutoff_le G Q S B growth far ρ low high hρ hlow hle'
  obtain ⟨c₃, hc₃, H₃, _, hgt⟩ := exists_bounded_central_slope_ratio_cutoff_gt G Q S B growth far ρ low high hρ hlow hle'
  refine ⟨min c₁ (min c₂ c₃), lt_min hc₁ (lt_min hc₂ hc₃),
    combineCoupledFarThreshold H₁ (combineCoupledFarThreshold H₂ H₃),
    fun i u h => h₁ i u (combineCoupledFarThreshold_ready h).1, ?_⟩
  intro i hp a ha hready hlowslope hhighslope sourceSign q z hz hmz hnz hx
  have hr₁ := combineCoupledFarThreshold_ready hready
  have hr₂ := combineCoupledFarThreshold_ready hr₁.2
  have hadom : a ∈ B.domain i := ha.1
  have hxa := B.positive i a hadom
  have hxz : 0 ≤ B.x i z := le_trans (mul_pos hρ hxa).le hx
  have hfactor : 0 ≤ Real.exp (precedingGap (A.test i).path p hp a.re) /
      precedingGapSpeed (A.test i).path p hp a.re * B.x i z :=
    mul_nonneg (div_nonneg (Real.exp_pos _).le
      (precedingGapSpeed_pos_of_proxy B hp hadom).le) hxz
  have hmono : ∀ c, min c₁ (min c₂ c₃) ≤ c →
      min c₁ (min c₂ c₃) * Real.exp (precedingGap (A.test i).path p hp a.re) /
        precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
      c * Real.exp (precedingGap (A.test i).path p hp a.re) /
        precedingGapSpeed (A.test i).path p hp a.re * B.x i z := by
    intro c hc
    have := mul_le_mul_of_nonneg_right hc hfactor
    calc _ = min c₁ (min c₂ c₃) * (Real.exp (precedingGap (A.test i).path p hp a.re) /
          precedingGapSpeed (A.test i).path p hp a.re * B.x i z) := by ring
      _ ≤ c * (Real.exp (precedingGap (A.test i).path p hp a.re) /
          precedingGapSpeed (A.test i).path p hp a.re * B.x i z) := this
      _ = _ := by ring
  cases hmech : ((G.packet i sourceSign).source q).mechanism with
  | cutoff rule r hrj hr hbefore cosineNode hlater =>
    obtain ⟨child, _, hpositive, hchildbefore⟩ := F.leading r hr
    rcases le_or_gt child p with hchild | hchild
    · exact (hmono c₂ ((min_le_right _ _).trans (min_le_left _ _))).trans
        (hle i hp a ha hr₂.1 hlowslope hhighslope sourceSign q z hz hnz hx rule r hrj hr hbefore
          cosineNode hlater hmech child hpositive hchildbefore hchild)
    · exact (hmono c₃ ((min_le_right _ _).trans (min_le_right _ _))).trans
        (hgt i hp a ha hr₂.2 hlowslope hhighslope sourceSign q z hz hmz hnz hx rule r hrj hr hbefore
          cosineNode hlater hmech child hpositive hchildbefore hchild)
  | join t ht =>
    exact (hmono c₁ (min_le_left _ _)).trans
      (hjoin i hp a ha hr₁.1 hlowslope hhighslope sourceSign q z hz hnz hx t ht hmech)

end Hilbert16.PackageProofs.SourceRatios
