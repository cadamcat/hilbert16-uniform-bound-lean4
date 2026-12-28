import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BoundedJoinRatios
import Hilbert16.Separation.BoundedWindowFacts
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffGtBounded
import Hilbert16.Separation.CutoffGtLarge
import Hilbert16.Separation.CutoffSlopeRatios
import Hilbert16.Separation.FringeComparisons
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.JoinSlopeRatios
import Hilbert16.Separation.OuterLeadingRatios
import Hilbert16.Separation.SecondaryCosine
import Hilbert16.Separation.SourceEscape
import Hilbert16.Separation.SourceWindows
import Hilbert16.Separation.TargetComparisons
/-!
Source ratios in the two slope regimes, split by the actual source mechanism:
selected joins, cutoffs whose leading child is at most the outer index, and
cutoffs whose leading child lies beyond it. Source: §3, lines 535–548, 574–760.
-/

open Set Filter Hilbert16.Blueprint
open scoped BigOperators

namespace Hilbert16.Separation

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

/-- Bounded-slope ratio at preceding-fringe targets for selected-join sources.
Source: 03-separation.tex:535–541, 574–616, 617–630. -/
theorem exists_bounded_slope_ratio_join (G : CoupledFamily A E p ell)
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
            ∀ (t : Fin m) (ht : t < (G.packet i sourceSign).sourceBand q),
            ((G.packet i sourceSign).source q).mechanism = .join t ht →
            c * Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                ((G.packet i sourceSign).source q).cost z := by
  exact exists_bounded_slope_ratio_join_of_window G Q B far

/-- Bounded-slope ratio at preceding-fringe targets for cutoff sources whose leading child is before the outer index.
Source: 03-separation.tex:535–541, 574–616, 632–700. -/
theorem exists_bounded_slope_ratio_cutoff_lt (G : CoupledFamily A E p ell)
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
              (∀ l, l < child → F.coefficient r l = 0) → child < p →
            c * Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                ((G.packet i sourceSign).source q).cost z := by
  exact exists_bounded_slope_ratio_cutoff_lt_of_window G Q B far
/-- Bounded-slope ratio at preceding-fringe targets for cutoff sources whose leading child is the outer index (the side buffer absorbs later terms).
Source: 03-separation.tex:535–541, 574–616, 632–700. -/
theorem exists_bounded_slope_ratio_cutoff_eq (G : CoupledFamily A E p ell)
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
              (∀ l, l < child → F.coefficient r l = 0) → child = p →
            c * Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                ((G.packet i sourceSign).source q).cost z := by
  intro ρ M hρ hM
  obtain ⟨farc, _, compc, hcompc, hfringe⟩ := exists_proxy_fringe_comparisons Q B
  obtain ⟨H, hH, hcore⟩ := exists_bounded_cutoff_eq_ratio_core G Q B
    (combineCoupledFarThreshold far farc) ρ M compc hρ hM hcompc
  refine ⟨1, one_pos, H, fun i u h => (combineCoupledFarThreshold_ready (hH i u h)).1, ?_⟩
  intro i sign hp a ha hready hslope sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode
    hlater hmech child hpositive hchildbefore hchildp
  rw [hchildp] at hpositive hchildbefore
  exact hcore i hp a ⟨sign, ha.1⟩ hready hslope
    (hfringe compc le_rfl i sign hp a ha (combineCoupledFarThreshold_ready (hH i a.re hready)).2).1
    sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode hlater hmech hpositive hchildbefore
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
  obtain ⟨c₁, hc₁, H₁, h₁, hlt⟩ := exists_bounded_slope_ratio_cutoff_lt G Q S B growth far ρ M hρ hM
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

/-- Bounded-slope ratio at preceding-fringe targets for cutoff sources whose leading child lies beyond the outer index.
Source: 03-separation.tex:535–541, 574–616, 640–700. -/
theorem exists_bounded_slope_ratio_cutoff_gt (G : CoupledFamily A E p ell)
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
            ∀ (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sourceSign).sourceBand q)
            (hr : r ∉ Set.range F.freeNode)
            (hbefore : ∀ l, l < (G.packet i sourceSign).sourceBand q → F.coefficient r l = 0)
            (cosineNode : Option (Fin m))
            (hlater : ∀ l, cosineNode = some l → (G.packet i sourceSign).sourceBand q ≤ l),
            ((G.packet i sourceSign).source q).mechanism =
              .cutoff rule r hrj hr hbefore cosineNode hlater →
            ∀ child : Fin m, 0 < F.coefficient r child →
              (∀ l, l < child → F.coefficient r l = 0) → p < child →
            c * Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                ((G.packet i sourceSign).source q).cost z := by
  intro ρ M hρ hM
  obtain ⟨farc, _, compc, hcompc, hfringe⟩ := exists_proxy_fringe_comparisons Q B
  obtain ⟨c, hc, H, hH, hcore⟩ := exists_bounded_cutoff_gt_ratio_core G Q B
    (combineCoupledFarThreshold far farc) ρ M compc hρ hM hcompc
  refine ⟨c, hc, H, fun i u h => (combineCoupledFarThreshold_ready (hH i u h)).1, ?_⟩
  intro i sign hp a ha hready hslope sourceSign q z hz hmz hnz hx rule r hrj hr hbefore cosineNode
    hlater hmech child hpositive hchildbefore hchildp
  exact hcore i hp a ⟨sign, ha.1⟩ hready hslope
    (hfringe compc le_rfl i sign hp a ha (combineCoupledFarThreshold_ready (hH i a.re hready)).2).1
    sourceSign q z hz hmz hnz hx rule r hrj hr hbefore cosineNode hlater hmech child hpositive
    hchildbefore hchildp

/-- Bounded-slope ratio at central targets with slope bounded above and below,
for selected-join sources. Source: 03-separation.tex:542–543, 574–616, 617–630. -/
theorem exists_bounded_central_slope_ratio_join (G : CoupledFamily A E p ell)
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
            ∀ (t : Fin m) (ht : t < (G.packet i sourceSign).sourceBand q),
            ((G.packet i sourceSign).source q).mechanism = .join t ht →
            c * Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                ((G.packet i sourceSign).source q).cost z := by
  exact exists_bounded_central_slope_ratio_join_of_window G Q B far

/-- Bounded-slope ratio at central targets with slope bounded above and below,
for cutoff sources whose leading child is before the outer index. Source: 03-separation.tex:542–543, 574–616, 632–700. -/
theorem exists_bounded_central_slope_ratio_cutoff_lt (G : CoupledFamily A E p ell)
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
              (∀ l, l < child → F.coefficient r l = 0) → child < p →
            c * Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                ((G.packet i sourceSign).source q).cost z := by
  exact exists_bounded_central_slope_ratio_cutoff_lt_of_window G Q B far
/-- Bounded-slope ratio at central targets with slope bounded above and below,
for cutoff sources whose leading child is the outer index (the side buffer absorbs later terms). Source: 03-separation.tex:542–543, 574–616, 632–700. -/
theorem exists_bounded_central_slope_ratio_cutoff_eq (G : CoupledFamily A E p ell)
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
              (∀ l, l < child → F.coefficient r l = 0) → child = p →
            c * Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                ((G.packet i sourceSign).source q).cost z := by
  intro ρ low high hρ hlow hlh
  have hhigh : 0 < high := hlow.trans_le hlh
  obtain ⟨farc, _, compc, hcompc, hcentral⟩ := exists_proxy_central_comparisons B
  obtain ⟨H, hH, hcore⟩ := exists_bounded_cutoff_eq_ratio_core G Q B
    (combineCoupledFarThreshold far farc) ρ high compc hρ hhigh hcompc
  refine ⟨1, one_pos, H, fun i u h => (combineCoupledFarThreshold_ready (hH i u h)).1, ?_⟩
  intro i hp a ha hready hlowa hslope sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode
    hlater hmech child hpositive hchildbefore hchildp
  rw [hchildp] at hpositive hchildbefore
  have hxa0 := (hcentral i a ha (combineCoupledFarThreshold_ready (hH i a.re hready)).2).1
  have hr0 : 0 < precedingSlope (A.test i).path p hp a.re := hlow.trans_le hlowa
  have hxa : (A.test i).path.scale p a.re * precedingSlope (A.test i).path p hp a.re /
      (1 + precedingSlope (A.test i).path p hp a.re) / compc ≤ B.x i a := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hcompc.le) hxa0
    rw [div_le_iff₀ (by linarith)]
    have := Real.exp_pos ((A.test i).path.referenceLog p a.re)
    change Real.exp _ * _ ≤ Real.exp _ * (1 + _)
    nlinarith
  exact hcore i hp a ha.1 hready hslope hxa sourceSign q z hz hnz hx rule r hrj hr hbefore
    cosineNode hlater hmech hpositive hchildbefore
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
  obtain ⟨c₁, hc₁, H₁, h₁, hlt⟩ := exists_bounded_central_slope_ratio_cutoff_lt G Q S B growth far ρ low high hρ hlow hle'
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

/-- Bounded-slope ratio at central targets with slope bounded above and below,
for cutoff sources whose leading child lies beyond the outer index. Source: 03-separation.tex:542–543, 574–616, 640–700. -/
theorem exists_bounded_central_slope_ratio_cutoff_gt (G : CoupledFamily A E p ell)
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
            ∀ (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sourceSign).sourceBand q)
            (hr : r ∉ Set.range F.freeNode)
            (hbefore : ∀ l, l < (G.packet i sourceSign).sourceBand q → F.coefficient r l = 0)
            (cosineNode : Option (Fin m))
            (hlater : ∀ l, cosineNode = some l → (G.packet i sourceSign).sourceBand q ≤ l),
            ((G.packet i sourceSign).source q).mechanism =
              .cutoff rule r hrj hr hbefore cosineNode hlater →
            ∀ child : Fin m, 0 < F.coefficient r child →
              (∀ l, l < child → F.coefficient r l = 0) → p < child →
            c * Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                ((G.packet i sourceSign).source q).cost z := by
  intro ρ low high hρ hlow hlh
  have hhigh : 0 < high := hlow.trans_le hlh
  obtain ⟨farc, _, compc, hcompc, hcentral⟩ := exists_proxy_central_comparisons B
  obtain ⟨c, hc, H, hH, hcore⟩ := exists_bounded_cutoff_gt_ratio_core G Q B
    (combineCoupledFarThreshold far farc) ρ high compc hρ hhigh hcompc
  refine ⟨c, hc, H, fun i u h => (combineCoupledFarThreshold_ready (hH i u h)).1, ?_⟩
  intro i hp a ha hready hlowa hslope sourceSign q z hz hmz hnz hx rule r hrj hr hbefore cosineNode
    hlater hmech child hpositive hchildbefore hchildp
  have hxa0 := (hcentral i a ha (combineCoupledFarThreshold_ready (hH i a.re hready)).2).1
  have hr0 : 0 < precedingSlope (A.test i).path p hp a.re := hlow.trans_le hlowa
  have hxa : (A.test i).path.scale p a.re * precedingSlope (A.test i).path p hp a.re /
      (1 + precedingSlope (A.test i).path p hp a.re) / compc ≤ B.x i a := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hcompc.le) hxa0
    rw [div_le_iff₀ (by linarith)]
    have := Real.exp_pos ((A.test i).path.referenceLog p a.re)
    change Real.exp _ * _ ≤ Real.exp _ * (1 + _)
    nlinarith
  exact hcore i hp a ha.1 hready hslope hxa sourceSign q z hz hmz hnz hx rule r hrj hr hbefore
    cosineNode hlater hmech child hpositive hchildbefore hchildp

/-- Large-slope ratio `U/x ≥ e^{c g_0}` at central targets for selected-join sources.
Source: 03-separation.tex:544–548, 700–760, 617–630. -/
theorem exists_large_slope_ratio_join (G : CoupledFamily A E p ell)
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
            ∀ (t : Fin m) (ht : t < (G.packet i sourceSign).sourceBand q),
            ((G.packet i sourceSign).source q).mechanism = .join t ht →
            Real.exp (c * precedingGap (A.test i).path p hp a.re) * B.x i z ≤
              ((G.packet i sourceSign).source q).cost z := by
  exact exists_large_slope_ratio_join_of_window G Q B far

/-- Large-slope ratio `U/x ≥ e^{c g_0}` at central targets for cutoff sources whose leading child is before the outer index.
Source: 03-separation.tex:544–548, 700–760, 632–700. -/
theorem exists_large_slope_ratio_cutoff_lt (G : CoupledFamily A E p ell)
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
              (∀ l, l < child → F.coefficient r l = 0) → child < p →
            Real.exp (c * precedingGap (A.test i).path p hp a.re) * B.x i z ≤
              ((G.packet i sourceSign).source q).cost z := by
  exact exists_large_slope_ratio_cutoff_lt_of_window G Q B far
/-- Large-slope ratio `U/x ≥ e^{c g_0}` at central targets for cutoff sources whose leading child is the outer index (the side buffer absorbs later terms).
Source: 03-separation.tex:544–548, 700–760, 632–700. -/
theorem exists_large_slope_ratio_cutoff_eq (G : CoupledFamily A E p ell)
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
              (∀ l, l < child → F.coefficient r l = 0) → child = p →
            Real.exp (c * precedingGap (A.test i).path p hp a.re) * B.x i z ≤
              ((G.packet i sourceSign).source q).cost z := by
  exact exists_large_slope_ratio_cutoff_eq_of_window G Q B far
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
  obtain ⟨M₁, c₁, hM₁, hc₁, H₁, h₁, hlt⟩ := exists_large_slope_ratio_cutoff_lt G Q S B growth far ρ hρ
  obtain ⟨M₂, c₂, hM₂, hc₂, H₂, _, heq⟩ := exists_large_slope_ratio_cutoff_eq G Q S B growth far ρ hρ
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

/-- Large-slope ratio `U/x ≥ e^{c g_0}` at central targets for cutoff sources whose leading child lies beyond the outer index.
Source: 03-separation.tex:544–548, 700–760, 640–700. -/
theorem exists_large_slope_ratio_cutoff_gt (G : CoupledFamily A E p ell)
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
            ∀ (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sourceSign).sourceBand q)
            (hr : r ∉ Set.range F.freeNode)
            (hbefore : ∀ l, l < (G.packet i sourceSign).sourceBand q → F.coefficient r l = 0)
            (cosineNode : Option (Fin m))
            (hlater : ∀ l, cosineNode = some l → (G.packet i sourceSign).sourceBand q ≤ l),
            ((G.packet i sourceSign).source q).mechanism =
              .cutoff rule r hrj hr hbefore cosineNode hlater →
            ∀ child : Fin m, 0 < F.coefficient r child →
              (∀ l, l < child → F.coefficient r l = 0) → p < child →
            Real.exp (c * precedingGap (A.test i).path p hp a.re) * B.x i z ≤
              ((G.packet i sourceSign).source q).cost z := by
  exact exists_large_slope_ratio_cutoff_gt_of_window G Q B far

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
  obtain ⟨c₁, hc₁, H₁, h₁, hjoin⟩ := exists_bounded_slope_ratio_join G Q S B growth far ρ M hρ hM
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
  obtain ⟨c₁, hc₁, H₁, h₁, hjoin⟩ := exists_bounded_central_slope_ratio_join G Q S B growth far ρ low high hρ hlow hle'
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
  obtain ⟨M₁, c₁, hM₁, hc₁, H₁, h₁, hjoin⟩ := exists_large_slope_ratio_join G Q S B growth far ρ hρ
  obtain ⟨M₂, c₂, hM₂, hc₂, H₂, _, hle⟩ := exists_large_slope_ratio_cutoff_le G Q S B growth far ρ hρ
  obtain ⟨M₃, c₃, hM₃, hc₃, H₃, _, hgt⟩ := exists_large_slope_ratio_cutoff_gt G Q S B growth far ρ hρ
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

end Hilbert16.Separation
