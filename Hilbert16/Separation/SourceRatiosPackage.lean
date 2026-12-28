import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffGtEscape
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.FringeComparisons
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.SlopeRatios
import Hilbert16.Separation.TargetComparisons
/-!
Cost-to-barrier source ratios for a positive holomorphic proxy barrier,
in the bounded-slope and large-slope target regimes, together with the
uniform escape of every supported source at infinity.
Source: §3, lines 522–795 and 1376–1379.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Target comparisons `x_a ≍ Re Z_n(s_a) ≍ e^{f_n(u_a)} r_0/(1+r_0)` on the
preceding fringe, and `x_a ≍ e^{f_n(u_a)}` at central targets.
Source: 03-separation.tex:529–534, proof 556–650. -/
theorem exists_proxy_target_comparisons (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u →
        B.far.threshold.Ready (A.test i).path u) ∧
      ∃ comparison : ℝ, 0 < comparison ∧
        (∀ i sign (hp : 0 < p.val) a,
          a ∈ precedingFringeTargets B i sign hp → far.threshold.Ready (A.test i).path a.re →
          let r := precedingSlope (A.test i).path p hp a.re
          let expected := (A.test i).path.scale p a.re * r / (1 + r)
          expected / comparison ≤ B.x i a ∧ B.x i a ≤ comparison * expected ∧
            (B.scale i p a).re / comparison ≤ B.x i a ∧
              B.x i a ≤ comparison * (B.scale i p a).re) ∧
        ∀ i a, a ∈ centralCoupledTargets B i →
          far.threshold.Ready (A.test i).path a.re →
          (A.test i).path.scale p a.re / comparison ≤ B.x i a ∧
            B.x i a ≤ comparison * (A.test i).path.scale p a.re := by
  obtain ⟨far₁, h₁, c₁, hc₁, hfringe⟩ := exists_proxy_fringe_comparisons Q B
  obtain ⟨far₂, _, c₂, hc₂, hcentral⟩ := exists_proxy_central_comparisons B
  refine ⟨combineCoupledFarThreshold far₁ far₂,
    fun i u h => h₁ i u (combineCoupledFarThreshold_ready h).1, max c₁ c₂,
    lt_max_of_lt_left hc₁, ?_, ?_⟩
  · intro i sign hp a ha hready
    exact hfringe (max c₁ c₂) (le_max_left _ _) i sign hp a ha
      (combineCoupledFarThreshold_ready hready).1
  · intro i a ha hready
    obtain ⟨hlow, hhigh⟩ := hcentral i a ha (combineCoupledFarThreshold_ready hready).2
    have hs : 0 < (A.test i).path.scale p a.re := Real.exp_pos _
    exact ⟨(div_le_div_of_nonneg_left hs.le hc₂ (le_max_right _ _)).trans hlow,
      hhigh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le)⟩

/-- Bounded-slope source ratio `U/x ≥ c e^{g_0}/g'(u_a)` at preceding-fringe
targets, for every fixed `ρ` and every fixed upper slope bound.
Source: 03-separation.tex:535–541, proof 556–700. -/
theorem exists_bounded_slope_source_ratio (G : CoupledFamily A E p ell)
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
  exact exists_bounded_slope_source_ratio_of_mechanisms G Q S B growth far

/-- The bounded-slope ratio at central targets whose slope is bounded
above and below by fixed positive constants.
Source: 03-separation.tex:542–543, proof 556–700. -/
theorem exists_bounded_central_slope_source_ratio (G : CoupledFamily A E p ell)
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
  exact exists_bounded_central_slope_source_ratio_of_mechanisms G Q S B growth far

/-- Large-slope source ratio `U/x ≥ e^{c g_0}` at central targets.
Source: 03-separation.tex:544–548, proof 700–760. -/
theorem exists_large_slope_source_ratio (G : CoupledFamily A E p ell)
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
  exact exists_large_slope_source_ratio_of_mechanisms G Q S B growth far

/-- A double exponential eventually dominates every fixed multiple of the
exponential. -/
theorem mul_exp_le_exp_mul_exp {L c u : ℝ} (hc : 0 < c)
    (hu : Real.log (2 * |L| / c ^ 2 + 1) < u) :
    L * Real.exp u ≤ Real.exp (c * Real.exp u) := by
  set t := Real.exp u with ht
  have hpos : 0 < 2 * |L| / c ^ 2 + 1 := by positivity
  have htlarge : 2 * |L| / c ^ 2 + 1 < t := by
    rw [ht, ← Real.exp_log hpos]
    exact Real.exp_lt_exp.mpr hu
  have htpos : 0 < t := Real.exp_pos u
  have hquad : (c * t) ^ 2 / 2 ≤ Real.exp (c * t) := by
    have := Real.pow_div_factorial_le_exp _ (mul_pos hc htpos).le 2
    simpa using this
  have hLt : 2 * |L| ≤ c ^ 2 * t := by
    have h1 : 2 * |L| / c ^ 2 ≤ t := by linarith
    have hc2 : 0 < c ^ 2 := by positivity
    calc 2 * |L| = (2 * |L| / c ^ 2) * c ^ 2 := by field_simp
      _ ≤ t * c ^ 2 := mul_le_mul_of_nonneg_right h1 hc2.le
      _ = c ^ 2 * t := by ring
  calc L * t ≤ |L| * t := mul_le_mul_of_nonneg_right (le_abs_self L) htpos.le
    _ ≤ (c * t) ^ 2 / 2 := by nlinarith
    _ ≤ Real.exp (c * t) := hquad

/-- Uniform escape against the barrier: `U/x → ∞` on supported sources.
Source: 03-separation.tex:549–550, 760–795. -/
theorem exists_source_escape_barrier (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (far : CoupledFarThreshold G) :
    ∀ L : ℝ, 0 < L → ∃ H : CoupledFarThreshold G,
      (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign q z, z ∈ coupledDomain (B.narrowing i).geometry sign p →
        (0 < p.val → (A.test i).geometry.commonStart + 1 ≤ z.re) →
        H.threshold.Ready (A.test i).path z.re →
        ((G.packet i sign).source q).value z ≠ 0 →
        L * B.x i z ≤ ((G.packet i sign).source q).cost z := by
  intro L hL
  obtain ⟨H, _, hescape⟩ := exists_supportedSource_escape_barrier G Q B hL
  refine ⟨combineCoupledFarThreshold far H, fun i u h => (combineCoupledFarThreshold_ready h).1, ?_⟩
  intro i sign q z hz hmargin hready hnonzero
  exact hescape i sign q z hz hmargin (combineCoupledFarThreshold_ready hready).2 hnonzero

/-- Uniform escape against the exponential, from the common double-exponential
source envelope. Source: 03-separation.tex:549–550, 776–786. -/
theorem exists_source_escape_exponential (G : CoupledFamily A E p ell)
    (S : CoupledSourceEnvelope G) (B : CoupledProxyFamily G)
    (far : CoupledFarThreshold G) :
    ∀ L : ℝ, 0 < L → ∃ H : CoupledFarThreshold G,
      (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign q z, z ∈ coupledDomain (B.narrowing i).geometry sign p →
        H.threshold.Ready (A.test i).path z.re →
        ((G.packet i sign).source q).value z ≠ 0 →
        L * Real.exp z.re ≤ ((G.packet i sign).source q).cost z := by
  intro L _
  obtain ⟨H, hbase, hfloor⟩ := exists_coupled_threshold_real_floor
    (combineCoupledFarThreshold far S.far)
    (Real.log (2 * |L| / S.costConstant ^ 2 + 1))
  refine ⟨H, fun i u h => (combineCoupledFarThreshold_ready (hbase i u h)).1, ?_⟩
  intro i sign q z hz hready hnonzero
  have hold := (B.narrowing i).coupled_subset sign hz
  have hstart := path_start_lt_of_coupledDomain_mem (A.test i).geometry hold
  have hboth := combineCoupledFarThreshold_ready (hbase i z.re hready)
  exact (mul_exp_le_exp_mul_exp S.costConstant_positive
    (hfloor i z.re hstart.le hready)).trans
      (S.double_exponential i sign q z hold hboth.2 hnonzero)

/-- Uniform escape: `U/x → ∞` and `U/e^u → ∞` on supported sources.
Source: 03-separation.tex:549–550, proof 760–795. -/
theorem exists_source_escape (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (far : CoupledFarThreshold G) :
    ∀ L : ℝ, 0 < L → ∃ H : CoupledFarThreshold G,
      (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign q z, z ∈ coupledDomain (B.narrowing i).geometry sign p →
        (0 < p.val → (A.test i).geometry.commonStart + 1 ≤ z.re) →
        H.threshold.Ready (A.test i).path z.re →
        ((G.packet i sign).source q).value z ≠ 0 →
        L * B.x i z ≤ ((G.packet i sign).source q).cost z ∧
          L * Real.exp z.re ≤ ((G.packet i sign).source q).cost z := by
  intro L hL
  obtain ⟨H₁, h₁, hx⟩ := exists_source_escape_barrier G Q S B growth far L hL
  obtain ⟨H₂, h₂, hexp⟩ := exists_source_escape_exponential G S B far L hL
  refine ⟨combineCoupledFarThreshold H₁ H₂,
    fun i u h => h₁ i u (combineCoupledFarThreshold_ready h).1, ?_⟩
  intro i sign q z hz hmargin hready hnonzero
  have hboth := combineCoupledFarThreshold_ready hready
  exact ⟨hx i sign q z hz hmargin hboth.1 hnonzero, hexp i sign q z hz hboth.2 hnonzero⟩

end Hilbert16.Separation

namespace Hilbert16.Blueprint.Packages

open Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Every supported source is compared with the positive proxy barrier in
both slope regimes, with uniform escape at infinity. -/
theorem separation_source_ratios_proof (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B) :
    Nonempty (CoupledSourceRatios G B) := by
  obtain ⟨far, hready, comparison, hcomparison, hfringe, hcentral⟩ :=
    exists_proxy_target_comparisons G Q S B growth
  exact ⟨{
    far := far
    proxy_ready := hready
    comparison := comparison
    comparison_positive := hcomparison
    fringe_comparison := hfringe
    central_comparison := hcentral
    bounded_slope := fun ρ M hρ hM => by
      obtain ⟨c, hc, H, hH, h⟩ := exists_bounded_slope_source_ratio G Q S B growth far ρ M hρ hM
      exact ⟨c, hc, H, hH, h⟩
    bounded_central_slope := fun ρ low high hρ hlow hlh => by
      obtain ⟨c, hc, H, hH, h⟩ :=
        exists_bounded_central_slope_source_ratio G Q S B growth far ρ low high hρ hlow hlh
      exact ⟨c, hc, H, hH, h⟩
    large_slope := fun ρ hρ => by
      obtain ⟨M, c, hM, hc, H, hH, h⟩ := exists_large_slope_source_ratio G Q S B growth far ρ hρ
      exact ⟨M, c, hM, hc, H, hH, h⟩
    escape := fun L hL => by
      obtain ⟨H, hH, h⟩ := exists_source_escape G Q S B growth far L hL
      exact ⟨H, hH, h⟩ }⟩

end Hilbert16.Blueprint.Packages

#print axioms Hilbert16.Blueprint.Packages.separation_source_ratios_proof
