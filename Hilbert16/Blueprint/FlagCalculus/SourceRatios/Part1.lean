import Hilbert16.Blueprint.CoupledPackets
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
import Hilbert16.PackageProofs.SourceRatios.PrecedingTargets
import Hilbert16.PackageProofs.SourceRatios.ScalarThresholds
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
import Hilbert16.PackageProofs.SourceRatios.Targets

/-!
# `Hilbert16.Blueprint.FlagCalculus.SourceRatios`, part 1

Lines 28–159 of `Hilbert16.Blueprint.FlagCalculus.SourceRatios`, split so that the modules of the development form an acyclic import graph.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

def previousLevel (p : Fin m) (hp : 0 < p.val) : Fin m := ⟨p.val - 1, by omega⟩

def precedingGap (P : FreePath F) (p : Fin m) (hp : 0 < p.val) (u : ℝ) : ℝ :=
  P.referenceLog (previousLevel p hp) u - P.referenceLog p u

def precedingGapSpeed (P : FreePath F) (p : Fin m) (hp : 0 < p.val) (u : ℝ) : ℝ :=
  P.rate (previousLevel p hp) u - P.rate p u

def precedingSlope (P : FreePath F) (p : Fin m) (hp : 0 < p.val) (u : ℝ) : ℝ :=
  precedingGapSpeed P p hp u / P.rate p u

/-- The outer determination is used beyond the old selected entering join.
A more vertical collar is a subset of this preceding fringe.
Source: 03-separation.tex:529–534,901–907. -/
def precedingFringeTargets (B : CoupledProxyFamily G) (i : ι) (sign : Bool)
    (hp : 0 < p.val) : Set ℂ :=
  {z ∈ coupledDomain (B.narrowing i).geometry sign p |
    z ∈ ((A.test i).geometry.room sign (previousLevel p hp)).fringe ∧
    ((A.test i).geometry.room sign (previousLevel p hp)).good z.re +
      ((A.test i).geometry.room sign (previousLevel p hp)).collarWidth z.re < signedHeight sign z}

/-- Central targets stay a fixed angular distance from the outer side. -/
def centralCoupledTargets (B : CoupledProxyFamily G) (i : ι) : Set ℂ :=
  {z ∈ B.domain i | |(B.logarithm i p z).im| ≤ Real.pi / 4}

/-- The uniform source-ratio conclusions include their target comparisons and
uniform escape at infinity. Readiness is imposed on the target. Every
supported source above its fixed barrier fraction satisfies the ratio,
without a separate source-point threshold. No later weight occurs in these
choices. Source: 03-separation.tex:522–557,713–760,1335–1407. -/
structure CoupledSourceRatios (G : CoupledFamily A E p ell) (B : CoupledProxyFamily G) where
  far : CoupledFarThreshold G
  proxy_ready : ∀ i u, far.threshold.Ready (A.test i).path u →
    B.far.threshold.Ready (A.test i).path u
  comparison : ℝ
  comparison_positive : 0 < comparison
  fringe_comparison : ∀ i sign (hp : 0 < p.val) a,
    a ∈ precedingFringeTargets B i sign hp → far.threshold.Ready (A.test i).path a.re →
    let r := precedingSlope (A.test i).path p hp a.re
    let expected := (A.test i).path.scale p a.re * r / (1 + r)
    expected / comparison ≤ B.x i a ∧ B.x i a ≤ comparison * expected ∧
      (B.scale i p a).re / comparison ≤ B.x i a ∧ B.x i a ≤ comparison * (B.scale i p a).re
  central_comparison : ∀ i a, a ∈ centralCoupledTargets B i →
    far.threshold.Ready (A.test i).path a.re →
    (A.test i).path.scale p a.re / comparison ≤ B.x i a ∧
      B.x i a ≤ comparison * (A.test i).path.scale p a.re
  bounded_slope : ∀ ρ M : ℝ, 0 < ρ → 0 < M →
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
              ((G.packet i sourceSign).source q).cost z
  bounded_central_slope : ∀ ρ low high : ℝ, 0 < ρ → 0 < low → low ≤ high →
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
              ((G.packet i sourceSign).source q).cost z
  large_slope : ∀ ρ : ℝ, 0 < ρ → ∃ M c : ℝ, 0 < M ∧ 0 < c ∧
    ∃ H : CoupledFarThreshold G,
      (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
      ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
        H.threshold.Ready (A.test i).path a.re →
        M ≤ precedingSlope (A.test i).path p hp a.re →
        ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
          (A.test i).geometry.commonStart + 1 ≤ z.re →
          ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
          Real.exp (c * precedingGap (A.test i).path p hp a.re) * B.x i z ≤
            ((G.packet i sourceSign).source q).cost z
  escape : ∀ L : ℝ, 0 < L → ∃ H : CoupledFarThreshold G,
    (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
    ∀ i sign q z, z ∈ coupledDomain (B.narrowing i).geometry sign p →
      (0 < p.val → (A.test i).geometry.commonStart + 1 ≤ z.re) →
      H.threshold.Ready (A.test i).path z.re →
      ((G.packet i sign).source q).value z ≠ 0 →
      L * B.x i z ≤ ((G.packet i sign).source q).cost z ∧
        L * Real.exp z.re ≤ ((G.packet i sign).source q).cost z

namespace Packages

/-- Compare every supported source with a positive proxy barrier, preserving
both bounded-slope and large-slope target regimes and a common integrable
cost envelope. Source: 03-separation.tex:522–795,1376–1379. -/
theorem separation_source_ratios (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B) :
    Nonempty (CoupledSourceRatios G B) := by
  obtain ⟨far, hfar, comparison, hcomparison, hfringe, hcentral⟩ :=
    Hilbert16.PackageProofs.SourceRatios.exists_proxy_target_comparisons G Q S B growth
  refine ⟨{ far := far
            proxy_ready := hfar
            comparison := comparison
            comparison_positive := hcomparison
            fringe_comparison := hfringe
            central_comparison := hcentral
            bounded_slope :=
              Hilbert16.PackageProofs.SourceRatios.exists_bounded_slope_source_ratio_of_mechanisms
                G Q S B growth far
            bounded_central_slope :=
              Hilbert16.PackageProofs.SourceRatios.exists_bounded_central_slope_source_ratio_of_mechanisms
                G Q S B growth far
            large_slope :=
              Hilbert16.PackageProofs.SourceRatios.exists_large_slope_source_ratio_of_mechanisms
                G Q S B growth far
            escape := ?_ }⟩
  intro L hL
  obtain ⟨Hb, _, hb⟩ :=
    Hilbert16.PackageProofs.SourceRatios.exists_supportedSource_escape_barrier G Q B hL
  obtain ⟨He, _, he⟩ :=
    Hilbert16.PackageProofs.SourceRatios.exists_source_escape_exponential G S B far L hL
  let H := Hilbert16.PackageProofs.SourceRatios.combineCoupledFarThreshold far
    (Hilbert16.PackageProofs.SourceRatios.combineCoupledFarThreshold Hb He)
  refine ⟨H, fun i u h =>
    (Hilbert16.PackageProofs.SourceRatios.combineCoupledFarThreshold_ready h).1, ?_⟩
  intro i sign q z hz hmargin hready hnz
  have hrest := Hilbert16.PackageProofs.SourceRatios.combineCoupledFarThreshold_ready
    (Hilbert16.PackageProofs.SourceRatios.combineCoupledFarThreshold_ready hready).2
  exact ⟨hb i sign q z hz hmargin hrest.1 hnz, he i sign q z hz hrest.2 hnz⟩
