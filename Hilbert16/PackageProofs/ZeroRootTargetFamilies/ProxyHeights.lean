import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.HolomorphicProxies.Top.PolylogThresholds
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
import Hilbert16.PackageProofs.WeightedMaximum.FinalBounds
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutMaximum
/-!
# Whole left-column heights at central anchors

Source: 03-separation.tex:807–848,888–898.
-/

noncomputable section

namespace Hilbert16.PackageProofs.ZeroRootTargetFamilies

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/- Proof sketch. `hdom := B.full_forward i helig col hcol` puts the real
point `(col : ℂ)` in `B.domain i`. Nonempty: the witness
`⟨B.x i col, col, subset_closure hdom, by simp, rfl⟩`. Bounded above by
`B.comparison * (A.test i).path.scale p col`: for `z ∈ closure (B.domain i)`
with `z.re = col`, `B.barrier_bound i z hz` bounds `B.x i z` (unfold
`CoupledProxyFamily.x`, `CoupledProxyFamily.barrier`), then rewrite `z.re`.
Nonnegative: `le_csSup bdd ⟨col, ...⟩` and `(B.positive i col hdom).le`. -/
/-- Left heights at a column of an eligible backstep window, from one unit
past its start, are bounded, nonempty and have nonnegative supremum.
Source: 03-separation.tex:807–848,888–898. -/
theorem proxy_heights
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    (B : CoupledProxyFamily G) (i : ι)
    (helig : (A.test i).BackstepEligible B.far.threshold)
    (col : ℝ) (hcol : (A.test i).workingAnchor - R.backstep + 1 ≤ col)
    (hmargin : 0 < p.val → (A.test i).geometry.commonStart + 1 ≤ col) :
    BddAbove (leftProxyHeights B i col) ∧
      (leftProxyHeights B i col).Nonempty ∧
      0 ≤ sSup (leftProxyHeights B i col) := by
  have hdom : (col : ℂ) ∈ B.domain i := B.full_forward_of_eligible i helig col hcol hmargin
  have hbdd : BddAbove (leftProxyHeights B i col) := by
    refine ⟨B.comparison * (A.test i).path.scale p col, ?_⟩
    rintro x ⟨z, hz, hzre, rfl⟩
    have hbound := B.barrier_bound i z hz
    rwa [hzre] at hbound
  have hwit : B.x i (col : ℂ) ∈ leftProxyHeights B i col :=
    ⟨(col : ℂ), subset_closure hdom, Complex.ofReal_re col, rfl⟩
  refine ⟨hbdd, ⟨B.x i (col : ℂ), hwit⟩, ?_⟩
  exact (B.positive i (col : ℂ) hdom).le.trans (le_csSup hbdd hwit)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

variable {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Column-agnostic fractional proxy height bound at late central anchors:
without requiring a pre-constructed `CoupledLeftColumns` record, any column
`col ≥ (A.test q).workingAnchor - R.backstep + 1` satisfying the factor-four
reference-logarithm inequality has its left-column height supremum bounded by
`ρ * B.x q ((A.test q).workingAnchor)` on a uniform tail `∀ᶠ q in atTop`. -/
theorem eventually_column_height_fraction
    {A : ControlledPacketTests F b R ℕ} {E : ∀ q, PacketEvaluation C (A.test q)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    (B : CoupledProxyFamily G) (ratios : CoupledSourceRatios G B)
    (forward : A.UniformForwardThresholds)
    (central : ∀ᶠ q : ℕ in atTop,
      (((A.test q).workingAnchor : ℝ) : ℂ) ∈ centralCoupledTargets B q)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ q : ℕ in atTop,
      0 < B.x q (((A.test q).workingAnchor : ℝ) : ℂ) ∧
      ((A.test q).BackstepEligible B.far.threshold →
        ∀ col : ℝ,
          (A.test q).workingAnchor - R.backstep + 1 ≤ col →
          (0 < p.val → (A.test q).geometry.commonStart + 1 ≤ col) →
          4 * (A.test q).path.referenceLog p col ≤
            (A.test q).path.referenceLog p (A.test q).workingAnchor →
          sSup (leftProxyHeights B q col) ≤
            ρ * B.x q (((A.test q).workingAnchor : ℝ) : ℂ)) := by
  let c := ρ / (B.comparison * ratios.comparison)
  have hc : 0 < c := div_pos hρ (mul_pos B.comparison_positive ratios.comparison_positive)
  obtain ⟨T, hT1, hT⟩ :=
    Hilbert16.PackageProofs.HolomorphicProxies.exists_exp_half_le_scaled_exp_div_of_polylog 1 c 0 zero_lt_one hc
  let far := Hilbert16.PackageProofs.HolomorphicProxies.enlargeCoupledFarThreshold ratios.far T
  have hready : ∀ᶠ q : ℕ in atTop,
      far.threshold.Ready (A.test q).path (A.test q).workingAnchor := by
    filter_upwards [eventually_atTop.mpr (forward far.threshold far.expressions 0
      (by linarith [R.backstep_nonnegative]))] with q hq
    exact hq (A.test q).workingAnchor (by linarith)
  filter_upwards [central, hready] with q hcent hread
  let a : ℂ := (((A.test q).workingAnchor : ℝ) : ℂ)
  refine ⟨B.positive q a hcent.1, fun helig col hback hmargin href4 => ?_⟩
  have hdom : (col : ℂ) ∈ B.domain q := B.full_forward_of_eligible q helig col hback hmargin
  have hne : (leftProxyHeights B q col).Nonempty :=
    ⟨B.x q (col : ℂ), (col : ℂ), subset_closure hdom, by simp, rfl⟩
  have hsup_scale : sSup (leftProxyHeights B q col) ≤
      B.comparison * (A.test q).path.scale p col := by
    refine csSup_le hne ?_
    rintro v ⟨z, hz, hre, rfl⟩
    have hb := B.barrier_bound q z hz
    rwa [hre] at hb
  have hquarter : sSup (leftProxyHeights B q col) ≤
      B.comparison * Real.exp ((A.test q).path.referenceLog p (A.test q).workingAnchor / 4) := by
    refine hsup_scale.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) B.comparison_positive.le)
    linarith
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
  have hfT := Hilbert16.PackageProofs.HolomorphicProxies.raiseComparisonThreshold_level hread he
  rw [hexpr] at hfT
  change T ≤ (A.test q).path.referenceLog p (A.test q).workingAnchor at hfT
  let f := (A.test q).path.referenceLog p (A.test q).workingAnchor
  have hf1 : 1 ≤ f := hT1.trans hfT
  have hexp : Real.exp (f / 4) ≤ c * Real.exp f := by
    calc
      _ ≤ Real.exp (f / 2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := by
        simpa only [mul_one, pow_zero, div_one] using
          (hT f 1 hfT zero_lt_one (by simpa using hf1))
  have hcomparison := (ratios.central_comparison q a hcent
    (Hilbert16.PackageProofs.HolomorphicProxies.raiseComparisonThreshold_ready_base hread)).1
  have hcomparison' :
      (A.test q).path.scale p (A.test q).workingAnchor / ratios.comparison ≤ B.x q a := by
    simpa only [a, Complex.ofReal_re] using hcomparison
  calc
    sSup (leftProxyHeights B q col) ≤ B.comparison * Real.exp (f / 4) := hquarter
    _ ≤ B.comparison * (c * Real.exp f) :=
      mul_le_mul_of_nonneg_left hexp B.comparison_positive.le
    _ = ρ * ((A.test q).path.scale p (A.test q).workingAnchor / ratios.comparison) := by
      dsimp only [c, f, FreePath.scale]
      field_simp [ne_of_gt B.comparison_positive, ne_of_gt ratios.comparison_positive]
    _ ≤ ρ * B.x q a := mul_le_mul_of_nonneg_left hcomparison' hρ.le


end Hilbert16.PackageProofs.ZeroRootTargetFamilies
