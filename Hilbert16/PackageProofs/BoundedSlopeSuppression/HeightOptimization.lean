import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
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
import Hilbert16.PackageProofs.WeightedMaximum.FinalBounds
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutMaximum
import Hilbert16.PackageProofs.WeightedMaximum.SourceHeights
/-!
The source-cost ratio pays for the weighted source-height supremum above
a fixed fraction of the target barrier. Below that fraction, positivity of
the cost suffices. The resulting weighted inequality isolates the negative
target term used in both slope regimes in §3, lines 909–957 and 1401–1407.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.PackageProofs.BoundedSlopeSuppression

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A source-cost coefficient above a target fraction bounds the actual
source-height supremum at every fixed left column. -/
theorem weightedSourceHeights_le_target_fraction (B : CoupledProxyFamily G)
    {i : ι} {a : ℂ} {left H c ρ K : ℝ}
    (hH : 0 < H) (hc : 0 < c) (hρ : 0 ≤ ρ) (ha : a ∈ B.domain i)
    (hweight : H ≤ c / 2 * K)
    (hratio : ∀ sign q z, z ∈ coupledDomain (B.narrowing i).geometry sign p →
      left < z.re → ((G.packet i sign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
      K * B.x i z ≤ ((G.packet i sign).source q).cost z) :
    sSup (weightedSourceHeights B i left H c) ≤ ρ * H * B.x i a := by
  have htarget : 0 ≤ ρ * H * B.x i a :=
    mul_nonneg (mul_nonneg hρ hH.le) (B.positive i a ha).le
  refine csSup_le (s := weightedSourceHeights B i left H c)
    ⟨0, Or.inl (mem_singleton 0)⟩ ?_
  rintro v (hv | hv)
  · simpa only [mem_singleton_iff.mp hv] using htarget
  · obtain ⟨sign, q, z, hz, hleft, hactive, rfl⟩ := hv
    have hcost := Hilbert16.PackageProofs.WeightedMaximum.proxy_source_cost_positive B hz hactive
    by_cases hhigh : ρ * B.x i a ≤ B.x i z
    · have hsource := hratio sign q z hz hleft hactive hhigh
      have hscaled := mul_le_mul_of_nonneg_left hsource (show 0 ≤ c / 2 by positivity)
      have hpaid : H * B.x i z ≤ (c / 2 * K) * B.x i z :=
        mul_le_mul_of_nonneg_right hweight (B.positive i z ⟨sign, hz⟩).le
      calc
        _ ≤ 0 := sub_nonpos.mpr (hpaid.trans (by simpa only [mul_assoc] using hscaled))
        _ ≤ _ := htarget
    · calc
        _ ≤ H * B.x i z := sub_le_self _ (mul_nonneg (by positivity) hcost.le)
        _ ≤ H * (ρ * B.x i a) :=
          mul_le_mul_of_nonneg_left (le_of_not_ge hhigh) hH.le
        _ = _ := by ring

/-- Small left and source heights expose the negative target term in the
actual weighted norm estimate. -/
theorem norm_value_le_of_fractional_heights (B : CoupledProxyFamily G)
    {growth : CoupledProxyGrowth G B} {L : CoupledLeftColumns G B growth}
    (weighted : WeightedCoupledEstimate G B L) {i : ι} {a : ℂ} {H ρ : ℝ}
    (hH : 0 < H) (ha : a ∈ B.domain i) (hleft : L.column i < a.re)
    (hleftheight : sSup (leftProxyHeights B i (L.column i)) ≤ ρ * B.x i a)
    (hsourceheight : sSup (weightedSourceHeights B i (L.column i) H weighted.precision) ≤
      ρ * H * B.x i a) :
    ‖B.value i a‖ ≤ Real.exp (weighted.additiveConstant +
      weighted.growthCoefficient * (B.scale i p a).re - (1 - ρ) * H * B.x i a) := by
  have hleftweighted : H * sSup (leftProxyHeights B i (L.column i)) ≤
      ρ * H * B.x i a := by
    calc
      _ ≤ H * (ρ * B.x i a) := mul_le_mul_of_nonneg_left hleftheight hH.le
      _ = _ := by ring
  refine (weighted.bound i H hH a ha hleft).trans (Real.exp_le_exp.mpr ?_)
  have hmax := max_le hleftweighted hsourceheight
  nlinarith only [hmax]

/-- A source-cost comparison and a small left height give the pointwise
suppression estimate on the original fixed column. -/
theorem norm_value_le_of_source_ratio (B : CoupledProxyFamily G)
    {growth : CoupledProxyGrowth G B} {L : CoupledLeftColumns G B growth}
    (weighted : WeightedCoupledEstimate G B L) {i : ι} {a : ℂ} {H ρ K : ℝ}
    (hH : 0 < H) (hρ : 0 ≤ ρ) (ha : a ∈ B.domain i)
    (hleft : L.column i < a.re)
    (hleftheight : sSup (leftProxyHeights B i (L.column i)) ≤ ρ * B.x i a)
    (hweight : H ≤ weighted.precision / 2 * K)
    (hratio : ∀ sign q z, z ∈ coupledDomain (B.narrowing i).geometry sign p →
      L.column i < z.re → ((G.packet i sign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
      K * B.x i z ≤ ((G.packet i sign).source q).cost z) :
    ‖B.value i a‖ ≤ Real.exp (weighted.additiveConstant +
      weighted.growthCoefficient * (B.scale i p a).re - (1 - ρ) * H * B.x i a) := by
  exact norm_value_le_of_fractional_heights B weighted hH ha hleft hleftheight
    (weightedSourceHeights_le_target_fraction B hH weighted.precision_positive hρ ha
      hweight hratio)

end Hilbert16.PackageProofs.BoundedSlopeSuppression

