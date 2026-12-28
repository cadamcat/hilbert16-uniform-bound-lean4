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
/-!
# Paying the full weighted source supremum

The original proxy domain makes every active source cost positive. Sources
above a fixed fraction of the target height pay the weight, while the
remaining sources contribute at most that fraction of the weighted target.
Source: 03-separation.tex:510–521,921–950.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Source positivity uses the source's own domain readiness. -/
theorem probe_active_source_cost_positive (B : CoupledProxyFamily G) (i : ι)
    (sign : Bool) (q : Fin (G.packet i sign).sourceCount) {z : ℂ}
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p)
    (hactive : ((G.packet i sign).source q).value z ≠ 0) :
    0 < ((G.packet i sign).source q).cost z := by
  exact ((G.packet i sign).source q).cost_positive z
    ((G.packet i sign).source_in_band q hactive)
    (B.far.packet_ready i z.re (B.ready i z ⟨sign, hz⟩)) hactive

/-- Every source point in the original weighted set is included in the
height comparison; the later target threshold is not imposed on sources. -/
theorem probe_weighted_source_sup_of_paid (B : CoupledProxyFamily G) (i : ι)
    (a : ℂ) (ha : a ∈ B.domain i) (ρ H precision left : ℝ)
    (hρ : 0 < ρ) (hH : 0 < H) (hprecision : 0 < precision)
    (paid : ∀ sign q z, z ∈ coupledDomain (B.narrowing i).geometry sign p →
      left < z.re → ((G.packet i sign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
      H * B.x i z ≤ precision / 2 * ((G.packet i sign).source q).cost z) :
    sSup (weightedSourceHeights B i left H precision) ≤ ρ * H * B.x i a := by
  have hzero : 0 ≤ ρ * H * B.x i a :=
    mul_nonneg (mul_nonneg hρ.le hH.le) (B.positive i a ha).le
  apply csSup_le (show (weightedSourceHeights B i left H precision).Nonempty from ⟨0, Or.inl rfl⟩)
  intro v hv
  rcases hv with hv | ⟨sign, q, z, hz, hleft, hactive, rfl⟩
  · exact (Set.mem_singleton_iff.mp hv).symm ▸ hzero
  · by_cases hlarge : ρ * B.x i a ≤ B.x i z
    · exact (sub_nonpos.mpr (paid sign q z hz hleft hactive hlarge)).trans hzero
    · have hcost : 0 ≤ precision / 2 * ((G.packet i sign).source q).cost z :=
        mul_nonneg (by linarith) (probe_active_source_cost_positive B i sign q hz hactive).le
      calc
        _ ≤ H * B.x i z := sub_le_self _ hcost
        _ ≤ H * (ρ * B.x i a) :=
          mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hlarge)) hH.le
        _ = _ := by ring

/-- A cost-to-height ratio pays every weight up to half the precision
times that ratio, with the spare half-cost retained. -/
theorem probe_weighted_source_sup_of_ratio (B : CoupledProxyFamily G) (i : ι)
    (a : ℂ) (ha : a ∈ B.domain i) (ρ factor H precision left : ℝ)
    (hρ : 0 < ρ) (hH : 0 < H) (hprecision : 0 < precision)
    (hweight : H ≤ precision / 2 * factor)
    (ratio : ∀ sign q z, z ∈ coupledDomain (B.narrowing i).geometry sign p →
      left < z.re → ((G.packet i sign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
      factor * B.x i z ≤ ((G.packet i sign).source q).cost z) :
    sSup (weightedSourceHeights B i left H precision) ≤ ρ * H * B.x i a := by
  apply probe_weighted_source_sup_of_paid B i a ha ρ H precision left hρ hH hprecision
  intro sign q z hz hleft hactive hlarge
  have hx : 0 ≤ B.x i z := (mul_nonneg hρ.le (B.positive i a ha).le).trans hlarge
  calc
    H * B.x i z ≤ (precision / 2 * factor) * B.x i z :=
      mul_le_mul_of_nonneg_right hweight hx
    _ = precision / 2 * (factor * B.x i z) := by ring
    _ ≤ precision / 2 * ((G.packet i sign).source q).cost z :=
      mul_le_mul_of_nonneg_left (ratio sign q z hz hleft hactive hlarge) (by linarith)

/-- Once both heights are paid, the actual weighted norm inequality
contains a negative multiple of the target height. -/
theorem probe_weighted_norm_of_heights (B : CoupledProxyFamily G) (i : ι)
    (a : ℂ) (ρ H precision left C₀ D : ℝ) (hH : 0 < H)
    (hleft : sSup (leftProxyHeights B i left) ≤ ρ * B.x i a)
    (hsource : sSup (weightedSourceHeights B i left H precision) ≤ ρ * H * B.x i a)
    (bound : ‖B.value i a‖ ≤ Real.exp (C₀ + D * (B.scale i p a).re +
      max (H * sSup (leftProxyHeights B i left))
        (sSup (weightedSourceHeights B i left H precision)) - H * B.x i a)) :
    ‖B.value i a‖ ≤ Real.exp (C₀ + D * (B.scale i p a).re - (1 - ρ) * H * B.x i a) := by
  apply bound.trans (Real.exp_le_exp.mpr ?_)
  have hleft' : H * sSup (leftProxyHeights B i left) ≤ ρ * H * B.x i a := by
    calc
      _ ≤ H * (ρ * B.x i a) := mul_le_mul_of_nonneg_left hleft hH.le
      _ = _ := by ring
  have hmax := max_le hleft' hsource
  nlinarith

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
