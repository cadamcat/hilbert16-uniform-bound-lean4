import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.BandComparisons
/-!
# An upper bound for an adjacent scale

The exponentially small background difference is paid by the same
join cost as the later real phase.
Source: 03-separation.tex:270–294,1065–1116,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A small difference of adjacent scales preserves the small upper
real-part bound when the join cost is sufficiently large. -/
theorem leaf_adjacent_scale_upper {z w : ℂ} {η δ J K c : ℝ}
    (hδ : 0 < δ) (hδeta : δ ≤ η) (hJ : 0 ≤ J) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hlarge : K / δ ≤ J) (hbase : |z.re| ≤ δ * J)
    (hdiff : ‖z - w‖ ≤ K * Real.exp (-c * J)) : w.re ≤ 2 * η * J := by
  have hsmall : K * Real.exp (-c * J) ≤ δ * J := by
    calc
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (by nlinarith)) hK
      _ = K := mul_one _
      _ ≤ δ * J := by
        have h := (div_le_iff₀ hδ).mp hlarge
        nlinarith
  have hre : (w - z).re ≤ ‖w - z‖ :=
    (le_abs_self _).trans (Complex.abs_re_le_norm _)
  rw [norm_sub_rev] at hre
  have hb : z.re ≤ δ * J := (le_abs_self _).trans hbase
  have hd := hdiff.trans hsmall
  have hη := mul_le_mul_of_nonneg_right hδeta hJ
  simp only [Complex.sub_re] at hre
  linarith

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
