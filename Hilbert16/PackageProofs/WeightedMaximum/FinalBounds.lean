import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.WeightedMaximum.RealBound
import Hilbert16.PackageProofs.WeightedMaximum.SourceHeights
import Hilbert16.PackageProofs.WeightedMaximum.WeightedDefect
/-!
# Final logarithmic bounds and root vanishing

The common correction loss becomes one additive logarithmic constant.
At the root no source mechanism is possible. Arbitrary positive weights
then force vanishing beyond the fixed left height.
Source: 03-separation.tex:823–853,888–899,1396–1407.
-/

noncomputable section

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.PackageProofs.WeightedMaximum

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Both permitted source mechanisms require an earlier node. Hence a
coupling at the root has an empty actual source list. -/
theorem coupled_sourceCount_eq_zero_of_root (G : CoupledFamily A E p ell)
    (hp : p.val = 0) (i : ι) (sign : Bool) : (G.packet i sign).sourceCount = 0 := by
  by_contra hn
  let q : Fin (G.packet i sign).sourceCount := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hj : ((G.packet i sign).sourceBand q).val ≤ p.val :=
    (G.packet i sign).sourceBand_le q
  cases ((G.packet i sign).source q).mechanism with
  | cutoff rule node earlier dependent child_later cosineNode later =>
    have hnode : node.val < ((G.packet i sign).sourceBand q).val := earlier
    omega
  | join node earlier =>
    have hnode : node.val < ((G.packet i sign).sourceBand q).val := earlier
    omega

/-- With no root source, only the inserted zero contributes to the
weighted source-height supremum. -/
theorem sourceHeightSet_eq_singleton_of_root (B : CoupledProxyFamily G)
    (hp : p.val = 0) (i : ι) (left H c : ℝ) :
    sourceHeightSet B i left H c = {0} := by
  ext v
  constructor
  · rintro (hv | ⟨sign, q, _⟩)
    · exact hv
    · have hq := q.isLt
      have hcount := coupled_sourceCount_eq_zero_of_root G hp i sign
      omega
  · exact Or.inl

/-- Arbitrarily large positive weights force vanishing strictly beyond
the left height. The additive and scale constants are fixed first. -/
theorem eq_zero_of_all_positive_weight_bounds {value : ℂ} {a x left : ℝ}
    (hgap : left < x)
    (hbound : ∀ H : ℝ, 0 < H → ‖value‖ ≤ Real.exp (a + H * left - H * x)) :
    value = 0 := by
  by_contra hne
  have hn : 0 < ‖value‖ := norm_pos_iff.mpr hne
  let c := a - Real.log ‖value‖
  let H := (|c| + 1) / (x - left)
  have hH : 0 < H := div_pos (by positivity) (sub_pos.mpr hgap)
  have hlog := Real.log_le_log hn (hbound H hH)
  rw [Real.log_exp] at hlog
  have hprod : H * (x - left) = |c| + 1 :=
    div_mul_cancel₀ _ (sub_pos.mpr hgap).ne'
  have habs := le_abs_self c
  dsimp only [c] at hprod habs
  nlinarith

/-- Absorb the boundary and twice the correction into one common
additive logarithmic constant. -/
theorem exp_add_twice_mul_exp_le (K a b : ℝ) (hK : 0 ≤ K) :
    Real.exp a + 2 * (K * Real.exp b) ≤
      Real.exp (Real.log (1 + 2 * K) + max a b) := by
  rw [Real.exp_add, Real.exp_log (by linarith : 0 < 1 + 2 * K)]
  calc
    _ ≤ Real.exp (max a b) + 2 * (K * Real.exp (max a b)) :=
      add_le_add (Real.exp_le_exp.mpr (le_max_left _ _))
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_max_right _ _)) hK)
          (by norm_num))
    _ = _ := by ring

/-- Dividing the exact weighted norm restores the original value with
one common additive logarithmic constant. -/
theorem norm_proxy_value_le_of_weighted_bound (B : CoupledProxyFamily G)
    (i : ι) (H D K height sourceHeight : ℝ) (hK : 0 ≤ K) {z : ℂ}
    (hbound : ‖weightedValue B i H D z‖ ≤
      Real.exp (H * height) + 2 * (K * Real.exp sourceHeight)) :
    ‖B.value i z‖ ≤ Real.exp (Real.log (1 + 2 * K) + D * (B.scale i p z).re +
      max (H * height) sourceHeight - H * B.x i z) := by
  have h := hbound.trans (exp_add_twice_mul_exp_le K (H * height) sourceHeight hK)
  rw [norm_weightedValue] at h
  let t := H * B.x i z - D * (B.scale i p z).re
  calc
    ‖B.value i z‖ = (‖B.value i z‖ * Real.exp t) * Real.exp (-t) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ Real.exp (Real.log (1 + 2 * K) + max (H * height) sourceHeight) * Real.exp (-t) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; dsimp only [t]; congr 1; ring

end Hilbert16.PackageProofs.WeightedMaximum
