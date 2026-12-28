import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
/-! # Summable majorants for a Laurent series with bounded negative support -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

def laurentMajorant (c : ℕ) (ρ r : ℝ) (e : ℤ) : ℝ :=
  if -(c : ℤ) ≤ e then r ^ e / ρ ^ e.toNat else 0

theorem laurentMajorant_nonneg (c : ℕ) {ρ r : ℝ} (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (e : ℤ) :
    0 ≤ laurentMajorant c ρ r e := by
  unfold laurentMajorant
  split_ifs <;> positivity

theorem laurentMajorant_summable (c : ℕ) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hrρ : r < ρ) : Summable (laurentMajorant c ρ r) := by
  have hpos : Summable (fun n : ℕ => laurentMajorant c ρ r (n : ℤ)) := by
    have hgeom := summable_geometric_of_lt_one (div_nonneg hr.le hρ.le)
      ((div_lt_one hρ).mpr hrρ)
    convert hgeom using 1
    funext n
    simp [laurentMajorant, zpow_natCast, div_pow]
  have hneg : Summable (fun n : ℕ => laurentMajorant c ρ r (-(n : ℤ))) := by
    apply summable_of_hasFiniteSupport
    apply (Set.finite_Iic c).subset
    intro n hn
    by_contra hn'
    have hnlt : c < n := lt_of_not_ge hn'
    have hz : laurentMajorant c ρ r (-(n : ℤ)) = 0 := by
      simp [laurentMajorant, show ¬-(c : ℤ) ≤ -(n : ℤ) by omega]
    exact hn hz
  exact hpos.of_nat_of_neg hneg

end Hilbert16.MixedLayers.MixedSepExpansion
