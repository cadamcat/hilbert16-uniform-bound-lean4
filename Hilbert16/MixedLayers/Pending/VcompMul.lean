import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.VcompTrunc
/-!
# State substitution: vcomp_mul
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open MvPowerSeries.WithPiTopology
open scoped MvPowerSeries.WithPiTopology

variable {n : ℕ}

private theorem vcomp_eq_eval₂ [UniformSpace ℂ] [DiscreteTopology ℂ] [DiscreteUniformity ℂ]
    {φ : FastSeries n}
    (hφ : MvPowerSeries.constantCoeff φ = 0) (f : StateSeries n) :
    vcomp f φ = PowerSeries.eval₂ (RingHom.id (FastSeries n)) φ f := by
  classical
  apply MvPowerSeries.ext
  intro d
  let D := additiveFastDegree (⇑d)
  change
    (∑ m ∈ Finset.range (D + 1),
      MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)) =
      MvPowerSeries.coeff d (PowerSeries.eval₂ (RingHom.id (FastSeries n)) φ f)
  have hφeval : PowerSeries.HasEval φ := by
    change IsTopologicallyNilpotent φ
    apply MvPowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_isNilpotent
    rw [hφ]
    exact IsNilpotent.zero
  have hs := PowerSeries.hasSum_eval₂ (φ := RingHom.id (FastSeries n)) (a := φ)
    continuous_id hφeval f
  have hs' := hs.map (MvPowerSeries.coeff d)
    (MvPowerSeries.WithPiTopology.continuous_coeff (R := ℂ) d)
  have hzero (m : ℕ) (hm : m ∉ Finset.range (D + 1)) :
      MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m) = 0 := by
    have hmD : D < m := by
      simp only [Finset.mem_range, not_lt] at hm
      omega
    have hdeg : Finsupp.degree d = D := by
      simp [D, additiveFastDegree, Finsupp.degree_eq_sum]
    have hp : (m : ℕ∞) ≤ (φ ^ m).order :=
      MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero m hφ
    have hmul : (φ ^ m).order ≤ (PowerSeries.coeff m f * φ ^ m).order := by
      calc
        (φ ^ m).order = 0 + (φ ^ m).order := by simp
        _ ≤ (PowerSeries.coeff m f).order + (φ ^ m).order := by
          exact add_le_add
            (show (0 : ℕ∞) ≤ (PowerSeries.coeff m f).order from bot_le) le_rfl
        _ ≤ (PowerSeries.coeff m f * φ ^ m).order := MvPowerSeries.le_order_mul
    apply MvPowerSeries.coeff_of_lt_order
    rw [hdeg]
    exact lt_of_lt_of_le (show (D : ℕ∞) < m by exact_mod_cast hmD) (le_trans hp hmul)
  rw [← hs'.tsum_eq]
  exact (tsum_eq_sum (s := Finset.range (D + 1)) hzero).symm

/- Proof sketch. At each fast index, the definition of `vcomp` is the finite truncation of the evaluation sum for `PowerSeries.eval₂ (RingHom.id) φ`. Zero constant coefficient makes `φ` topologically nilpotent in the discrete-coefficient topology, so this evaluation is a ring hom. The order bound `m ≤ order (φ ^ m)` makes every term above the fast degree vanish at that coefficient, identifying `vcomp` with evaluation. -/
theorem vcomp_mul {φ : FastSeries n} (hφ : MvPowerSeries.constantCoeff φ = 0) (f g : StateSeries n) :
    vcomp (f * g) φ = vcomp f φ * vcomp g φ := by
  letI : UniformSpace ℂ := ⊥
  letI : DiscreteTopology ℂ := ⟨rfl⟩
  letI : DiscreteUniformity ℂ := ⟨rfl⟩
  rw [vcomp_eq_eval₂ hφ (f * g), vcomp_eq_eval₂ hφ f, vcomp_eq_eval₂ hφ g]
  rw [← PowerSeries.coe_eval₂Hom (φ := RingHom.id (FastSeries n)) (a := φ)
    continuous_id (by
      change IsTopologicallyNilpotent φ
      apply MvPowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_isNilpotent
      rw [hφ]
      exact IsNilpotent.zero)]
  exact map_mul _ f g

end Hilbert16.MixedLayers
