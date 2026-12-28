import Mathlib.Analysis.Complex.TaylorSeries
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallResidueDefs
import Hilbert16.MixedLayers.SmallResidues
/-!
# Convergent Laurent series of a fixed separated residue
-/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem hasSum_laurent_shift (a : ℕ → ℂ) {z F : ℂ} (hz : z ≠ 0) (n : ℕ)
    (h : HasSum (fun s : ℕ => a s * z ^ s) F) :
    HasSum (fun e : ℤ => if 0 ≤ e + (n : ℤ) then a (e + (n : ℤ)).toNat * z ^ e else 0)
      (z⁻¹ ^ n * F) := by
  let g : ℕ → ℤ := fun s => (s : ℤ) - (n : ℤ)
  let f : ℤ → ℂ := fun e => if 0 ≤ e + (n : ℤ) then a (e + (n : ℤ)).toNat * z ^ e else 0
  have hg : Function.Injective g := by
    intro s s' hss
    dsimp [g] at hss
    omega
  change HasSum f _
  refine (hg.hasSum_iff ?_).mp ?_
  · intro e he
    have hneg : ¬ 0 ≤ e + (n : ℤ) := by
      intro hnonneg
      apply he
      refine ⟨(e + (n : ℤ)).toNat, ?_⟩
      dsimp [g]
      rw [Int.toNat_of_nonneg hnonneg]
      omega
    simp [f, hneg]
  · refine (h.mul_left (z⁻¹ ^ n)).congr_fun ?_
    intro s
    simp only [Function.comp_apply, f, g, sub_add_cancel, Nat.cast_nonneg, if_true,
      Int.toNat_natCast]
    rw [zpow_sub₀ hz]
    simp only [zpow_natCast, div_eq_mul_inv, inv_pow]
    ring

theorem retainedCoefficient_hasSum {r : ℕ} (cost : MixedCostList r) (c₀ ν : ℝ)
    (B : ℚ) (l : ℕ) {ρ : ℝ}
    (hroom : Metric.ball (0 : ℂ) ρ ⊆ mixedSmallPoleRoom cost c₀ ν B)
    {z : ℂ} (hz : z ≠ 0) (hzρ : ‖z‖ < ρ) :
    HasSum (fun e : ℤ => mixedSeparatedCoefficient cost c₀ ν B l e * z ^ e)
      (mixedSmallRetainedCoefficient cost c₀ ν B l z) := by
  classical
  let n := (mixedCollisionCluster cost c₀ ν \ mixedSlopeGroup cost c₀ ν B).card
  let M := (mixedSlopeGroup cost c₀ ν B).card - l
  have hcomponent (k : ℕ) :
      HasSum (fun e : ℤ => if 0 ≤ e + (n : ℤ) + k then
          iteratedDeriv (e + (n : ℤ) + k).toNat (mixedSmallResidueComponent cost c₀ ν B l k) 0 /
            ((e + (n : ℤ) + k).toNat.factorial : ℂ) * z ^ e else 0)
        (z⁻¹ ^ (n + k) * mixedSmallResidueComponent cost c₀ ν B l k z) := by
    have hana := (mixedSmallResidueCalculus.component_analytic cost c₀ ν B l k).mono hroom
    have ht := Complex.hasSum_taylorSeries_on_ball (c := (0 : ℂ))
      hana.differentiableOn (show z ∈ Metric.ball (0 : ℂ) ρ by simpa using hzρ)
    have ht' : HasSum (fun s : ℕ =>
        (iteratedDeriv s (mixedSmallResidueComponent cost c₀ ν B l k) 0 / (s.factorial : ℂ)) * z ^ s)
        (mixedSmallResidueComponent cost c₀ ν B l k z) := by
      simpa [div_eq_mul_inv, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using ht
    simpa only [Nat.cast_add, add_assoc] using
      hasSum_laurent_shift (fun s => iteratedDeriv s
        (mixedSmallResidueComponent cost c₀ ν B l k) 0 / (s.factorial : ℂ)) hz (n + k) ht'
  have hs := hasSum_sum (s := Finset.range M) (fun k _ => hcomponent k)
  change HasSum _ (∑ k ∈ Finset.range M,
    z⁻¹ ^ (n + k) * mixedSmallResidueComponent cost c₀ ν B l k z)
  refine hs.congr_fun ?_
  intro e
  rw [← mixedSmallResidueCalculus.laurent_eq cost c₀ ν B l e]
  unfold mixedSmallLaurentCoefficient
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  split_ifs <;> simp [n]

end Hilbert16.MixedLayers.MixedSepExpansion
