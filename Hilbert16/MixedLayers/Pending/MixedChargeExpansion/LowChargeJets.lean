import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ChargeJetCalculus
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ClusterAnalytic
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.FunctionJetLinear
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.FunctionJets
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.LowCharges
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.Nonpositive
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.SeparatedEstimate
/-! # Word jets of the finite low-charge sum -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def lowChargeSum {S : MixedSpec} (R : MixedComplexRecipe S) (c₀ N : ℝ)
    (z : (ℂ × ℂ) × MixedCoefficientPoint S) : ℂ :=
  ∑ᶠ ν ∈ {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N}, mixedChargeFunction R c₀ ν z

theorem lowChargeSum_eq_sum {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (R : MixedComplexRecipe S) (N : ℝ) (z : (ℂ × ℂ) × MixedCoefficientPoint S) :
    lowChargeSum R c₀ N z = ∑ ν ∈ (low_charge_finite hc₀ hrates N).toFinset, mixedChargeFunction R c₀ ν z := by
  unfold lowChargeSum
  rw [finsum_mem_eq_finite_toFinset_sum _ (low_charge_finite hc₀ hrates N)]

theorem chargeJetDomain_mono {S : MixedSpec} (G : MixedTreeCoefficients S) (c₀ : ℝ)
    {Hb t τ : ℝ} (hHb : 0 < Hb) (ht : 0 < t) (htτ : t ≤ τ) :
    chargeJetDomain G c₀ Hb t ⊆ chargeJetDomain G c₀ Hb τ := by
  intro z hz
  refine ⟨hz.1,hz.2.1,lt_of_le_of_lt ?_ hz.2.2⟩
  exact div_le_div_of_nonneg_left (by norm_num) (div_pos ht hHb)
    (div_le_div_of_nonneg_right htτ hHb.le)

/-- A common positive radius suffices for all finitely many charges below a cutoff. -/
theorem exists_low_charge_word_jets {S : MixedSpec} {d : ℕ} {K : ScalarKernel d}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (N : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ Hb : ℝ, 1 ≤ Hb → ∀ word : List (Fin d),
      AnalyticOnNhd ℂ (lowChargeSum (mixedComparableComplexRecipe S c₀) c₀ N) (chargeJetDomain G c₀ Hb τ) ∧
      EqOn (functionJet C word (lowChargeSum (mixedComparableComplexRecipe S c₀) c₀ N))
        (lowChargeSum (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ N)
        (chargeJetDomain G c₀ Hb τ) := by
  classical
  let V := {ν : ℝ | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N}
  haveI : Fintype V := (low_charge_finite hc₀ hrates N).fintype
  have hex := fun ν : V => exists_charge_word_jets G C hc₀ hrates hfast ν
    (mainCharge_nonneg hc₀.le hrates ν.property.1)
  choose τ hτ hjets using hex
  obtain ⟨t,ht,htle⟩ := exists_pos_le_of_finite (Set.finite_range τ)
    (by rintro _ ⟨ν,rfl⟩; exact hτ ν)
  refine ⟨t,ht,fun Hb hHb word => ?_⟩
  let U := chargeJetDomain G c₀ Hb t
  let s := (low_charge_finite hc₀ hrates N).toFinset
  have hU : IsOpen U := chargeJetDomain_open G c₀ Hb t
  have hν : ∀ ν ∈ s, ν ∈ V := fun ν h => (Set.Finite.mem_toFinset _).mp h
  have hsub : ∀ ν : V, U ⊆ chargeJetDomain G c₀ Hb (τ ν) :=
    fun ν => chargeJetDomain_mono G c₀ (by linarith) ht (htle _ ⟨ν,rfl⟩)
  have ha : ∀ ν ∈ s, AnalyticOnNhd ℂ
      (mixedChargeFunction (mixedComparableComplexRecipe S c₀) c₀ ν) U := by
    intro ν hνs
    exact (hjets ⟨ν,hν ν hνs⟩ Hb hHb word).1.mono (hsub _)
  have hid : ∀ ν ∈ s, EqOn
      (functionJet C word (mixedChargeFunction (mixedComparableComplexRecipe S c₀) c₀ ν))
      (mixedChargeFunction (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν) U := by
    intro ν hνs z hz
    exact (hjets ⟨ν,hν ν hνs⟩ Hb hHb word).2 (hsub _ hz)
  have he : lowChargeSum (mixedComparableComplexRecipe S c₀) c₀ N =
      fun z => ∑ ν ∈ s, mixedChargeFunction (mixedComparableComplexRecipe S c₀) c₀ ν z :=
    funext (lowChargeSum_eq_sum hc₀ hrates _ N)
  refine ⟨?_,?_⟩
  · rw [he]
    exact Finset.analyticOnNhd_fun_sum s ha
  · intro z hz
    rw [he]
    calc functionJet C word (fun w => ∑ ν ∈ s, mixedChargeFunction (mixedComparableComplexRecipe S c₀) c₀ ν w) z =
        ∑ ν ∈ s, functionJet C word (mixedChargeFunction (mixedComparableComplexRecipe S c₀) c₀ ν) z :=
          functionJet_sum C word s _ hU ha hz
      _ = ∑ ν ∈ s, mixedChargeFunction (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν z :=
          Finset.sum_congr rfl (fun ν h => hid ν h hz)
      _ = _ := (lowChargeSum_eq_sum hc₀ hrates _ N z).symm

end Hilbert16.MixedLayers.MixedChargeExpansion
