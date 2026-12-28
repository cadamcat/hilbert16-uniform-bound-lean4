import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliarySeedNormal
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ChargeJetDerivative
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ContourExpansion
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.DirectionalCauchy
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.DirectionalIdentities
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.LowChargeSum
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedEstimate
/-! # Word derivatives of the finite low-charge sum -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def lowChargeJet {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (c₀ N : ℝ) (word : List (Fin a)) (q : (ℂ × ℂ) × MixedCoefficientPoint S) : ℂ :=
  ∑ᶠ ν ∈ {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N},
    mixedSepChargeFunction (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀ ν q

theorem chargeNormalDomain_mono {S : MixedSpec} (G : MixedTreeCoefficients S) (c₀ : ℝ)
    {r s : ℝ} (hrs : r ≤ s) : chargeNormalDomain G c₀ r ⊆ chargeNormalDomain G c₀ s := by
  intro q hq
  have hh := (chargeNormalDomain_iff G c₀ r q).mp hq
  exact (chargeNormalDomain_iff G c₀ s q).mpr ⟨hh.1, hh.2.1,
    hh.2.2.1.trans_le (mul_le_mul_of_nonneg_right hrs (norm_nonneg _)), hh.2.2.2⟩

theorem exists_low_charge_jet_calculus {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (N : ℝ) :
    ∃ r : ℝ, 0 < r ∧ (∀ word : List (Fin a),
      AnalyticOnNhd ℂ (lowChargeJet C c₀ N word) (chargeNormalDomain G c₀ r)) ∧
      ∀ word : List (Fin a), EqOn
        (directionalJet (fun j => mixedDirection (C.layout (Pi.single j 1))) word (lowChargeJet C c₀ N []))
        (lowChargeJet C c₀ N word) (chargeNormalDomain G c₀ r) := by
  classical
  let s := {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N}
  have hs : s.Finite := low_main_charges_finite hc₀ hrates N
  letI := hs.fintype
  choose rν hrν hcalc using (fun ν : s => exists_charge_jet_calculus G C hc₀ hrates hfast ν)
  obtain ⟨r, hr, hrle⟩ := exists_pos_le_of_finite (Set.finite_range rν)
    (by rintro _ ⟨ν, rfl⟩; exact hrν ν)
  let Γ := hs.toFinset
  have hΓ : ∀ ν, ν ∈ Γ ↔ ν ∈ s := fun ν => Set.Finite.mem_toFinset hs
  have hdom (ν : s) : chargeNormalDomain G c₀ r ⊆ chargeNormalDomain G c₀ (rν ν) :=
    chargeNormalDomain_mono G c₀ (hrle _ ⟨ν, rfl⟩)
  have heq (word : List (Fin a)) : lowChargeJet C c₀ N word = fun q =>
      ∑ ν ∈ Γ, mixedSepChargeFunction (MixedComplexRecipe.jet C word
        (mixedSeparatedComplexRecipe S c₀)) c₀ ν q := by
    funext q
    exact finsum_mem_eq_finite_toFinset_sum _ hs
  have hana : ∀ word : List (Fin a),
      AnalyticOnNhd ℂ (lowChargeJet C c₀ N word) (chargeNormalDomain G c₀ r) := by
    intro word
    rw [heq]
    apply Finset.analyticOnNhd_fun_sum
    intro ν hν
    exact (hcalc ⟨ν, (hΓ ν).mp hν⟩ word).1.mono (hdom _)
  have hstep : ∀ (word : List (Fin a)) (j : Fin a) q, q ∈ chargeNormalDomain G c₀ r →
      fderiv ℂ (lowChargeJet C c₀ N word) q (mixedDirection (C.layout (Pi.single j 1))) =
        lowChargeJet C c₀ N (j :: word) q := by
    intro word j q hq
    rw [heq word, heq (j :: word), fderiv_fun_sum
      (fun ν hν => ((hcalc ⟨ν, (hΓ ν).mp hν⟩ word).1 q (hdom _ hq)).differentiableAt)]
    simp only [ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro ν hν
    exact (hcalc ⟨ν, (hΓ ν).mp hν⟩ word).2 j q (hdom _ hq)
  exact ⟨r, hr, hana, fun word => directionalJet_eq_family (chargeNormalDomain_isOpen G c₀ r) hstep word⟩

end Hilbert16.MixedLayers.MixedSepExpansion
