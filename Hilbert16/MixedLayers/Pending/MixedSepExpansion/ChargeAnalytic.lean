import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryAnalytic
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliarySeedNormal
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryTerms
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ChargeTerms
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.JetCoefficientAnalytic
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.JetInvariants
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.NormalFamily
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.NormalSum
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.Weighted.Pending.FastTsumAnalytic
/-! # Analyticity of the normally convergent numbered charge jets -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem NormallySummableOn.analyticOnNhd {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Countable ι] {f : ι → E → ℂ} {U : Set E}
    (hf : NormallySummableOn f U) (hana : ∀ i, AnalyticOnNhd ℂ (f i) U) :
    AnalyticOnNhd ℂ (fun x => ∑' i, f i x) U := by
  intro x hx
  obtain ⟨r, hr, hsub, u, hu, hb⟩ := hf x hx
  have hh := analyticOnNhd_tsum_of_summable_bound Metric.isOpen_ball
    (fun i => (hana i).mono hsub) hu hb
  exact hh x (Metric.mem_ball_self hr)

theorem auxiliaryPoint_analyticAt {S : MixedSpec} (c₀ : ℝ)
    (q : (ℂ × ℂ) × MixedCoefficientPoint S) : AnalyticAt ℂ (auxiliaryPoint (S := S) c₀) q := by
  let πL : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).comp
      (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (MixedCoefficientPoint S))
  let πW : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).comp
      (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (MixedCoefficientPoint S))
  have hL : AnalyticAt ℂ (fun q : (ℂ × ℂ) × MixedCoefficientPoint S => q.1.1) q := πL.analyticAt q
  have hW : AnalyticAt ℂ (fun q : (ℂ × ℂ) × MixedCoefficientPoint S => q.1.2) q := πW.analyticAt q
  have hH : AnalyticAt ℂ (fun q : (ℂ × ℂ) × MixedCoefficientPoint S =>
      q.1.2 - (c₀ : ℂ) * q.1.1) q := hW.sub (analyticAt_const.mul hL)
  have hc : AnalyticAt ℂ (fun q : (ℂ × ℂ) × MixedCoefficientPoint S => (auxiliaryPoint c₀ q).1) q := by
    apply AnalyticAt.pi
    intro j
    fin_cases j <;> first | exact hL | exact hW | exact hH
  exact hc.prod analyticAt_snd

theorem charge_jet_analytic_of_normal {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (ν r : ℝ) (word : List (Fin a))
    (hf : NormallySummableOn (chargeTerm (MixedComplexRecipe.jet C word
      (mixedSeparatedComplexRecipe S c₀)) c₀ ν) (chargeNormalDomain G c₀ r)) :
    AnalyticOnNhd ℂ (mixedSepChargeFunction (MixedComplexRecipe.jet C word
      (mixedSeparatedComplexRecipe S c₀)) c₀ ν) (chargeNormalDomain G c₀ r) := by
  let R := MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)
  have hana : ∀ p, AnalyticOnNhd ℂ (chargeTerm R c₀ ν p) (chargeNormalDomain G c₀ r) := by
    intro p q hq
    have hq' := (chargeNormalDomain_iff G c₀ r q).mp hq
    have heq : chargeTerm R c₀ ν p = fun q => auxiliaryChargeTerm R c₀ ν p (auxiliaryPoint c₀ q) :=
      funext (chargeTerm_eq_auxiliary (jet_second_clock C c₀ word) c₀ ν p)
    rw [heq]
    exact (auxiliaryChargeTerm_analyticAt R c₀ ν p (auxiliaryPoint c₀ q) hq'.1 hq'.2.1
      (jet_coefficient_analytic G C hc₀ hrates hfast word p q.2 hq'.2.2.2)).comp
        (auxiliaryPoint_analyticAt c₀ q)
  simpa only [← chargeFunction_eq_tsum] using hf.analyticOnNhd hana

end Hilbert16.MixedLayers.MixedSepExpansion
