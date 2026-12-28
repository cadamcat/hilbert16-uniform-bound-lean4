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
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryDerivative
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliarySeedNormal
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ChargeAnalytic
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ChargeTerms
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.JetCoefficientAnalytic
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.JetInvariants
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.NormalFamily
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.SeriesDerivative
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedComplexRecipe
/-! # Differentiating the actual numbered charge functions in layout directions -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem charge_jet_hasDerivAt_of_normal {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (ν r : ℝ)
    (hnormal : ∀ word : List (Fin a), NormallySummableOn (chargeTerm (MixedComplexRecipe.jet C word
      (mixedSeparatedComplexRecipe S c₀)) c₀ ν) (chargeNormalDomain G c₀ r))
    (word : List (Fin a)) (j : Fin a) (q : (ℂ × ℂ) × MixedCoefficientPoint S)
    (hq : q ∈ chargeNormalDomain G c₀ r) :
    HasDerivAt (fun t : ℂ => mixedSepChargeFunction
      (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀ ν
        (q + t • mixedDirection (C.layout (Pi.single j 1))))
      (mixedSepChargeFunction (MixedComplexRecipe.jet C (j :: word)
        (mixedSeparatedComplexRecipe S c₀)) c₀ ν q) 0 := by
  let v := mixedDirection (C.layout (Pi.single j 1))
  obtain ⟨R, hR, hsub, u, hu, hb⟩ := hnormal (j :: word) q hq
  let s := R / (‖v‖ + 1)
  have hs : 0 < s := by dsimp [s]; positivity
  have hline : ∀ t ∈ Metric.ball (0 : ℂ) s, q + t • v ∈ Metric.ball q R := by
    intro t ht
    have ht' : ‖t‖ < s := by simpa only [Metric.mem_ball, dist_zero_right] using ht
    have hv : 0 < ‖v‖ + 1 := by positivity
    apply Metric.mem_ball.mpr
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
    calc
      _ ≤ ‖t‖ * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < s * (‖v‖ + 1) := mul_lt_mul_of_pos_right ht' hv
      _ = R := by dsimp [s]; field_simp
  apply chargeFunction_hasDerivAt_of_normal (jet_independent C c₀ word)
    (jet_second_clock C c₀ word) c₀ ν (C.layout (Pi.single j 1)).1
    (C.layout (Pi.single j 1)).2.1 v.2 (jet_slope C c₀ word) q s hs
  · intro t ht
    exact ((chargeNormalDomain_iff G c₀ r _).mp (hsub (hline t ht))).1
  · intro t ht
    exact ((chargeNormalDomain_iff G c₀ r _).mp (hsub (hline t ht))).2.1
  · intro p t ht
    exact (jet_coefficient_analytic G C hc₀ hrates hfast word p _
      (((chargeNormalDomain_iff G c₀ r _).mp (hsub (hline t ht))).2.2.2)).differentiableAt
  · exact hu
  · intro p t ht
    exact hb p _ (hline t ht)
  · exact (hnormal word).summable hq

theorem exists_charge_jet_calculus {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (ν : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ word : List (Fin a),
      AnalyticOnNhd ℂ (mixedSepChargeFunction (MixedComplexRecipe.jet C word
        (mixedSeparatedComplexRecipe S c₀)) c₀ ν) (chargeNormalDomain G c₀ r) ∧
      ∀ (j : Fin a) q, q ∈ chargeNormalDomain G c₀ r →
        fderiv ℂ (mixedSepChargeFunction (MixedComplexRecipe.jet C word
          (mixedSeparatedComplexRecipe S c₀)) c₀ ν) q
            (mixedDirection (C.layout (Pi.single j 1))) =
          mixedSepChargeFunction (MixedComplexRecipe.jet C (j :: word)
            (mixedSeparatedComplexRecipe S c₀)) c₀ ν q := by
  obtain ⟨r, hr, hnormal⟩ := exists_charge_jet_normal G C hc₀ hrates hfast ν
  refine ⟨r, hr, ?_⟩
  intro word
  have hana := charge_jet_analytic_of_normal G C hc₀ hrates hfast ν r word (hnormal word)
  refine ⟨hana, ?_⟩
  intro j q hq
  exact (line_derivative_eq_fderiv (hana q hq).differentiableAt
    (charge_jet_hasDerivAt_of_normal G C hc₀ hrates hfast ν r hnormal word j q hq)).symm

end Hilbert16.MixedLayers.MixedSepExpansion
