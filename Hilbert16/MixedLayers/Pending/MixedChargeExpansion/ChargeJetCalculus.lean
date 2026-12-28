import Mathlib.Analysis.Normed.Module.Connected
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
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.BaseCoefficientAnalytic
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ChargeSeriesDerivative
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ChargeTermAnalytic
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ClusterAnalytic
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.CountableAnalytic
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.JetNormalConvergence
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.Numbering
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.RecipeShape
import Hilbert16.MixedLayers.Pending.MixedCoefficientBoxOpen
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
/-! # Actual analyticity and directional derivatives of charge recipe jets -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def chargeJetDomain {S : MixedSpec} (G : MixedTreeCoefficients S) (c₀ Hb τ : ℝ) :
    Set ((ℂ × ℂ) × MixedCoefficientPoint S) :=
  {z | z.2 ∈ coefficientBox4 G ∧ ‖z.1.2 - (c₀ : ℂ) * z.1.1‖ < Hb ∧ 4 / (τ / Hb) < z.1.1.re}

theorem chargeJetDomain_open {S : MixedSpec} (G : MixedTreeCoefficients S) (c₀ Hb τ : ℝ) :
    IsOpen (chargeJetDomain G c₀ Hb τ) := by
  have h1 : IsOpen {z : (ℂ × ℂ) × MixedCoefficientPoint S | z.2 ∈ coefficientBox4 G} :=
    (isOpen_mixedCoefficientBox S _ _ _).preimage continuous_snd
  have h2 : IsOpen {z : (ℂ × ℂ) × MixedCoefficientPoint S | ‖z.1.2 - (c₀ : ℂ) * z.1.1‖ < Hb} :=
    isOpen_lt (by fun_prop) continuous_const
  have h3 : IsOpen {z : (ℂ × ℂ) × MixedCoefficientPoint S | 4 / (τ / Hb) < z.1.1.re} :=
    isOpen_lt continuous_const (by fun_prop)
  exact h1.inter (h2.inter h3)

/-- Every actual charge recipe jet is holomorphic, and its directional derivative
is the literal next recipe jet, throughout a common large-clock domain. -/
theorem exists_charge_jet_calculus {S : MixedSpec} {d : ℕ} {K : ScalarKernel d}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ word : List (Fin d), ∀ Hb : ℝ, 1 ≤ Hb →
      ∀ z ∈ chargeJetDomain G c₀ Hb τ,
        AnalyticAt ℂ (mixedChargeFunction (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν) z ∧
        ∀ j : Fin d,
          fderiv ℂ (mixedChargeFunction (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν) z
              (mixedDirection (C.layout (Pi.single j 1))) =
            mixedChargeFunction (MixedComplexRecipe.jet C (j :: word) (mixedComparableComplexRecipe S c₀)) c₀ ν z := by
  obtain ⟨τ,hτ,hnormal⟩ := exists_jet_normal_bound G C hc₀ hrates hfast ν hν
  refine ⟨τ,hτ,fun word Hb hHb z hz => ?_⟩
  classical
  let J := MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)
  have hρ : 0 < τ / Hb := div_pos hτ (by linarith)
  have hL : ∀ w ∈ chargeJetDomain G c₀ Hb τ, w.1.1 ≠ 0 := by
    intro w hw he
    have hre : 0 < w.1.1.re := (div_pos (by norm_num : (0 : ℝ) < 4) hρ).trans hw.2.2
    rw [he,Complex.zero_re] at hre
    exact (lt_irrefl (0 : ℝ)) hre
  obtain ⟨rN,hrN,b,hb0,hbs,hnb⟩ := hnormal word Hb hHb z hz.1 hz.2.1 hz.2.2
  obtain ⟨rD,hrD,hD⟩ := Metric.isOpen_iff.mp (chargeJetDomain_open G c₀ Hb τ) z hz
  let r := min rN rD
  have hr : 0 < r := lt_min hrN hrD
  have hsubN : Metric.ball z r ⊆ Metric.ball z rN := Metric.ball_subset_ball (min_le_left _ _)
  have hsubD : Metric.ball z r ⊆ chargeJetDomain G c₀ Hb τ :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hD
  have hcoef : ∀ p w, w ∈ Metric.ball z r →
      AnalyticAt ℂ (fun y : MixedCoefficientPoint S × ℂ × ℂ => J.coefficient p y.1 y.2.1 y.2.2)
        (w.2,w.1.1,w.1.2) := by
    intro p w hw
    exact comparable_jet_coefficient_analytic G C hc₀ hrates hfast word p _ ⟨(hsubD hw).1,Set.mem_univ _⟩
  have hterms : ∀ p, AnalyticOnNhd ℂ (fun w => chargeTerm J c₀ ν w p) (Metric.ball z r) := by
    intro p w hw
    exact chargeTerm_analyticAt J (jet_recipe_translation C c₀ word) (jet_recipe_simple C c₀ word)
      ν p w (hcoef p w hw) (hL w (hsubD hw))
  have hvalues : ∀ p w, w ∈ Metric.ball z r → ‖chargeTerm J c₀ ν w p‖ ≤ b p :=
    fun p w hw => hnb w (hsubN hw) p
  have hsum : AnalyticOnNhd ℂ (mixedChargeFunction J c₀ ν) (Metric.ball z r) := by
    change AnalyticOnNhd ℂ (fun w => ∑' p, chargeTerm J c₀ ν w p) (Metric.ball z r)
    exact countable_tsum_analytic Metric.isOpen_ball hterms hbs hvalues
  have hcenter : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  refine ⟨hsum z hcenter, fun j => ?_⟩
  obtain ⟨rC,hrC,bC,hbC0,hbCs,hchild⟩ := hnormal (j :: word) Hb hHb z hz.1 hz.2.1 hz.2.2
  have hchildSum : Summable (fun p =>
      chargeTerm (MixedComplexRecipe.jet C (j :: word) (mixedComparableComplexRecipe S c₀)) c₀ ν z p) :=
    Summable.of_norm_bounded hbCs (fun p => hchild z (Metric.mem_ball_self hrC) p)
  have hbase : Summable (fun p => chargeTerm J c₀ ν z p) :=
    Summable.of_norm_bounded hbs (fun p => hvalues p z hcenter)
  have hhalf : Metric.ball z (r / 2) ⊆ Metric.ball z r := Metric.ball_subset_ball (by linarith)
  have hhalfCenter : z ∈ Metric.ball z (r / 2) := Metric.mem_ball_self (by positivity)
  have hfd := summand_fderiv_bound (fun p w => chargeTerm J c₀ ν w p) z r hr hterms b hb0 hvalues
  exact chargeFunction_fderiv_of_bound J (jet_recipe_translation C c₀ word) (jet_recipe_simple C c₀ word) ν
    (mixedDirection (C.layout (Pi.single j 1))) (C.layout (Pi.single j 1)).1 (C.layout (Pi.single j 1)).2.1
    rfl rfl (Metric.ball z (r / 2)) Metric.isOpen_ball Metric.isPreconnected_ball
    (fun p w hw => (hcoef p w (hhalf hw)).differentiableAt)
    (fun w hw => hL w (hsubD (hhalf hw))) (fun p => (2 / r) * b p) (hbs.mul_left _)
    hfd z hhalfCenter hbase z hhalfCenter hchildSum

end Hilbert16.MixedLayers.MixedChargeExpansion
