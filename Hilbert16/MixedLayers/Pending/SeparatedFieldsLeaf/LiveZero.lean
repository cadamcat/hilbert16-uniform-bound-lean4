import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedSepRooms
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.BaseZero
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.TerminalRecipe
noncomputable section

namespace Hilbert16.MixedLayers.SeparatedFieldsLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

private abbrev shift_rate := @(existing% Hilbert16.MixedLayers.sep_shift_rate from Hilbert16.MixedLayers.Pending.MixedSepRooms)
private abbrev shift_netL := @(existing% Hilbert16.MixedLayers.sep_shift_netL from Hilbert16.MixedLayers.Pending.MixedSepRooms)
private abbrev shift_netH := @(existing% Hilbert16.MixedLayers.sep_shift_netH from Hilbert16.MixedLayers.Pending.MixedSepRooms)

private def ZeroBad (c₀ : ℝ) (μ : MixedMonomial) : Prop :=
  μ.rate 0 + c₀ * μ.rate 1 = 0 ∧
    (μ.rate 1 ≠ 0 ∨ 0 < netClockPower μ ∨ μ.inverseDetuningPower ≠ 0)

private theorem zero_shift_factor (c₀ : ℝ) (μ : MixedMonomial) (vL vW : ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hk10 : k ≤ 10)
    (hgood : μ.rate 1 = 0 ∧ netClockPower μ ≤ 0 ∧ μ.inverseDetuningPower = 0)
    (hbad : ZeroBad c₀ (mixedMonomialShift μ k)) : mixedMonomialFactor μ vL vW k = 0 := by
  have hL := (shift_netL μ k).2
  have hH := (shift_netH μ k).2
  change ((mixedMonomialShift μ k).clockPower 0 : ℤ) - (mixedMonomialShift μ k).inversePower 0 ≤
    (μ.clockPower 0 : ℤ) - μ.inversePower 0 at hL
  change ((mixedMonomialShift μ k).detuningPower : ℤ) - (mixedMonomialShift μ k).inverseDetuningPower ≤
    (μ.detuningPower : ℤ) - μ.inverseDetuningPower at hH
  have hP : netClockPower (mixedMonomialShift μ k) ≤ netClockPower μ := by
    unfold netClockPower
    omega
  have hR : (mixedMonomialShift μ k).rate 1 = 0 := by rw [(shift_rate μ k).1, hgood.1]
  have hInv : (mixedMonomialShift μ k).inverseDetuningPower ≠ 0 := by
    rcases hbad.2 with hr | hp | hi
    · exact False.elim (hr hR)
    · have hle := hP.trans hgood.2.1
      omega
    · exact hi
  interval_cases k <;> simp_all [mixedMonomialShift, mixedMonomialFactor]

private theorem zero_derivative_bad {S : MixedSpec} (c₀ : ℝ)
    (v : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ) (R : MixedComplexRecipe S)
    (hR : ∀ q, ZeroBad c₀ (R.monomial q) → ∀ x oL oW, R.coefficient q x oL oW = 0) :
    ∀ p, ZeroBad c₀ ((MixedComplexRecipe.derivative v vL vW R).monomial p) →
      ∀ x oL oW, (MixedComplexRecipe.derivative v vL vW R).coefficient p x oL oW = 0 := by
  intro p hp x oL oW
  have hk1 : p % 11 < 11 := Nat.mod_lt _ (by norm_num)
  have hp' : ZeroBad c₀ (mixedMonomialShift (R.monomial (p / 11)) (p % 11)) := hp
  by_cases hk0 : p % 11 = 0
  · have hbq : ZeroBad c₀ (R.monomial (p / 11)) := by
      have h := hp'
      rw [hk0] at h
      simpa [mixedMonomialShift] using h
    have hzf : (fun y => R.coefficient (p / 11) y oL oW) = fun _ => 0 :=
      funext fun y => hR _ hbq y oL oW
    have hzg : (fun s => R.coefficient (p / 11) x s oW) = fun _ => 0 :=
      funext fun s => hR _ hbq x s oW
    have hzh : (fun s => R.coefficient (p / 11) x oL s) = fun _ => 0 :=
      funext fun s => hR _ hbq x oL s
    simp only [MixedComplexRecipe.derivative, hk0, if_true]
    rw [hzf, hzg, hzh]
    simp
  · simp only [MixedComplexRecipe.derivative, hk0, if_false]
    by_cases hbq : ZeroBad c₀ (R.monomial (p / 11))
    · rw [hR _ hbq x oL oW, mul_zero]
    · have hcharge : (R.monomial (p / 11)).rate 0 + c₀ * (R.monomial (p / 11)).rate 1 = 0 := by
        have hc := hp'.1
        rw [(shift_rate _ _).1] at hc
        exact hc
      have hgood : (R.monomial (p / 11)).rate 1 = 0 ∧ netClockPower (R.monomial (p / 11)) ≤ 0 ∧
          (R.monomial (p / 11)).inverseDetuningPower = 0 := by
        have hn : ¬ ((R.monomial (p / 11)).rate 1 ≠ 0 ∨ 0 < netClockPower (R.monomial (p / 11)) ∨
            (R.monomial (p / 11)).inverseDetuningPower ≠ 0) := fun h => hbq ⟨hcharge, h⟩
        push_neg at hn
        exact hn
      rw [zero_shift_factor c₀ (R.monomial (p / 11)) vL vW (p % 11)
        (Nat.one_le_iff_ne_zero.mpr hk0) (by omega) hgood hp', zero_mul]

private theorem zero_jet_bad {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (R : MixedComplexRecipe S) (c₀ : ℝ)
    (hR : ∀ p, ZeroBad c₀ (R.monomial p) → ∀ x oL oW, R.coefficient p x oL oW = 0)
    (word : List (Fin a)) :
    ∀ p, ZeroBad c₀ ((MixedComplexRecipe.jet C word R).monomial p) →
      ∀ x oL oW, (MixedComplexRecipe.jet C word R).coefficient p x oL oW = 0 := by
  induction word with
  | nil => exact hR
  | cons j rest ih => exact zero_derivative_bad c₀ _ _ _ (MixedComplexRecipe.jet C rest R) ih

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
  {A : PrimitiveFlagMap (.mixed S C) D}

theorem live_zero_shape (X : MixedSeparatedChart G c₀ word A) (p : ℕ)
    (hlive : (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).coefficient p ≠ 0)
    (hcharge : ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).rate 0 +
      c₀ * ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).rate 1 = 0) :
    ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).rate 1 = 0 ∧
      netClockPower ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p) ≤ 0 ∧
      ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).inverseDetuningPower = 0 := by
  have hbase : ∀ q, ZeroBad c₀ ((mixedSeparatedComplexRecipe S c₀).monomial q) →
      ∀ x oL oW, (mixedSeparatedComplexRecipe S c₀).coefficient q x oL oW = 0 := by
    intro q hbad x oL oW
    by_cases hz : (mixedSeparatedComplexRecipe S c₀).coefficient q = 0
    · simp [hz]
    · have hs := base_zero_shape X q hz hbad.1
      rcases hbad.2 with h | h | h
      · exact False.elim (h hs.1)
      · exact False.elim ((not_lt_of_ge hs.2.1) h)
      · exact False.elim (h hs.2.2)
  by_contra hn
  have hbad : ZeroBad c₀ ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p) := by
    refine ⟨hcharge, ?_⟩
    simpa only [not_and_or, not_le] using hn
  apply hlive
  funext x oL oW
  exact zero_jet_bad C (mixedSeparatedComplexRecipe S c₀) c₀ hbase word p hbad x oL oW

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
