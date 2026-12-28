import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Order.Fin.Basic
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.LateralGluing
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RootLogarithms
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.Continuity
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.Green
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.RectangleKernel
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Correction

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

open Complex

/-- rectangleBoundaryIntegral swap re. -/
theorem rectangleBoundaryIntegral_swap_re (f : ℂ → ℂ) (a b c d : ℝ) :
    rectangleBoundaryIntegral f b a c d = - rectangleBoundaryIntegral f a b c d := by
  simp only [rectangleBoundaryIntegral, intervalIntegral.integral_symm b a]
  ring

end

section

open Complex

/-- rectangleBoundaryIntegral swap im. -/
theorem rectangleBoundaryIntegral_swap_im (f : ℂ → ℂ) (a b c d : ℝ) :
    rectangleBoundaryIntegral f a b d c = - rectangleBoundaryIntegral f a b c d := by
  simp only [rectangleBoundaryIntegral, intervalIntegral.integral_symm d c]
  ring

end

section

open Complex

/-- rectangleBoundaryIntegral sub. -/
theorem rectangleBoundaryIntegral_sub {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf : ContinuousOn f (uIcc a b ×ℂ uIcc c d))
    (hg : ContinuousOn g (uIcc a b ×ℂ uIcc c d)) :
    rectangleBoundaryIntegral (fun z => f z - g z) a b c d =
      rectangleBoundaryIntegral f a b c d - rectangleBoundaryIntegral g a b c d := by
  have hh {h : ℂ → ℂ} (hc : ContinuousOn h (uIcc a b ×ℂ uIcc c d))
      {y : ℝ} (hy : y ∈ uIcc c d) :
      IntervalIntegrable (fun x : ℝ => h (x + y * I)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply hc.comp (by fun_prop)
    intro x hx
    simpa [Complex.mem_reProdIm] using And.intro hx hy
  have hv {h : ℂ → ℂ} (hc : ContinuousOn h (uIcc a b ×ℂ uIcc c d))
      {x : ℝ} (hx : x ∈ uIcc a b) :
      IntervalIntegrable (fun y : ℝ => h (x + y * I)) volume c d := by
    apply ContinuousOn.intervalIntegrable
    apply hc.comp (by fun_prop)
    intro y hy
    simpa [Complex.mem_reProdIm] using And.intro hx hy
  simp only [rectangleBoundaryIntegral]
  rw [intervalIntegral.integral_sub (hh hf left_mem_uIcc) (hh hg left_mem_uIcc),
    intervalIntegral.integral_sub (hh hf right_mem_uIcc) (hh hg right_mem_uIcc),
    intervalIntegral.integral_sub (hv hf right_mem_uIcc) (hv hg right_mem_uIcc),
    intervalIntegral.integral_sub (hv hf left_mem_uIcc) (hv hg left_mem_uIcc)]
  ring

end

section

open Complex

/-- area integral eq iterated. -/
theorem area_integral_eq_iterated {q : ℂ → ℂ} {a b c d : ℝ}
    (hq : IntegrableOn q (Ioo a b ×ℂ Ioo c d)) (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ z : ℂ in Ioo a b ×ℂ Ioo c d, q z) =
      ∫ x : ℝ in a..b, ∫ y : ℝ in c..d, q (x + y * I) := by
  let e := Complex.measurableEquivRealProd.symm
  have he : MeasurePreserving e volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have hpre : e ⁻¹' (Ioo a b ×ℂ Ioo c d) = Ioo a b ×ˢ Ioo c d := rfl
  have hi : IntegrableOn (q ∘ e) (Ioo a b ×ˢ Ioo c d) := by
    rw [← hpre]
    exact (he.integrableOn_comp_preimage e.measurableEmbedding).mpr hq
  calc
    _ = ∫ p : ℝ × ℝ in Ioo a b ×ˢ Ioo c d, q (e p) := by
      simpa only [hpre] using
        (he.setIntegral_preimage_emb e.measurableEmbedding q (Ioo a b ×ℂ Ioo c d)).symm
    _ = ∫ x : ℝ in Ioo a b, ∫ y : ℝ in Ioo c d, q (e (x, y)) :=
      setIntegral_prod (q ∘ e) hi
    _ = ∫ x : ℝ in a..b, ∫ y : ℝ in c..d, q (x + y * I) := by
      simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd,
        integral_Ioc_eq_integral_Ioo]
      congr 1
      funext x
      congr 1
      funext y
      congr 1
      exact Complex.mk_eq_add_mul_I x y

end

section

open Complex

/-- rectangleBoundaryIntegral of source. -/
theorem rectangleBoundaryIntegral_of_source {U : Set ℂ} {f source : ℂ → ℂ}
    {f' : ℂ → ℂ →L[ℝ] ℂ} (hf : ContinuousOn f U)
    (hd : ∀ z ∈ U, HasFDerivAt f (f' z) z) (hs : Integrable source)
    (hsource : ∀ z ∈ U, I * f' z 1 - f' z I = 2 * I * source z)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hrect : Icc a b ×ℂ Icc c d ⊆ U) :
    rectangleBoundaryIntegral f a b c d =
      2 * I * ∫ z : ℂ in Ioo a b ×ℂ Ioo c d, source z := by
  let q : ℂ → ℂ := fun z => I * f' z 1 - f' z I
  have hmeas : MeasurableSet (Icc a b ×ℂ Icc c d) :=
    (isClosed_Icc.reProdIm isClosed_Icc).measurableSet
  have hq : IntegrableOn q (Icc a b ×ℂ Icc c d) :=
    (hs.const_mul (2 * I)).integrableOn.congr_fun
      (fun z hz => (hsource z (hrect hz)).symm) hmeas
  have hopen : Ioo a b ×ℂ Ioo c d ⊆ Icc a b ×ℂ Icc c d := by
    intro z hz
    exact ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have hgreen := Complex.integral_boundary_rect_of_continuousOn_of_hasFDerivAt_real
    f f' (⟨a, c⟩ : ℂ) (⟨b, d⟩ : ℂ)
    (by simpa only [uIcc_of_le hab, uIcc_of_le hcd] using hf.mono hrect)
    (by simpa only [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd]
      using fun z hz => hd z (hrect (hopen hz)))
    (by simpa only [uIcc_of_le hab, uIcc_of_le hcd, smul_eq_mul] using hq)
  calc
    rectangleBoundaryIntegral f a b c d =
        ∫ x : ℝ in a..b, ∫ y : ℝ in c..d, q (x + y * I) := by
      simpa only [rectangleBoundaryIntegral, smul_eq_mul] using hgreen
    _ = ∫ z : ℂ in Ioo a b ×ℂ Ioo c d, q z :=
      (area_integral_eq_iterated (hq.mono_set hopen) hab hcd).symm
    _ = ∫ z : ℂ in Ioo a b ×ℂ Ioo c d, (2 * I) * source z := by
      apply setIntegral_congr_fun (isOpen_Ioo.reProdIm isOpen_Ioo).measurableSet
      intro z hz
      exact hsource z (hrect (hopen hz))
    _ = 2 * I * ∫ z : ℂ in Ioo a b ×ℂ Ioo c d, source z := integral_const_mul _ _

end

section

open Complex

/-- Subtracting the area Cauchy transform of a matching antiholomorphic source
makes a real-differentiable function holomorphic on its open domain. The source
is extended to the whole plane and need only be integrable and essentially
bounded there. -/
theorem differentiableOn_sub_areaCauchyTransform {U : Set ℂ} (hU : IsOpen U)
    {f source : ℂ → ℂ} {f' : ℂ → ℂ →L[ℝ] ℂ} {A : ℝ}
    (hf : ContinuousOn f U) (hd : ∀ z ∈ U, HasFDerivAt f (f' z) z)
    (hs : Integrable source) (hA : 0 ≤ A) (hbound : ∀ᵐ w, ‖source w‖ ≤ A)
    (hsource : ∀ z ∈ U, I * f' z 1 - f' z I = 2 * I * source z) :
    DifferentiableOn ℂ (fun z => f z - areaCauchyTransform source z) U := by
  let g : ℂ → ℂ := fun z => f z - areaCauchyTransform source z
  have hT : Continuous (areaCauchyTransform source) :=
    continuous_areaCauchyTransform hs hA hbound
  have hg : ContinuousOn g U := hf.sub hT.continuousOn
  have hordered : ∀ a b c d : ℝ, a ≤ b → c ≤ d →
      Icc a b ×ℂ Icc c d ⊆ U → rectangleBoundaryIntegral g a b c d = 0 := by
    intro a b c d hab hcd hrect
    have hfrect : ContinuousOn f (uIcc a b ×ℂ uIcc c d) := by
      simpa only [uIcc_of_le hab, uIcc_of_le hcd] using hf.mono hrect
    rw [rectangleBoundaryIntegral_sub hfrect hT.continuousOn,
      rectangleBoundaryIntegral_of_source hf hd hs hsource hab hcd hrect,
      rectangleBoundaryIntegral_areaCauchyTransform hA hs hbound hab hcd,
      sub_self]
  have hall : ∀ a b c d : ℝ, uIcc a b ×ℂ uIcc c d ⊆ U →
      rectangleBoundaryIntegral g a b c d = 0 := by
    intro a b c d hrect
    rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
    · exact hordered a b c d hab hcd (by simpa only [uIcc_of_le hab, uIcc_of_le hcd] using hrect)
    · have h := hordered a b d c hab hdc
        (by simpa only [uIcc_of_le hab, uIcc_of_ge hdc] using hrect)
      rw [rectangleBoundaryIntegral_swap_im] at h
      exact neg_eq_zero.mp h
    · have h := hordered b a c d hba hcd
        (by simpa only [uIcc_of_ge hba, uIcc_of_le hcd] using hrect)
      rw [rectangleBoundaryIntegral_swap_re] at h
      exact neg_eq_zero.mp h
    · have h := hordered b a d c hba hdc
        (by simpa only [uIcc_of_ge hba, uIcc_of_ge hdc] using hrect)
      rw [rectangleBoundaryIntegral_swap_re, rectangleBoundaryIntegral_swap_im, neg_neg] at h
      exact h
  apply (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp
  refine ⟨?_, hg⟩
  intro z w hrect
  rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq]
  simpa only [rectangleBoundaryIntegral, smul_eq_mul] using hall z.re w.re z.im w.im hrect

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
