import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Word jets of a holomorphic extension restrict to the real jets -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint

/- Proof sketch. Write `G_word p := additiveWordJet model F word p.1 p.2.1 p.2.2` (analytic on
`V`: induction as in `additiveWordJet_analytic`, or `AnalyticOnNhd.fderiv`). Prove by induction on
the word: for `x ∈ K.domain`, `((independentJet word K.transfer x : ℝ) : ℂ) = G_word (L x)` (the
right side is the claim by `hL`). `[]` is `hreal`. For `j :: rest`: `K.domain` is open, so near
`x` the function `ofReal ∘ independentJet rest K.transfer` equals `G_rest ∘ L` (induction
hypothesis, `Filter.eventuallyEq_of_mem` with `hdom.mem_nhds`). `G_rest` is ℂ-differentiable at
`L x ∈ V` and `L` is ℝ-linear, so `G_rest ∘ L` has real derivative
`(fderiv ℂ G_rest (L x)).restrictScalars ℝ ∘L L` at `x` (`HasFDerivAt.comp`,
`HasFDerivAt.restrictScalars`). Hence `f := independentJet rest K.transfer = re ∘ (G_rest ∘ L)`
near `x` is differentiable at `x`, and `ofReal (fderiv ℝ f x v) = fderiv ℝ (ofReal ∘ f) x v =
fderiv ℂ G_rest (L x) (L v)` (`HasFDerivAt.congr_of_eventuallyEq`, `ofRealCLM`). With
`v = Pi.single j 1` and `hL v`, the right side is `G_{j :: rest} (L x)` by the definition of
`additiveWordJet`. -/

private theorem additiveWordJet_analytic_aux {a : ℕ} {K : ScalarKernel a} (model : PrimitiveCertificate K)
    {F : ℂ → ℂ → ComplexSpace a → ℂ} {V : Set (ℂ × ℂ × ComplexSpace a)}
    (hF : AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ComplexSpace a => F p.1 p.2.1 p.2.2) V)
    (word : List (Fin a)) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ × ComplexSpace a => additiveWordJet model F word p.1 p.2.1 p.2.2) V := by
  induction word with
  | nil => exact hF
  | cons j rest ih =>
      dsimp [additiveWordJet]
      have hderiv : AnalyticOnNhd ℂ
          (fderiv ℂ (fun p : ℂ × ℂ × ComplexSpace a => additiveWordJet model F rest p.1 p.2.1 p.2.2)) V :=
        ih.fderiv
      have hclm := (ContinuousLinearMap.apply ℂ ℂ
        (((model.clock 0 (Pi.single j (1 : ℝ)) : ℝ) : ℂ),
          ((model.clock 1 (Pi.single j (1 : ℝ)) : ℝ) : ℂ),
          complexify (model.withoutClocks (Pi.single j (1 : ℝ))))).comp_analyticOnNhd hderiv
      exact hclm

/-- The word jets of a holomorphic function that extends the real transfer through an ℝ-linear
embedding of the clocks and the clock-free part restrict to the independent jets of the transfer
on the (open) real domain. Source: `06-additive.tex:1197–1208`. -/
theorem additiveWordJet_real {a : ℕ} {K : ScalarKernel a} (model : PrimitiveCertificate K)
    {F : ℂ → ℂ → ComplexSpace a → ℂ} {V : Set (ℂ × ℂ × ComplexSpace a)}
    (hF : AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ComplexSpace a => F p.1 p.2.1 p.2.2) V)
    (L : Space a →L[ℝ] ℂ × ℂ × ComplexSpace a)
    (hL : ∀ x, L x = (((model.clock 0 x : ℝ) : ℂ), ((model.clock 1 x : ℝ) : ℂ),
      complexify (model.withoutClocks x)))
    (hdom : IsOpen K.domain) (hV : ∀ x ∈ K.domain, L x ∈ V)
    (hreal : ∀ x ∈ K.domain, ((K.transfer x : ℝ) : ℂ) =
      F (model.clock 0 x : ℂ) (model.clock 1 x : ℂ) (complexify (model.withoutClocks x)))
    (word : List (Fin a)) : ∀ x ∈ K.domain,
      ((independentJet word K.transfer x : ℝ) : ℂ) =
        additiveWordJet model F word (model.clock 0 x : ℂ) (model.clock 1 x : ℂ)
          (complexify (model.withoutClocks x)) := by
  induction word with
  | nil =>
      intro x hx
      dsimp [independentJet, additiveWordJet]
      exact hreal x hx
  | cons j rest ih =>
      intro x hx
      dsimp [independentJet]
      set f : Space a → ℝ := independentJet rest K.transfer
      set G_rest : (ℂ × ℂ × ComplexSpace a) → ℂ :=
        fun p => additiveWordJet model F rest p.1 p.2.1 p.2.2
      have hG_an : AnalyticOnNhd ℂ G_rest V :=
        additiveWordJet_analytic_aux model hF rest
      have hdiff : DifferentiableAt ℂ G_rest (L x) :=
        (hG_an (L x) (hV x hx)).differentiableAt
      have hG_fderiv : HasFDerivAt G_rest (fderiv ℂ G_rest (L x)) (L x) :=
        hdiff.hasFDerivAt
      have hG_real : HasFDerivAt G_rest ((fderiv ℂ G_rest (L x)).restrictScalars ℝ) (L x) :=
        hG_fderiv.restrictScalars ℝ
      have hcomp : HasFDerivAt (G_rest ∘ L) (((fderiv ℂ G_rest (L x)).restrictScalars ℝ).comp L) x :=
        HasFDerivAt.comp x hG_real L.hasFDerivAt
      set g' : Space a →L[ℝ] ℂ := ((fderiv ℂ G_rest (L x)).restrictScalars ℝ).comp L
      have hnhds : K.domain ∈ nhds x := hdom.mem_nhds hx
      have heq_c : (fun y => ((f y : ℝ) : ℂ)) =ᶠ[nhds x] (G_rest ∘ L) := by
        filter_upwards [hnhds] with y hy
        change ((independentJet rest K.transfer y : ℝ) : ℂ) = G_rest (L y)
        rw [ih y hy]
        dsimp [G_rest]
        rw [hL y]
      have heq_re : f =ᶠ[nhds x] Complex.reCLM ∘ (G_rest ∘ L) := by
        filter_upwards [heq_c] with y hy
        change f y = Complex.re ((G_rest ∘ L) y)
        have h_re : Complex.re (((f y : ℝ) : ℂ)) = Complex.re ((G_rest ∘ L) y) := by rw [hy]
        rwa [Complex.ofReal_re] at h_re
      have h_re_deriv : HasFDerivAt (Complex.reCLM ∘ (G_rest ∘ L)) (Complex.reCLM.comp g') x :=
        HasFDerivAt.comp x Complex.reCLM.hasFDerivAt hcomp
      have hf_deriv : HasFDerivAt f (Complex.reCLM.comp g') x :=
        h_re_deriv.congr_of_eventuallyEq heq_re
      have h_ofReal_deriv :
          HasFDerivAt (Complex.ofRealCLM ∘ f) (Complex.ofRealCLM.comp (Complex.reCLM.comp g')) x :=
        HasFDerivAt.comp x Complex.ofRealCLM.hasFDerivAt hf_deriv
      have h_comp_eq : HasFDerivAt (Complex.ofRealCLM ∘ f) g' x :=
        hcomp.congr_of_eventuallyEq heq_c
      have h_unique : Complex.ofRealCLM.comp (Complex.reCLM.comp g') = g' :=
        h_ofReal_deriv.unique h_comp_eq
      have heval := congr_arg (· (Pi.single j (1 : ℝ))) h_unique
      dsimp [ContinuousLinearMap.comp_apply] at heval
      rw [hf_deriv.fderiv]
      dsimp [ContinuousLinearMap.comp_apply]
      rw [heval]
      dsimp [g', G_rest, additiveWordJet]
      rw [hL x, hL (Pi.single j 1)]

end Hilbert16.AdditiveB
