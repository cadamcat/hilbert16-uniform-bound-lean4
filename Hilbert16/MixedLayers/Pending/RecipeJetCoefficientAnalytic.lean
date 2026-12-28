import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastAdmissibilityDefs
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
/-! # Ordinary coefficient analyticity under ambient jets -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {C : MixedCertificate K S}

/-- Ambient derivatives preserve ordinary analyticity of all coefficient functions on an open cylinder.
Source: `08-mixed.tex:1145–1152,1377–1400`. -/
theorem mixedRecipeJet_coefficient_analytic {e h q : ℕ}
    (layout : Space a ≃L[ℝ] MixedArguments e h q) (R : MixedTerminalRecipe a)
    (U : Set (Space a)) (hU : IsOpen U)
    (hR : ∀ sign p, AnalyticOnNhd ℝ (recipeCoefficientMap R sign p)
      {x : Space a × ℝ × ℝ | x.1 ∈ U}) :
    ∀ word sign p, AnalyticOnNhd ℝ (recipeCoefficientMap (mixedRecipeJet layout word R) sign p)
      {x : Space a × ℝ × ℝ | x.1 ∈ U} := by
  let Ω : Set (Space a × ℝ × ℝ) := {x | x.1 ∈ U}
  have hΩ : IsOpen Ω := hU.preimage continuous_fst
  intro word
  induction word with
  | nil =>
      intro sign p
      exact hR sign p
  | cons j rest ih =>
      intro sign p
      let R' := mixedRecipeJet layout rest R
      let v : MixedArguments e h q := layout (Pi.single j 1)
      let vb : Space a := layout.symm (0, 0, v.2.2)
      have hR' : ∀ sign p, AnalyticOnNhd ℝ (recipeCoefficientMap R' sign p) Ω := by
        intro s r
        exact ih s r
      change AnalyticOnNhd ℝ
        (fun x => if p % 11 = 0 then
          fderiv ℝ (fun y => R'.coefficient sign (p / 11) y x.2.1 x.2.2) x.1 vb +
            (v.1 : ℂ) * deriv (fun s => R'.coefficient sign (p / 11) x.1 s x.2.2) x.2.1 +
            (v.2.1 : ℂ) * deriv (fun s => R'.coefficient sign (p / 11) x.1 x.2.1 s) x.2.2
        else mixedMonomialFactor (R'.monomial sign (p / 11)) v.1 v.2.1 (p % 11) *
          R'.coefficient sign (p / 11) x.1 x.2.1 x.2.2) Ω
      by_cases hp : p % 11 = 0
      · simp only [if_pos hp]
        let f : Space a × ℝ × ℝ → ℂ := recipeCoefficientMap R' sign (p / 11)
        have hf : AnalyticOnNhd ℝ f Ω := hR' sign (p / 11)
        have hdf : AnalyticOnNhd ℝ (fun x => fderiv ℝ f x) Ω :=
          hf.fderiv_of_isOpen hΩ
        let dB : Space a × ℝ × ℝ := (vb, 0)
        let dL : Space a × ℝ × ℝ := (0, (1, 0))
        let dW : Space a × ℝ × ℝ := (0, (0, 1))
        have hBjoint : AnalyticOnNhd ℝ (fun x => fderiv ℝ f x dB) Ω := by
          simpa only [dB, Function.comp_def, ContinuousLinearMap.apply_apply] using
            ((ContinuousLinearMap.apply ℝ ℂ dB).comp_analyticOnNhd hdf)
        have hLjoint : AnalyticOnNhd ℝ (fun x => fderiv ℝ f x dL) Ω := by
          simpa only [dL, Function.comp_def, ContinuousLinearMap.apply_apply] using
            ((ContinuousLinearMap.apply ℝ ℂ dL).comp_analyticOnNhd hdf)
        have hWjoint : AnalyticOnNhd ℝ (fun x => fderiv ℝ f x dW) Ω := by
          simpa only [dW, Function.comp_def, ContinuousLinearMap.apply_apply] using
            ((ContinuousLinearMap.apply ℝ ℂ dW).comp_analyticOnNhd hdf)
        have hB : AnalyticOnNhd ℝ
            (fun x => fderiv ℝ (fun y => R'.coefficient sign (p / 11) y x.2.1 x.2.2)
              x.1 vb) Ω := by
          refine hBjoint.congr hΩ ?_
          intro x hx
          symm
          have hmap : HasFDerivAt (fun y : Space a => (y, (x.2.1, x.2.2)))
              (ContinuousLinearMap.inl ℝ (Space a) (ℝ × ℝ)) x.1 :=
            hasFDerivAt_prodMk_left x.1 (x.2.1, x.2.2)
          have hcomp := (hf x hx).differentiableAt.hasFDerivAt.comp x.1 hmap
          change fderiv ℝ (f ∘ fun y : Space a => (y, (x.2.1, x.2.2))) x.1 vb = _
          rw [hcomp.fderiv]
          simp [dB, ContinuousLinearMap.comp_apply]
        have hL : AnalyticOnNhd ℝ
            (fun x => deriv (fun s => R'.coefficient sign (p / 11) x.1 s x.2.2) x.2.1) Ω := by
          refine hLjoint.congr hΩ ?_
          intro x hx
          have hinner : HasFDerivAt (fun s : ℝ => (s, x.2.2))
              (ContinuousLinearMap.inl ℝ ℝ ℝ) x.2.1 :=
            hasFDerivAt_prodMk_left x.2.1 x.2.2
          have houter : HasFDerivAt (fun z : ℝ × ℝ => (x.1, z))
              (ContinuousLinearMap.inr ℝ (Space a) (ℝ × ℝ)) (x.2.1, x.2.2) :=
            hasFDerivAt_prodMk_right x.1 (x.2.1, x.2.2)
          have hmap := houter.comp x.2.1 hinner
          have hcomp := (hf x hx).differentiableAt.hasFDerivAt.comp x.2.1 hmap
          symm
          change deriv
            (f ∘ (fun z : ℝ × ℝ => (x.1, z)) ∘ fun s : ℝ => (s, x.2.2)) x.2.1 = _
          rw [hcomp.hasDerivAt.deriv]
          simp [dL, ContinuousLinearMap.comp_apply]
        have hW : AnalyticOnNhd ℝ
            (fun x => deriv (fun s => R'.coefficient sign (p / 11) x.1 x.2.1 s) x.2.2) Ω := by
          refine hWjoint.congr hΩ ?_
          intro x hx
          have hinner : HasFDerivAt (fun s : ℝ => (x.2.1, s))
              (ContinuousLinearMap.inr ℝ ℝ ℝ) x.2.2 :=
            hasFDerivAt_prodMk_right x.2.1 x.2.2
          have houter : HasFDerivAt (fun z : ℝ × ℝ => (x.1, z))
              (ContinuousLinearMap.inr ℝ (Space a) (ℝ × ℝ)) (x.2.1, x.2.2) :=
            hasFDerivAt_prodMk_right x.1 (x.2.1, x.2.2)
          have hmap := houter.comp x.2.2 hinner
          have hcomp := (hf x hx).differentiableAt.hasFDerivAt.comp x.2.2 hmap
          symm
          change deriv
            (f ∘ (fun z : ℝ × ℝ => (x.1, z)) ∘ fun s : ℝ => (x.2.1, s)) x.2.2 = _
          rw [hcomp.hasDerivAt.deriv]
          simp [dW, ContinuousLinearMap.comp_apply]
        have hLmul : AnalyticOnNhd ℝ
            (fun x => (v.1 : ℂ) *
              deriv (fun s => R'.coefficient sign (p / 11) x.1 s x.2.2) x.2.1) Ω :=
          (analyticOnNhd_const : AnalyticOnNhd ℝ
            (fun _ : Space a × ℝ × ℝ => (v.1 : ℂ)) Ω).mul hL
        have hWmul : AnalyticOnNhd ℝ
            (fun x => (v.2.1 : ℂ) *
              deriv (fun s => R'.coefficient sign (p / 11) x.1 x.2.1 s) x.2.2) Ω :=
          (analyticOnNhd_const : AnalyticOnNhd ℝ
            (fun _ : Space a × ℝ × ℝ => (v.2.1 : ℂ)) Ω).mul hW
        exact (hB.add hLmul).add hWmul
      · simp only [if_neg hp]
        exact (analyticOnNhd_const : AnalyticOnNhd ℝ
          (fun _ : Space a × ℝ × ℝ =>
            mixedMonomialFactor (R'.monomial sign (p / 11)) v.1 v.2.1 (p % 11)) Ω).mul
          (hR' sign (p / 11))

end Hilbert16.MixedLayers
