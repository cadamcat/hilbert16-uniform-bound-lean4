import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Jets along a word, in the layout directions, of a function holomorphic jointly in a parameter and the clocks and
coefficient point, are holomorphic jointly in both. Source: `08-mixed.tex:1130–1135`. -/
theorem analyticOnNhd_mixedOutputJet_param {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (C : MixedCertificate K S) (word : List (Fin a))
    {F : X × ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ} {U : Set (X × ((ℂ × ℂ) × MixedCoefficientPoint S))}
    (hU : IsOpen U) (hF : AnalyticOnNhd ℂ F U) :
    AnalyticOnNhd ℂ (fun q : X × ((ℂ × ℂ) × MixedCoefficientPoint S) =>
      mixedOutputJet C (fun v => F (q.1, v)) word q.2) U := by
  induction word with
  | nil => exact hF
  | cons j rest ih =>
      let G : X × ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ := fun q =>
        mixedOutputJet C (fun v => F (q.1, v)) rest q.2
      have hG : AnalyticOnNhd ℂ G U := ih
      have hderiv : AnalyticOnNhd ℂ (fderiv ℂ G) U := hG.fderiv_of_isOpen hU
      let e := mixedDirection (C.layout (Pi.single j 1))
      have happly : AnalyticOnNhd ℂ
          ((ContinuousLinearMap.apply ℂ ℂ (0, e)) ∘ (fderiv ℂ G)) U :=
        (ContinuousLinearMap.apply ℂ ℂ (0, e)).comp_analyticOnNhd hderiv
      have heq : ((ContinuousLinearMap.apply ℂ ℂ (0, e)) ∘ (fderiv ℂ G)) =
          (fun q => fderiv ℂ G q (0, e)) := rfl
      rw [heq] at happly
      refine happly.congr hU (fun q hq => ?_)
      have hGdiff : DifferentiableAt ℂ G q := (hG q hq).differentiableAt
      have hmap : HasFDerivAt (fun v : (ℂ × ℂ) × MixedCoefficientPoint S => (q.1, v))
          (ContinuousLinearMap.inr ℂ X ((ℂ × ℂ) × MixedCoefficientPoint S)) q.2 :=
        hasFDerivAt_prodMk_right q.1 q.2
      have hcomp : HasFDerivAt (fun v => G (q.1, v))
          ((fderiv ℂ G q).comp
            (ContinuousLinearMap.inr ℂ X ((ℂ × ℂ) × MixedCoefficientPoint S))) q.2 :=
        (by
          convert hGdiff.hasFDerivAt.comp q.2 hmap using 1 <;> rfl)
      simp only [mixedOutputJet]
      symm
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L => L e) hcomp.fderiv

end Hilbert16.MixedLayers
