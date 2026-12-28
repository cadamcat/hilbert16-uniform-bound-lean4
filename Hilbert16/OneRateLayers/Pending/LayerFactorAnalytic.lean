import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# The ordinary factors of a layer presentation are holomorphic
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : LayerCertificate K S} {E : FlagChartExtension D}

/- Proof sketch. Unfold `layerFactor` and split the `if`s. Each branch is `Complex.exp` of a sum of
`E.background · l` (analytic on `E.domain ⊇ Y.ordinaryDomain`, `E.background_analytic`) and
`Y.clock.value` (analytic on `Y.clock.domain ⊇ Y.ordinaryDomain`, `Y.clock.analytic`), possibly divided by
the constant `layerLeadCoeff A`. `Y.ordinaryDomain = E.domain ∩ Y.clock.domain ∩ ⋂ j, ...`; use
`AnalyticOnNhd.mono`, `.cexp`, `.sub`, `.neg`, `.div_const`. -/
/-- The ordinary factors of the small arguments are holomorphic on the chart data's domain.
Source: `07-regular.tex:436–447`. -/
theorem analyticOnNhd_layerFactor {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (t : Fin (m + 3)) : AnalyticOnNhd ℂ (layerFactor Y t) Y.ordinaryDomain := by
  classical
  have hopen : IsOpen Y.ordinaryDomain := by
    unfold LayerChartData.ordinaryDomain
    refine (E.domain_open.inter Y.clock.domain_open).inter ?_
    exact isOpen_iInter_of_finite fun j => (Y.bounded j).domain_open
  have hdomE : Y.ordinaryDomain ⊆ E.domain := by
    intro _ hw
    unfold LayerChartData.ordinaryDomain at hw
    exact hw.1.1
  have hdomC : Y.ordinaryDomain ⊆ Y.clock.domain := by
    intro _ hw
    unfold LayerChartData.ordinaryDomain at hw
    exact hw.1.2
  have hBg (l : Fin m) : AnalyticOnNhd ℂ (fun w => E.background w l) Y.ordinaryDomain :=
    (E.background_analytic l).mono hdomE
  have hClock : AnalyticOnNhd ℂ Y.clock.value Y.ordinaryDomain :=
    Y.clock.analytic.mono hdomC
  have hZeta : AnalyticOnNhd ℂ (fun w => Complex.exp (-Y.clock.value w)) Y.ordinaryDomain :=
    hClock.neg.cexp
  have hProd : AnalyticOnNhd ℂ
      (fun w => Complex.exp (E.background w (layerLeadNode A) - Y.clock.value w))
      Y.ordinaryDomain :=
    ((hBg (layerLeadNode A)).sub hClock).cexp
  have hInv : AnalyticOnNhd ℂ
      (fun w => Complex.exp (-E.background w (layerLeadNode A)) / (layerLeadCoeff A : ℂ))
      Y.ordinaryDomain :=
    (hBg (layerLeadNode A)).neg.cexp.div_const
  by_cases h0 : t.val = 0
  · refine hZeta.congr hopen ?_
    intro w _
    unfold layerFactor
    exact (ite_eq_left h0).symm
  · by_cases h1 : t.val = 1
    · refine hProd.congr hopen ?_
      intro w _
      unfold layerFactor
      rw [ite_eq_right h0]
      exact (ite_eq_left h1).symm
    · by_cases h2 : t.val = 2
      · refine hInv.congr hopen ?_
        intro w _
        unfold layerFactor
        rw [ite_eq_right h0, ite_eq_right h1]
        exact (ite_eq_left h2).symm
      · by_cases h3 : 3 ≤ t.val
        · by_cases h4 : LayerRatioUsed A (layerRatioNode t h3)
          · have hRatio : AnalyticOnNhd ℂ
                (fun w => Complex.exp (E.background w (layerRatioNode t h3) -
                  E.background w (layerLeadNode A))) Y.ordinaryDomain :=
              ((hBg (layerRatioNode t h3)).sub (hBg (layerLeadNode A))).cexp
            refine hRatio.congr hopen ?_
            intro w _
            unfold layerFactor
            rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, dite_eq_left h3]
            exact (ite_eq_left h4).symm
          · refine hZeta.congr hopen ?_
            intro w _
            unfold layerFactor
            rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, dite_eq_left h3]
            exact (ite_eq_right h4).symm
        · refine hZeta.congr hopen ?_
          intro w _
          unfold layerFactor
          rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, dite_eq_right h3]

end Hilbert16.OneRateLayers
