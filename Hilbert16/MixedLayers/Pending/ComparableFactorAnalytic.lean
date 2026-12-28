import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Analyticity of the factors of the comparable mixed presentation
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S} {E : FlagChartExtension D}

/- Proof sketch. Exponentials of holomorphic chart backgrounds and clock remainders on the ordinary domain
(`FlagChartExtension.background_analytic`-type field, `(Y.clock 0).analytic`); division by `A_L > 0`. -/
theorem analyticOnNhd_mixedFactor {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (ν : ℝ) (P : ℕ)
    (t : Fin (P + m + 2)) : AnalyticOnNhd ℂ (mixedFactor Y ν P t) Y.ordinaryDomain := by
  classical
  have htlt : t.val < P + m + 2 := t.isLt
  have hopen : IsOpen Y.ordinaryDomain := by
    unfold MixedChartData.ordinaryDomain
    refine ((E.domain_open.inter (Y.clock 0).domain_open).inter
      (Y.clock 1).domain_open).inter ?_
    exact isOpen_iInter_of_finite fun j => (Y.bounded j).domain_open
  have hdomE : Y.ordinaryDomain ⊆ E.domain := fun w hw => hw.1.1.1
  have hdom0 : Y.ordinaryDomain ⊆ (Y.clock 0).domain := fun w hw => hw.1.1.2
  have hBg (l : Fin m) : AnalyticOnNhd ℂ (fun w => E.background w l) Y.ordinaryDomain :=
    (E.background_analytic l).mono hdomE
  have hClock0 : AnalyticOnNhd ℂ (Y.clock 0).value Y.ordinaryDomain :=
    (Y.clock 0).analytic.mono hdom0
  have hConst (c : ℂ) : AnalyticOnNhd ℂ (fun _ : ComplexSpace n => c) Y.ordinaryDomain :=
    analyticOnNhd_const
  have hNuClock : AnalyticOnNhd ℂ (fun w => (ν : ℂ) * (Y.clock 0).value w) Y.ordinaryDomain :=
    (hConst (ν : ℂ)).mul hClock0
  have hNegNuClock : AnalyticOnNhd ℂ (fun w => -(ν : ℂ) * (Y.clock 0).value w) Y.ordinaryDomain :=
    (hConst (-(ν : ℂ))).mul hClock0
  by_cases hP : t.val ≤ P
  · by_cases hν : ν = 0
    · refine (hConst 0).congr hopen ?_
      intro w _
      simp [mixedFactor, hP, hν]
    · have hExp : AnalyticOnNhd ℂ (fun w => (t.val : ℂ) * E.background w (mixedLeadNode A)
          - (ν : ℂ) * (Y.clock 0).value w) Y.ordinaryDomain :=
        ((hConst (t.val : ℂ)).mul (hBg (mixedLeadNode A))).sub hNuClock
      refine hExp.cexp.congr hopen ?_
      intro w _
      simp [mixedFactor, hP, hν]
  · by_cases hP1 : t.val = P + 1
    · have hLead : AnalyticOnNhd ℂ
          (fun w => Complex.exp (-E.background w (mixedLeadNode A)) / (mixedLeadCoeff A : ℂ))
          Y.ordinaryDomain :=
        (hBg (mixedLeadNode A)).neg.cexp.div_const
      refine hLead.congr hopen ?_
      intro w _
      simp [mixedFactor, hP1]
    · by_cases hP2 : P + 2 ≤ t.val
      · by_cases hUsed : MixedRatioUsed A ⟨t.val - (P + 2), by omega⟩
        · have hRatio : AnalyticOnNhd ℂ (fun w => Complex.exp
              (E.background w ⟨t.val - (P + 2), by omega⟩ - E.background w (mixedLeadNode A)))
              Y.ordinaryDomain :=
            ((hBg ⟨t.val - (P + 2), by omega⟩).sub (hBg (mixedLeadNode A))).cexp
          refine hRatio.congr hopen ?_
          intro w _
          simp [mixedFactor, hP, hP1, hP2, hUsed]
        · refine hNegNuClock.cexp.congr hopen ?_
          intro w _
          simp [mixedFactor, hP, hP1, hP2, hUsed]
      · refine hNegNuClock.cexp.congr hopen ?_
        intro w _
        simp [mixedFactor, hP, hP1, hP2]

end Hilbert16.MixedLayers
