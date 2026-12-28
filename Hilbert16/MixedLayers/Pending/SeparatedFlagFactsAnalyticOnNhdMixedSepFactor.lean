import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S} {E : FlagChartExtension D}

/- Proof sketch. Exponentials of holomorphic chart backgrounds and clock remainders on the ordinary domain, divided by constants
(`analyticOnNhd_mixedFactor`-type; the zero branches are constant). -/
theorem analyticOnNhd_mixedSepFactor {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (c₀ ν : ℝ) (Q : ℕ)
    (dec : Fin Q → ℚ × ℕ × ℕ) (t : Fin (Q + 2 * m + 2)) :
    AnalyticOnNhd ℂ (mixedSepFactor Y c₀ ν Q dec t) Y.ordinaryDomain := by
  classical
  have hopen : IsOpen Y.ordinaryDomain := by
    unfold MixedChartData.ordinaryDomain
    refine ((E.domain_open.inter (Y.clock 0).domain_open).inter
      (Y.clock 1).domain_open).inter ?_
    exact isOpen_iInter_of_finite fun j => (Y.bounded j).domain_open
  have hdomE : Y.ordinaryDomain ⊆ E.domain := by
    intro w hw
    exact hw.1.1.1
  have hdom0 : Y.ordinaryDomain ⊆ (Y.clock 0).domain := by
    intro w hw
    exact hw.1.1.2
  have hdom1 : Y.ordinaryDomain ⊆ (Y.clock 1).domain := by
    intro w hw
    exact hw.1.2
  have hBg (l : Fin m) :
      AnalyticOnNhd ℂ (fun w => E.background w l) Y.ordinaryDomain :=
    (E.background_analytic l).mono hdomE
  have hClock0 : AnalyticOnNhd ℂ (Y.clock 0).value Y.ordinaryDomain :=
    (Y.clock 0).analytic.mono hdom0
  have hClock1 : AnalyticOnNhd ℂ (Y.clock 1).value Y.ordinaryDomain :=
    (Y.clock 1).analytic.mono hdom1
  have hDet : AnalyticOnNhd ℂ (mixedSepDetuningOrdinary Y c₀) Y.ordinaryDomain := by
    change AnalyticOnNhd ℂ
      (fun w => (Y.clock 1).value w - (c₀ : ℂ) * (Y.clock 0).value w) Y.ordinaryDomain
    exact hClock1.sub
      ((analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ComplexSpace n => (c₀ : ℂ))
        Y.ordinaryDomain).mul hClock0)
  have hInvLead : AnalyticOnNhd ℂ
      (fun w => Complex.exp (-E.background w (mixedLeadNode A)) /
        (mixedLeadCoeff A : ℂ)) Y.ordinaryDomain :=
    (hBg (mixedLeadNode A)).neg.cexp.div_const
  have hInvDet : AnalyticOnNhd ℂ
      (fun w => Complex.exp (-E.background w (mixedDetuningNode A c₀)) /
        (mixedDetuningLeadCoeff A c₀ : ℂ)) Y.ordinaryDomain :=
    (hBg (mixedDetuningNode A c₀)).neg.cexp.div_const
  by_cases ht : t.val < Q
  · by_cases hν : ν = 0
    · refine (analyticOnNhd_const : AnalyticOnNhd ℂ
        (fun _ : ComplexSpace n => (0 : ℂ)) Y.ordinaryDomain).congr hopen ?_
      intro w _
      simp [mixedSepFactor, ht, hν]
    · let j : Fin Q := ⟨t.val, ht⟩
      have hBgDiff : AnalyticOnNhd ℂ
          (fun w => E.background w (mixedLeadNode A) -
            E.background w (mixedDetuningNode A c₀)) Y.ordinaryDomain :=
        (hBg (mixedLeadNode A)).sub (hBg (mixedDetuningNode A c₀))
      have hArg : AnalyticOnNhd ℂ
          (fun w => ((dec j).2.1 : ℂ) * E.background w (mixedLeadNode A) +
            ((dec j).2.2 : ℂ) *
              (E.background w (mixedLeadNode A) - E.background w (mixedDetuningNode A c₀)) -
            (ν : ℂ) * (Y.clock 0).value w -
              (((dec j).1 : ℚ) : ℂ) * mixedSepDetuningOrdinary Y c₀ w)
          Y.ordinaryDomain := by
        have hA : AnalyticOnNhd ℂ
            (fun w => ((dec j).2.1 : ℂ) * E.background w (mixedLeadNode A))
            Y.ordinaryDomain :=
          (analyticOnNhd_const : AnalyticOnNhd ℂ
            (fun _ : ComplexSpace n => ((dec j).2.1 : ℂ)) Y.ordinaryDomain).mul
              (hBg (mixedLeadNode A))
        have hB : AnalyticOnNhd ℂ
            (fun w => ((dec j).2.2 : ℂ) *
              (E.background w (mixedLeadNode A) - E.background w (mixedDetuningNode A c₀)))
            Y.ordinaryDomain :=
          (analyticOnNhd_const : AnalyticOnNhd ℂ
            (fun _ : ComplexSpace n => ((dec j).2.2 : ℂ)) Y.ordinaryDomain).mul hBgDiff
        have hC : AnalyticOnNhd ℂ
            (fun w => (ν : ℂ) * (Y.clock 0).value w) Y.ordinaryDomain :=
          (analyticOnNhd_const : AnalyticOnNhd ℂ
            (fun _ : ComplexSpace n => (ν : ℂ)) Y.ordinaryDomain).mul hClock0
        have hD : AnalyticOnNhd ℂ
            (fun w => (((dec j).1 : ℚ) : ℂ) * mixedSepDetuningOrdinary Y c₀ w)
            Y.ordinaryDomain :=
          (analyticOnNhd_const : AnalyticOnNhd ℂ
            (fun _ : ComplexSpace n => (((dec j).1 : ℚ) : ℂ)) Y.ordinaryDomain).mul hDet
        exact ((hA.add hB).sub hC).sub hD
      refine hArg.cexp.congr hopen ?_
      intro w _
      simp [mixedSepFactor, ht, hν, j]
  · by_cases hQ : t.val = Q
    · refine hInvLead.congr hopen ?_
      intro w _
      simp [mixedSepFactor, ht, hQ]
    · by_cases hMid : t.val < Q + 1 + m
      · by_cases hRatio : (mixedLeadNode A).val < t.val - (Q + 1)
        · let l : Fin m := ⟨t.val - (Q + 1), by omega⟩
          have hRatioAnalytic : AnalyticOnNhd ℂ
              (fun w => Complex.exp (E.background w l - E.background w (mixedLeadNode A)))
              Y.ordinaryDomain :=
            ((hBg l).sub (hBg (mixedLeadNode A))).cexp
          refine hRatioAnalytic.congr hopen ?_
          intro w _
          simp [mixedSepFactor, ht, hQ, hMid, hRatio, l]
        · refine (analyticOnNhd_const : AnalyticOnNhd ℂ
            (fun _ : ComplexSpace n => (0 : ℂ)) Y.ordinaryDomain).congr hopen ?_
          intro w _
          simp [mixedSepFactor, ht, hQ, hMid, hRatio]
      · by_cases hDetIndex : t.val = Q + 1 + m
        · refine hInvDet.congr hopen ?_
          intro w _
          have hnotLt : ¬ Q + 1 + m < Q := by omega
          have hnotEq : ¬ Q + 1 + m = Q := by omega
          simp [mixedSepFactor, hDetIndex, hnotLt, hnotEq]
        · by_cases hTail : t.val < Q + 2 + 2 * m
          · by_cases hTailRatio : (mixedDetuningNode A c₀).val < t.val - (Q + 2 + m)
            · let l : Fin m := ⟨t.val - (Q + 2 + m), by omega⟩
              have hRatioAnalytic : AnalyticOnNhd ℂ
                  (fun w => Complex.exp
                    (E.background w l - E.background w (mixedDetuningNode A c₀)))
                  Y.ordinaryDomain :=
                ((hBg l).sub (hBg (mixedDetuningNode A c₀))).cexp
              refine hRatioAnalytic.congr hopen ?_
              intro w _
              simp [mixedSepFactor, ht, hQ, hMid, hDetIndex, hTail, hTailRatio, l]
            · refine (analyticOnNhd_const : AnalyticOnNhd ℂ
                (fun _ : ComplexSpace n => (0 : ℂ)) Y.ordinaryDomain).congr hopen ?_
              intro w _
              simp [mixedSepFactor, ht, hQ, hMid, hDetIndex, hTail, hTailRatio]
          · refine (analyticOnNhd_const : AnalyticOnNhd ℂ
              (fun _ : ComplexSpace n => (0 : ℂ)) Y.ordinaryDomain).congr hopen ?_
            intro w _
            simp [mixedSepFactor, ht, hQ, hMid, hDetIndex, hTail]

end Hilbert16.MixedLayers
