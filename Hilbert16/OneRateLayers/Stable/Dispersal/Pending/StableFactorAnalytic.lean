import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.LayerFactorAnalytic
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
/-!
# The ordinary factors of a stable presentation are holomorphic

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S} {E : FlagChartExtension D}

/- Proof sketch. Unfold `stableFactor` and split the `if`s. Each branch is `Complex.exp` of a sum of
`E.background · l` (analytic on `E.domain ⊇ Y.ordinaryDomain`, `E.background_analytic`) and
`Y.clock.value` (analytic on `Y.clock.domain ⊇ Y.ordinaryDomain`, `Y.clock.analytic`), possibly divided by
the constant `stableLeadCoeff A`. `Y.ordinaryDomain = E.domain ∩ Y.clock.domain ∩ ⋂ j, ...`; use
`AnalyticOnNhd.mono`, `.cexp`, `.sub`, `.neg`, `.div_const`. -/
/-- The ordinary factors of the small arguments are holomorphic on the chart data's domain.
Source: `07-regular.tex:436–447`. -/
theorem analyticOnNhd_stableFactor {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E)
    (t : Fin (m + 3)) : AnalyticOnNhd ℂ (stableFactor Y t) Y.ordinaryDomain := by
  classical
  have hopen : IsOpen Y.ordinaryDomain := by
    unfold StableChartData.ordinaryDomain
    refine (E.domain_open.inter Y.clock.domain_open).inter ?_
    exact isOpen_iInter_of_finite fun j => (Y.bounded j).domain_open
  have hdomE : Y.ordinaryDomain ⊆ E.domain := by
    intro _ hw
    unfold StableChartData.ordinaryDomain at hw
    exact hw.1.1
  have hdomC : Y.ordinaryDomain ⊆ Y.clock.domain := by
    intro _ hw
    unfold StableChartData.ordinaryDomain at hw
    exact hw.1.2
  have hBg (l : Fin m) : AnalyticOnNhd ℂ (fun w => E.background w l) Y.ordinaryDomain :=
    (E.background_analytic l).mono hdomE
  have hClock : AnalyticOnNhd ℂ Y.clock.value Y.ordinaryDomain :=
    Y.clock.analytic.mono hdomC
  have hZeta : AnalyticOnNhd ℂ (fun w => Complex.exp (-Y.clock.value w)) Y.ordinaryDomain :=
    hClock.neg.cexp
  have hProd : AnalyticOnNhd ℂ
      (fun w => Complex.exp (E.background w (stableLeadNode A) - Y.clock.value w))
      Y.ordinaryDomain :=
    ((hBg (stableLeadNode A)).sub hClock).cexp
  have hInv : AnalyticOnNhd ℂ
      (fun w => Complex.exp (-E.background w (stableLeadNode A)) / (stableLeadCoeff A : ℂ))
      Y.ordinaryDomain :=
    (hBg (stableLeadNode A)).neg.cexp.div_const
  by_cases h0 : t.val = 0
  · refine hZeta.congr hopen ?_
    intro w _
    unfold stableFactor
    exact (ite_eq_left h0).symm
  · by_cases h1 : t.val = 1
    · refine hProd.congr hopen ?_
      intro w _
      unfold stableFactor
      rw [ite_eq_right h0]
      exact (ite_eq_left h1).symm
    · by_cases h2 : t.val = 2
      · refine hInv.congr hopen ?_
        intro w _
        unfold stableFactor
        rw [ite_eq_right h0, ite_eq_right h1]
        exact (ite_eq_left h2).symm
      · by_cases h3 : 3 ≤ t.val
        · by_cases h4 : StableRatioUsed A (stableRatioNode t h3)
          · have hRatio : AnalyticOnNhd ℂ
                (fun w => Complex.exp (E.background w (stableRatioNode t h3) -
                  E.background w (stableLeadNode A))) Y.ordinaryDomain :=
              ((hBg (stableRatioNode t h3)).sub (hBg (stableLeadNode A))).cexp
            refine hRatio.congr hopen ?_
            intro w _
            unfold stableFactor
            rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, dite_eq_left h3]
            exact (ite_eq_left h4).symm
          · refine hZeta.congr hopen ?_
            intro w _
            unfold stableFactor
            rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, dite_eq_left h3]
            exact (ite_eq_right h4).symm
        · refine hZeta.congr hopen ?_
          intro w _
          unfold stableFactor
          rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, dite_eq_right h3]

end Hilbert16.OneRateLayers
