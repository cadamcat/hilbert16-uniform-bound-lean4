import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
/-! # Analyticity of the passage parameters -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint

variable {S : AdditiveASpec}

/- Proof sketch. By `analyticAt_pi_iff` it suffices to treat each coordinate `i` of
`Fin.append (Fin.append X (fun _ => δ)) η`; split `i` with `Fin.addCases` twice
(`Fin.append_left`, `Fin.append_right`). Slow coordinate `j`: `χ j` (a projection, continuous
linear) times either `1` or `Complex.exp (-(e : ℂ) * Complex.log Q)`, analytic at `p` since
`Q = p.2.1 ∈ Complex.slitPlane` (`analyticAt_clog`, `AnalyticAt.cexp`); correction slot: the
projection `p.2.2.1`; parameter coordinates: projections of `p.2.2.2.2.2`. Projections are
continuous linear maps (`ContinuousLinearMap.analyticAt`). -/
/-- The passage parameters are analytic in the point where the outer clock is off
the negative ray. Source: `06-additive.tex:28–61`. -/
theorem analyticAt_passageParameters {p : ℂ × ℂ × AdditiveABoundedPoint S}
    (hQ : p.2.1 ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × AdditiveABoundedPoint S =>
      passageParameters S p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2) p := by
  letI : NormedAddCommGroup ℂ := NonUnitalNormedRing.toNormedAddCommGroup
  letI : NormedSpace ℂ ℂ := NormedAlgebra.toNormedSpace ℂ
  apply analyticAt_pi_iff.mpr
  intro i
  change AnalyticAt ℂ (fun p : ℂ × ℂ × AdditiveABoundedPoint S =>
    (Fin.append (Fin.append
      (fun j => p.2.2.2.1 j * if S.slow.exponent j < 0 then 1 else
        Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log p.2.1))
      (fun _ : Fin 1 => p.2.2.1))
      (fun j => p.2.2.2.2.2 j)) i) p
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]
      have hq : AnalyticAt ℂ (fun p : ℂ × ℂ × AdditiveABoundedPoint S => p.2.1) p := by
        exact analyticAt_fst.comp analyticAt_snd
      have hχ : AnalyticAt ℂ
          (fun p : ℂ × ℂ × AdditiveABoundedPoint S => p.2.2.2.1) p := by
        exact (analyticAt_fst.comp
          (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)))
      have hχj : AnalyticAt ℂ
          (fun p : ℂ × ℂ × AdditiveABoundedPoint S => p.2.2.2.1 j) p := by
        simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
          (AnalyticAt.comp
            (g := (ContinuousLinearMap.proj (R := ℂ) j :
              ComplexSpace S.slow.count →L[ℂ] ℂ))
            (f := fun p : ℂ × ℂ × AdditiveABoundedPoint S => p.2.2.2.1)
            ((ContinuousLinearMap.proj (R := ℂ) j :
              ComplexSpace S.slow.count →L[ℂ] ℂ).analyticAt (p.2.2.2.1)) hχ)
      by_cases he : S.slow.exponent j < 0
      · simpa [he] using hχj
      · have hlog : AnalyticAt ℂ
            (fun p : ℂ × ℂ × AdditiveABoundedPoint S => Complex.log p.2.1) p :=
          hq.clog hQ
        have hc : AnalyticAt ℂ
            (fun _ : ℂ × ℂ × AdditiveABoundedPoint S =>
              -((S.slow.exponent j : ℚ) : ℂ)) p := analyticAt_const
        have hexp : AnalyticAt ℂ
            (fun p : ℂ × ℂ × AdditiveABoundedPoint S =>
              Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log p.2.1)) p := by
          exact analyticAt_cexp.comp (hc.mul hlog)
        simp only [if_neg he]
        exact hχj.mul hexp
    · fin_cases j
      simp only [Fin.append_left, Fin.append_right]
      exact analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  · simp only [Fin.append_right]
    have hη : AnalyticAt ℂ
        (fun p : ℂ × ℂ × AdditiveABoundedPoint S => p.2.2.2.2.2) p := by
      simpa only [Function.comp_def] using
        (analyticAt_snd.comp (analyticAt_snd.comp
          (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))))
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
      (AnalyticAt.comp
        (g := (ContinuousLinearMap.proj (R := ℂ) j :
          ComplexSpace S.ordinaryDimension →L[ℂ] ℂ))
        (f := fun p : ℂ × ℂ × AdditiveABoundedPoint S => p.2.2.2.2.2)
        ((ContinuousLinearMap.proj (R := ℂ) j :
          ComplexSpace S.ordinaryDimension →L[ℂ] ℂ).analyticAt (p.2.2.2.2.2)) hη)

end Hilbert16.AdditiveA
