import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCentralPassage.Polygon
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. A finite conjunction of strict inequalities between functions continuous on `{q | q.1.1 ≠ 0}` (open), which
contains the set by the first clause (`‖L‖ > fastLower + 1 > 0`): `‖L‖`, `Real.log (‖L‖ + 2)`, real and imaginary parts of
`W / L * σ_k` and `W - W / L * (σ₁ + σ₂)`, `|Im σ_k|`, `Re σ_k`, `Re L`. Use `isOpen_lt` with `ContinuousOn` on the open set. -/
/-- Admissible configurations form an open set of clocks and offsets. -/
theorem isOpen_mixedFastPolygonOK (S : MixedSpec) :
    IsOpen {q : (ℂ × ℂ) × (ℂ × ℂ) | MixedFastPolygonOK S q.1.1 q.1.2 q.2} := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  rcases hq with ⟨hLbound, hact1, hact2, hactMid, htilt1, htilt2,
    hlong1, hlong2, hshort⟩
  have hL0 : q.1.1 ≠ 0 := by
    intro hzero
    have hnorm : ‖q.1.1‖ = 0 := by simp [hzero]
    rw [hnorm] at hLbound
    linarith [S.fastLower_positive]
  have hL : ContinuousAt (fun y : (ℂ × ℂ) × (ℂ × ℂ) => y.1.1) q :=
    (continuous_fst.comp continuous_fst).continuousAt
  have hW : ContinuousAt (fun y : (ℂ × ℂ) × (ℂ × ℂ) => y.1.2) q :=
    (continuous_snd.comp continuous_fst).continuousAt
  have hσ1 : ContinuousAt (fun y : (ℂ × ℂ) × (ℂ × ℂ) => y.2.1) q :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hσ2 : ContinuousAt (fun y : (ℂ × ℂ) × (ℂ × ℂ) => y.2.2) q :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hLnorm : ContinuousAt (fun y : (ℂ × ℂ) × (ℂ × ℂ) => ‖y.1.1‖) q :=
    continuous_norm.continuousAt.comp hL
  have hLre : ContinuousAt (fun y : (ℂ × ℂ) × (ℂ × ℂ) => y.1.1.re) q :=
    Complex.continuous_re.continuousAt.comp hL
  have hquot : ContinuousAt (fun y : (ℂ × ℂ) × (ℂ × ℂ) => y.1.2 / y.1.1) q :=
    hW.div hL hL0
  have hact1c : ContinuousAt
      (fun y : (ℂ × ℂ) × (ℂ × ℂ) => (y.1.2 / y.1.1 * y.2.1).re) q :=
    Complex.continuous_re.continuousAt.comp (hquot.mul hσ1)
  have hact2c : ContinuousAt
      (fun y : (ℂ × ℂ) × (ℂ × ℂ) => (y.1.2 / y.1.1 * y.2.2).re) q :=
    Complex.continuous_re.continuousAt.comp (hquot.mul hσ2)
  have hactMidc : ContinuousAt
      (fun y : (ℂ × ℂ) × (ℂ × ℂ) =>
        (y.1.2 - y.1.2 / y.1.1 * (y.2.1 + y.2.2)).re) q := by
    exact Complex.continuous_re.continuousAt.comp
      (hW.sub (hquot.mul (hσ1.add hσ2)))
  have hσ1re : ContinuousAt (fun y : (ℂ × ℂ) × (ℂ × ℂ) => y.2.1.re) q :=
    Complex.continuous_re.continuousAt.comp hσ1
  have hσ2re : ContinuousAt (fun y : (ℂ × ℂ) × (ℂ × ℂ) => y.2.2.re) q :=
    Complex.continuous_re.continuousAt.comp hσ2
  have hσ1imAbs : ContinuousAt (fun y : (ℂ × ℂ) × (ℂ × ℂ) => |y.2.1.im|) q :=
    continuous_abs.continuousAt.comp (Complex.continuous_im.continuousAt.comp hσ1)
  have hσ2imAbs : ContinuousAt (fun y : (ℂ × ℂ) × (ℂ × ℂ) => |y.2.2.im|) q :=
    continuous_abs.continuousAt.comp (Complex.continuous_im.continuousAt.comp hσ2)
  have hlogArg : ContinuousAt (fun y : (ℂ × ℂ) × (ℂ × ℂ) => ‖y.1.1‖ + 2) q :=
    hLnorm.add continuousAt_const
  have hlogArg0 : ‖q.1.1‖ + 2 ≠ 0 := by positivity
  have hlog : ContinuousAt
      (fun y : (ℂ × ℂ) × (ℂ × ℂ) => Real.log (‖y.1.1‖ + 2)) q :=
    hlogArg.log hlogArg0
  have he1 : ∀ᶠ y : (ℂ × ℂ) × (ℂ × ℂ) in nhds q, S.fastLower + 1 < ‖y.1.1‖ :=
    continuousAt_const.eventually_lt hLnorm hLbound
  have he2 : ∀ᶠ y : (ℂ × ℂ) × (ℂ × ℂ) in nhds q, 0 < (y.1.2 / y.1.1 * y.2.1).re :=
    continuousAt_const.eventually_lt hact1c hact1
  have he3 : ∀ᶠ y : (ℂ × ℂ) × (ℂ × ℂ) in nhds q, 0 < (y.1.2 / y.1.1 * y.2.2).re :=
    continuousAt_const.eventually_lt hact2c hact2
  have he4 : ∀ᶠ y : (ℂ × ℂ) × (ℂ × ℂ) in nhds q,
      0 < (y.1.2 - y.1.2 / y.1.1 * (y.2.1 + y.2.2)).re :=
    continuousAt_const.eventually_lt hactMidc hactMid
  have he5 : ∀ᶠ y : (ℂ × ℂ) × (ℂ × ℂ) in nhds q, 2 * |y.2.1.im| < y.2.1.re :=
    (continuousAt_const.mul hσ1imAbs).eventually_lt hσ1re htilt1
  have he6 : ∀ᶠ y : (ℂ × ℂ) × (ℂ × ℂ) in nhds q, 2 * |y.2.2.im| < y.2.2.re :=
    (continuousAt_const.mul hσ2imAbs).eventually_lt hσ2re htilt2
  have hlogBound : ContinuousAt
      (fun y : (ℂ × ℂ) × (ℂ × ℂ) => 4 / S.fastLower * Real.log (‖y.1.1‖ + 2)) q :=
    continuousAt_const.mul hlog
  have he7 : ∀ᶠ y : (ℂ × ℂ) × (ℂ × ℂ) in nhds q,
      4 / S.fastLower * Real.log (‖y.1.1‖ + 2) < y.2.1.re :=
    hlogBound.eventually_lt hσ1re hlong1
  have he8 : ∀ᶠ y : (ℂ × ℂ) × (ℂ × ℂ) in nhds q,
      4 / S.fastLower * Real.log (‖y.1.1‖ + 2) < y.2.2.re :=
    hlogBound.eventually_lt hσ2re hlong2
  have he9 : ∀ᶠ y : (ℂ × ℂ) × (ℂ × ℂ) in nhds q,
      2 * (y.2.1.re + y.2.2.re) < y.1.1.re :=
    (continuousAt_const.mul (hσ1re.add hσ2re)).eventually_lt hLre hshort
  filter_upwards [he1, he2, he3, he4, he5, he6, he7, he8, he9]
    with y hy1 hy2 hy3 hy4 hy5 hy6 hy7 hy8 hy9
  exact ⟨hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9⟩

end Hilbert16.MixedLayers
