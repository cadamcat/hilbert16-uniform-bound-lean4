import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.PowerAnnuli.LayerLarge.FieldDefs
import Hilbert16.TerminalModels.ComplexActionProfiles
import Hilbert16.TerminalModels.ComplexActionTime
/-!
# Residual layer field: `lyValue_analytic`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalModels

variable {k r : ℕ}

/- Proof sketch. At `w ∈ lyDomain G a b σ`: `lyAct σ` is analytic (coordinate projections,
`innerTime` affine); `lyAct σ w ∈ complexActionProfileDomain ⊆ complexActionTimeDomain`, so
`lyRatio σ` is analytic at `w` (`analyticOnNhd_complexActionTime` composed), and so are the start
and end profiles (`analyticOnNhd_complexActionStartProfile`, `...EndProfile`), `lyδ / lyRatio`
(`lyRatio` has real part `> 1/2`, `complexActionTime_halfPlane`) and `lyFactor` (divisor
`complexActionTime_divisor`). Hence `lyMap`, `lyMap0` are analytic (`mkArgC`, `Fin.snoc`
coordinatewise: `AnalyticAt.pi`), and `G.value ∘ lyMap`, `G.value ∘ lyMap0` are analytic by
`G.analytic` at the domain points `lyMap a b σ w`, `lyMap0 a b σ w`. -/

private theorem lyCoord_analytic (i : Fin (1 + r + r + 1 + lyDim k r))
    (w : LyArg k r) : AnalyticAt ℂ (fun w : LyArg k r => w i) w :=
  (ContinuousLinearMap.proj i : LyArg k r →L[ℂ] ℂ).analyticAt w

private theorem lyEta_analyticAt (w : LyArg k r) :
    AnalyticAt ℂ (lyEta (k := k) (r := r)) w := by
  refine AnalyticAt.pi fun i => ?_
  unfold lyEta
  exact lyCoord_analytic _ _

private theorem lyO_analyticAt (w : LyArg k r) :
    AnalyticAt ℂ (lyO (k := k) (r := r)) w := by
  refine AnalyticAt.pi fun i => ?_
  change AnalyticAt ℂ (fun w : LyArg k r =>
    lyEta w (Fin.castAdd 1 (Fin.castAdd (r + 1) i))) w
  exact (analyticAt_pi_iff.mp (lyEta_analyticAt w)) _

private theorem lyY_analyticAt (w : LyArg k r) :
    AnalyticAt ℂ (lyY (k := k) (r := r)) w := by
  refine AnalyticAt.pi fun i => ?_
  change AnalyticAt ℂ (fun w : LyArg k r =>
    lyEta w (Fin.castAdd 1 (Fin.natAdd k (Fin.castSucc i)))) w
  exact (analyticAt_pi_iff.mp (lyEta_analyticAt w)) _

private theorem lyE_analyticAt (w : LyArg k r) :
    AnalyticAt ℂ (lyE (k := k) (r := r)) w := by
  refine AnalyticAt.pi fun i => ?_
  unfold lyE
  exact lyCoord_analytic _ _

private theorem lyH_analyticAt (w : LyArg k r) :
    AnalyticAt ℂ (lyH (k := k) (r := r)) w := by
  refine AnalyticAt.pi fun i => ?_
  unfold lyH
  exact lyCoord_analytic _ _

private theorem lyT_analyticAt (w : LyArg k r) :
    AnalyticAt ℂ (lyT (k := k) (r := r)) w := by
  unfold lyT
  exact lyCoord_analytic _ _

private theorem lyZ_analyticAt (w : LyArg k r) :
    AnalyticAt ℂ (lyZ (k := k) (r := r)) w := by
  unfold lyZ
  exact lyCoord_analytic _ _

private theorem lyDelta_analyticAt (w : LyArg k r) :
    AnalyticAt ℂ (lyδ (k := k) (r := r)) w := by
  change AnalyticAt ℂ (fun w : LyArg k r =>
    lyEta w (Fin.castAdd 1 (Fin.natAdd k (Fin.last r)))) w
  exact (analyticAt_pi_iff.mp (lyEta_analyticAt w)) _

private theorem lyM_analyticAt (w : LyArg k r) :
    AnalyticAt ℂ (lyM (k := k) (r := r)) w := by
  unfold lyM lyEta
  exact lyCoord_analytic _ _

private theorem lyAct_analyticAt (σ : Bool) (w : LyArg k r) :
    AnalyticAt ℂ (lyAct (k := k) (r := r) σ) w := by
  have hδ := lyDelta_analyticAt w
  have hM := lyM_analyticAt w
  have ht := lyT_analyticAt w
  have hi : AnalyticAt ℂ (fun w : LyArg k r => innerTime σ (lyT w)) w := by
    cases σ with
    | false =>
        change AnalyticAt ℂ (fun w : LyArg k r => 1 - lyT w) w
        exact analyticAt_const.sub ht
    | true =>
        change AnalyticAt ℂ (fun w : LyArg k r => lyT w) w
        exact ht
  change AnalyticAt ℂ (fun w : LyArg k r => ((lyδ w, lyM w), innerTime σ (lyT w))) w
  exact (hδ.prod hM).prod hi

private theorem lyRatio_analyticAt (σ : Bool) (w : LyArg k r)
    (hw : lyAct σ w ∈ complexActionProfileDomain) :
    AnalyticAt ℂ (lyRatio (k := k) (r := r) σ) w := by
  have hact := lyAct_analyticAt σ w
  change AnalyticAt ℂ (fun w : LyArg k r => complexActionTime (lyAct σ w)) w
  exact (analyticOnNhd_complexActionTime (lyAct σ w) hw.1.1).comp hact

private theorem lyStartProfile_analyticAt (σ : Bool) (q : ℝ) (w : LyArg k r)
    (hw : lyAct σ w ∈ complexActionProfileDomain) :
    AnalyticAt ℂ (fun w : LyArg k r => complexActionStartProfile q (lyAct σ w)) w := by
  have hact := lyAct_analyticAt σ w
  exact (analyticOnNhd_complexActionStartProfile q _ hw.1.1).comp hact

private theorem lyEndProfile_analyticAt (σ : Bool) (q : ℝ) (w : LyArg k r)
    (hw : lyAct σ w ∈ complexActionProfileDomain) :
    AnalyticAt ℂ (fun w : LyArg k r => complexActionEndProfile q (lyAct σ w)) w := by
  have hact := lyAct_analyticAt σ w
  exact (analyticOnNhd_complexActionEndProfile q _ hw).comp hact

private theorem lyLeftPow_analyticAt (σ : Bool) (q : ℝ) (w : LyArg k r)
    (hw : lyAct σ w ∈ complexActionProfileDomain) :
    AnalyticAt ℂ (fun w : LyArg k r => lyLeftPow (k := k) (r := r) σ q w) w := by
  cases σ with
  | false =>
      simpa [lyLeftPow] using lyEndProfile_analyticAt false q w hw
  | true =>
      simpa [lyLeftPow] using lyStartProfile_analyticAt true q w hw

private theorem lyRightPow_analyticAt (σ : Bool) (q : ℝ) (w : LyArg k r)
    (hw : lyAct σ w ∈ complexActionProfileDomain) :
    AnalyticAt ℂ (fun w : LyArg k r => lyRightPow (k := k) (r := r) σ q w) w := by
  cases σ with
  | false =>
      simpa [lyRightPow] using lyStartProfile_analyticAt false q w hw
  | true =>
      simpa [lyRightPow] using lyEndProfile_analyticAt true q w hw

private theorem lyFactor_analyticAt (σ : Bool) (w : LyArg k r)
    (hw : lyAct σ w ∈ complexActionProfileDomain) :
    AnalyticAt ℂ (lyFactor (k := k) (r := r) σ) w := by
  have hact := lyAct_analyticAt σ w
  have hy := lyRatio_analyticAt σ w hw
  have hδ := lyDelta_analyticAt w
  have hne : lyRatio σ w + lyδ w ≠ 0 := by
    simpa [lyRatio, lyAct] using
      complexActionTime_divisor (lyAct σ w) hw.1.1
  change AnalyticAt ℂ (fun w : LyArg k r =>
    complexActionTime (lyAct σ w) /
      (complexActionTime (lyAct σ w) + lyδ w)) w
  exact hy.div (hy.add hδ) hne

private theorem lySlots_analyticAt (a b : Fin r → ℚ) (σ : Bool) (w : LyArg k r)
    (hw : lyAct σ w ∈ complexActionProfileDomain) :
    AnalyticAt ℂ (lySlots (k := k) (r := r) a b σ) w := by
  have hY := lyY_analyticAt w
  have hE := lyE_analyticAt w
  have hH := lyH_analyticAt w
  have hδ := lyDelta_analyticAt w
  have hy := lyRatio_analyticAt σ w hw
  have hy_ne : lyRatio σ w ≠ 0 := by
    have hp := complexActionTime_halfPlane (lyAct σ w) hw.1.1
    change (1 / 2 : ℝ) < (lyRatio σ w).re at hp
    intro h
    rw [h] at hp
    norm_num at hp
  refine AnalyticAt.pi fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [lySlots, Fin.snoc_last]
    exact hδ.div hy hy_ne
  · simp only [lySlots, Fin.snoc_castSucc]
    by_cases hb : b j = 0
    · simp only [if_pos hb]
      exact (analyticAt_pi_iff.mp hY j).mul
        (lyStartProfile_analyticAt σ (a j) w hw)
    · simp only [if_neg hb]
      exact ((analyticAt_pi_iff.mp hE j).mul (lyLeftPow_analyticAt σ (a j) w hw)).add
        ((analyticAt_pi_iff.mp hH j).mul (lyRightPow_analyticAt σ (a j) w hw))

private theorem lySlots0_analyticAt (a b : Fin r → ℚ) (σ : Bool) (w : LyArg k r)
    (hw : lyAct σ w ∈ complexActionProfileDomain) :
    AnalyticAt ℂ (lySlots0 (k := k) (r := r) a b σ) w := by
  have hY := lyY_analyticAt w
  have hδ := lyDelta_analyticAt w
  have hy := lyRatio_analyticAt σ w hw
  have hy_ne : lyRatio σ w ≠ 0 := by
    have hp := complexActionTime_halfPlane (lyAct σ w) hw.1.1
    change (1 / 2 : ℝ) < (lyRatio σ w).re at hp
    intro h
    rw [h] at hp
    norm_num at hp
  refine AnalyticAt.pi fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [lySlots0, Fin.snoc_last]
    exact hδ.div hy hy_ne
  · simp only [lySlots0, Fin.snoc_castSucc]
    by_cases hb : b j = 0
    · simp only [if_pos hb]
      exact (analyticAt_pi_iff.mp hY j).mul
        (lyStartProfile_analyticAt σ (a j) w hw)
    · simp only [if_neg hb]
      exact analyticAt_const

private theorem lyMap_analyticAt (a b : Fin r → ℚ) (σ : Bool) (w : LyArg k r)
    (hw : lyAct σ w ∈ complexActionProfileDomain) :
    AnalyticAt ℂ (lyMap (k := k) (r := r) a b σ) w := by
  have hO := lyO_analyticAt w
  have hS := lySlots_analyticAt a b σ w hw
  have hZ := lyZ_analyticAt w
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun m => ?_) (fun _ => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp only [lyMap, Hilbert16.BoxKernels.mkArgC, Fin.append_left]
      exact (analyticAt_pi_iff.mp hO) l
    · simp only [lyMap, Hilbert16.BoxKernels.mkArgC, Fin.append_left, Fin.append_right]
      exact (analyticAt_pi_iff.mp hS) j
  · simp only [lyMap, Hilbert16.BoxKernels.mkArgC, Fin.append_right]
    exact hZ

private theorem lyMap0_analyticAt (a b : Fin r → ℚ) (σ : Bool) (w : LyArg k r)
    (hw : lyAct σ w ∈ complexActionProfileDomain) :
    AnalyticAt ℂ (lyMap0 (k := k) (r := r) a b σ) w := by
  have hO := lyO_analyticAt w
  have hS := lySlots0_analyticAt a b σ w hw
  have hZ := lyZ_analyticAt w
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun m => ?_) (fun _ => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp only [lyMap0, Hilbert16.BoxKernels.mkArgC, Fin.append_left]
      exact (analyticAt_pi_iff.mp hO) l
    · simp only [lyMap0, Hilbert16.BoxKernels.mkArgC, Fin.append_left, Fin.append_right]
      exact (analyticAt_pi_iff.mp hS) j
  · simp only [lyMap0, Hilbert16.BoxKernels.mkArgC, Fin.append_right]
    exact hZ

/-- The value of the residual layer field is analytic on its domain. -/
theorem lyValue_analytic (G : BoundedAnalyticField (k + (r + 1) + 1)) (a b : Fin r → ℚ)
    (σ : Bool) (c : ℝ) : AnalyticOnNhd ℂ (lyValue G a b σ c) (lyDomain G a b σ) := by
  intro w hw
  have hF := lyFactor_analyticAt σ w hw.1
  have hMap := lyMap_analyticAt a b σ w hw.1
  have hMap0 := lyMap0_analyticAt a b σ w hw.1
  have hG : AnalyticAt ℂ (fun w : LyArg k r => G.value (lyMap a b σ w)) w :=
    (G.analytic _ hw.2.2.2.1).comp hMap
  have hG0 : AnalyticAt ℂ (fun w : LyArg k r => G.value (lyMap0 a b σ w)) w :=
    (G.analytic _ hw.2.2.2.2).comp hMap0
  change AnalyticAt ℂ (fun w : LyArg k r =>
    (c : ℂ) * lyFactor σ w *
      (G.value (lyMap a b σ w) - G.value (lyMap0 a b σ w))) w
  exact (analyticAt_const.mul hF).mul (hG.sub hG0)

end Hilbert16.PowerAnnuli
