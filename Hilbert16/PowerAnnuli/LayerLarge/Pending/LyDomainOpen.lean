import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.PowerAnnuli.LayerLarge.FieldDefs
import Hilbert16.TerminalModels.ComplexActionProfiles
import Hilbert16.TerminalModels.ComplexActionTime
/-!
# Residual layer field: `lyDomain_open`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalModels

variable {k r : ℕ}

private theorem analyticAt_lyDelta (w : LyArg k r) :
    AnalyticAt ℂ (lyδ (k := k) (r := r)) w := by
  simpa only [lyδ, lyEta, Hilbert16.BoxKernels.argProfC, ContinuousLinearMap.proj_apply,
    lyDim, LyArg, ComplexSpace] using!
    ((ContinuousLinearMap.proj
      (Fin.natAdd (1 + r + r + 1) (Fin.castAdd 1 (Fin.natAdd k (Fin.last r)))) :
        LyArg k r →L[ℂ] ℂ).analyticAt w)

private theorem analyticAt_lyM (w : LyArg k r) :
    AnalyticAt ℂ (lyM (k := k) (r := r)) w := by
  simpa only [lyM, lyEta, ContinuousLinearMap.proj_apply, lyDim, LyArg, ComplexSpace] using!
    ((ContinuousLinearMap.proj
      (Fin.natAdd (1 + r + r + 1) (Fin.last (k + (r + 1)))) :
        LyArg k r →L[ℂ] ℂ).analyticAt w)

private theorem analyticAt_lyT (w : LyArg k r) :
    AnalyticAt ℂ (lyT (k := k) (r := r)) w := by
  simpa only [lyT, ContinuousLinearMap.proj_apply, lyDim, LyArg, ComplexSpace] using!
    ((ContinuousLinearMap.proj
      (Fin.castAdd (lyDim k r) (Fin.castAdd 1
        (Fin.castAdd r (Fin.castAdd r (0 : Fin 1))))) :
        LyArg k r →L[ℂ] ℂ).analyticAt w)

private theorem analyticAt_lyAct (σ : Bool) (w : LyArg k r) :
    AnalyticAt ℂ (lyAct σ) w := by
  have hδ := analyticAt_lyDelta w
  have hM := analyticAt_lyM w
  have ht := analyticAt_lyT w
  have hclock : AnalyticAt ℂ (fun z : LyArg k r => innerTime σ (lyT z)) w := by
    cases σ
    · change AnalyticAt ℂ (fun z : LyArg k r => 1 - lyT z) w
      exact analyticAt_const.sub ht
    · change AnalyticAt ℂ (fun z : LyArg k r => lyT z) w
      exact ht
  change AnalyticAt ℂ (fun z : LyArg k r => ((lyδ z, lyM z), innerTime σ (lyT z))) w
  exact (hδ.prod hM).prod hclock

private theorem continuous_lyDelta : Continuous (lyδ (k := k) (r := r)) := by
  fun_prop [lyδ, lyEta, Hilbert16.BoxKernels.argProfC]

private theorem continuous_lyY : Continuous (lyY (k := k) (r := r)) := by
  fun_prop [lyY, lyEta, Hilbert16.BoxKernels.argProfC]

private theorem continuous_lyE : Continuous (lyE (k := k) (r := r)) := by
  fun_prop [lyE]

private theorem continuous_lyH : Continuous (lyH (k := k) (r := r)) := by
  fun_prop [lyH]

private theorem continuous_lyO : Continuous (lyO (k := k) (r := r)) := by
  fun_prop [lyO, lyEta, Hilbert16.BoxKernels.argOrdC]

private theorem continuous_lyZ : Continuous (lyZ (k := k) (r := r)) := by
  fun_prop [lyZ]

/- Proof sketch. `lyAct σ` is continuous (coordinate projections, `innerTime` affine), so
`U = lyAct σ ⁻¹' complexActionProfileDomain` is open (`complexActionProfileDomain_open`). On `U`
the maps `lyRatio σ` (`analyticOnNhd_complexActionTime`, the profile domain lies in the time
domain), the start and end profiles (`analyticOnNhd_complexActionStartProfile`,
`analyticOnNhd_complexActionEndProfile`), hence `lySlots`, `lySlots0`, `lyMap`, `lyMap0` and
`lyFactor` (the divisor `y + δ ≠ 0`: `complexActionTime_divisor`) are continuous. Then
`ContinuousOn.isOpen_inter_preimage` for each of the four remaining conditions
(`isOpen_lt` for the two norm bounds, `G.domain_open` for the two memberships). -/
/-- The domain of the residual layer field is open. -/
theorem lyDomain_open (G : BoundedAnalyticField (k + (r + 1) + 1)) (a b : Fin r → ℚ)
    (σ : Bool) : IsOpen (lyDomain G a b σ) := by
  let U : Set (LyArg k r) := lyAct σ ⁻¹' complexActionProfileDomain
  have hAct : ∀ w : LyArg k r, AnalyticAt ℂ (lyAct σ) w :=
    fun w => analyticAt_lyAct (k := k) (r := r) σ w
  have hU : IsOpen U := complexActionProfileDomain_open.preimage
    (continuous_iff_continuousAt.mpr fun w => (hAct w).continuousAt)
  have hRatio : ContinuousOn (lyRatio σ) U := by
    intro w hw
    have htime : lyAct σ w ∈ complexActionTimeDomain := hw.1.1
    exact (((analyticOnNhd_complexActionTime (lyAct σ w) htime).comp
      (hAct w)).continuousAt).continuousWithinAt
  have hStart (c : ℝ) : ContinuousOn
      (fun w => complexActionStartProfile c (lyAct σ w)) U := by
    intro w hw
    exact (((analyticOnNhd_complexActionStartProfile c (lyAct σ w) hw.1.1).comp
      (hAct w)).continuousAt).continuousWithinAt
  have hEnd (c : ℝ) : ContinuousOn
      (fun w => complexActionEndProfile c (lyAct σ w)) U := by
    intro w hw
    exact (((analyticOnNhd_complexActionEndProfile c (lyAct σ w) hw).comp
      (hAct w)).continuousAt).continuousWithinAt
  have hLeft (c : ℝ) : ContinuousOn (lyLeftPow σ c) U := by
    cases σ
    · change ContinuousOn (fun w => complexActionEndProfile c (lyAct false w)) U
      exact hEnd c
    · change ContinuousOn (fun w => complexActionStartProfile c (lyAct true w)) U
      exact hStart c
  have hRight (c : ℝ) : ContinuousOn (lyRightPow σ c) U := by
    cases σ
    · change ContinuousOn (fun w => complexActionStartProfile c (lyAct false w)) U
      exact hStart c
    · change ContinuousOn (fun w => complexActionEndProfile c (lyAct true w)) U
      exact hEnd c
  have hDelta : ContinuousOn (lyδ (k := k) (r := r)) U :=
    continuous_lyDelta.continuousOn
  have hRatio_ne : ∀ w ∈ U, lyRatio σ w ≠ 0 := by
    intro w hw hz
    have hhalf := complexActionTime_halfPlane (lyAct σ w) hw.1.1
    change (1 / 2 : ℝ) < (lyRatio σ w).re at hhalf
    rw [hz] at hhalf
    norm_num at hhalf
  have hDiv_ne : ∀ w ∈ U, lyRatio σ w + lyδ w ≠ 0 := by
    intro w hw hz
    apply complexActionTime_divisor (lyAct σ w) hw.1.1
    simpa only [lyRatio, lyAct] using hz
  have hFactor : ContinuousOn (lyFactor σ) U := by
    exact hRatio.div (hRatio.add hDelta) hDiv_ne
  have hSlots : ContinuousOn (lySlots a b σ) U := by
    apply continuousOn_pi.2
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [lySlots, Fin.snoc_last]
      exact hDelta.div hRatio hRatio_ne
    · simp only [lySlots, Fin.snoc_castSucc]
      have hYj : ContinuousOn (fun w => lyY w j) U :=
        ((continuous_apply j).comp continuous_lyY).continuousOn
      have hEj : ContinuousOn (fun w => lyE w j) U :=
        ((continuous_apply j).comp continuous_lyE).continuousOn
      have hHj : ContinuousOn (fun w => lyH w j) U :=
        ((continuous_apply j).comp continuous_lyH).continuousOn
      by_cases hb : b j = 0
      · simp only [hb, if_pos]
        exact hYj.mul (hStart (a j))
      · simp only [hb, if_neg]
        exact (hEj.mul (hLeft (a j))).add (hHj.mul (hRight (a j)))
  have hSlots0 : ContinuousOn (lySlots0 a b σ) U := by
    apply continuousOn_pi.2
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [lySlots0, Fin.snoc_last]
      exact hDelta.div hRatio hRatio_ne
    · simp only [lySlots0, Fin.snoc_castSucc]
      have hYj : ContinuousOn (fun w => lyY w j) U :=
        ((continuous_apply j).comp continuous_lyY).continuousOn
      by_cases hb : b j = 0
      · simp only [hb, if_pos]
        exact hYj.mul (hStart (a j))
      · simp only [hb, if_neg]
        exact continuousOn_const
  have hMap : ContinuousOn (lyMap a b σ) U := by
    apply continuousOn_pi.2
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [lyMap, Hilbert16.BoxKernels.mkArgC, Fin.append_left,
          Fin.append_left, lyO]
        exact ((continuous_apply j).comp continuous_lyO).continuousOn
      · simp only [lyMap, Hilbert16.BoxKernels.mkArgC, Fin.append_left,
          Fin.append_right]
        exact (continuous_apply j).continuousOn.comp hSlots
          (fun _ _ => Set.mem_univ _)
    · simp only [lyMap, Hilbert16.BoxKernels.mkArgC, Fin.append_right, lyZ]
      exact continuous_lyZ.continuousOn
  have hMap0 : ContinuousOn (lyMap0 a b σ) U := by
    apply continuousOn_pi.2
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [lyMap0, Hilbert16.BoxKernels.mkArgC, Fin.append_left,
          Fin.append_left, lyO]
        exact ((continuous_apply j).comp continuous_lyO).continuousOn
      · simp only [lyMap0, Hilbert16.BoxKernels.mkArgC, Fin.append_left,
          Fin.append_right]
        exact (continuous_apply j).continuousOn.comp hSlots0
          (fun _ _ => Set.mem_univ _)
    · simp only [lyMap0, Hilbert16.BoxKernels.mkArgC, Fin.append_right, lyZ]
      exact continuous_lyZ.continuousOn
  let Uδ : Set (LyArg k r) := U ∩ {w | ‖lyδ w‖ < 1 / 16}
  have hUδ : IsOpen Uδ := hDelta.norm.isOpen_inter_preimage hU isOpen_Iio
  let Uf : Set (LyArg k r) := Uδ ∩ {w | ‖lyFactor σ w‖ < 4}
  have hFactorUδ : ContinuousOn (fun w => ‖lyFactor σ w‖) Uδ :=
    hFactor.norm.mono inter_subset_left
  have hUf : IsOpen Uf := hFactorUδ.isOpen_inter_preimage hUδ isOpen_Iio
  let Um : Set (LyArg k r) := Uf ∩ (lyMap a b σ ⁻¹' G.domain)
  have hMapUf : ContinuousOn (lyMap a b σ) Uf :=
    hMap.mono (by
      intro w hw
      exact hw.1.1)
  have hUm : IsOpen Um := hMapUf.isOpen_inter_preimage hUf G.domain_open
  let Um0 : Set (LyArg k r) := Um ∩ (lyMap0 a b σ ⁻¹' G.domain)
  have hMap0Um : ContinuousOn (lyMap0 a b σ) Um :=
    hMap0.mono (by
      intro w hw
      exact hw.1.1.1)
  have hUm0 : IsOpen Um0 := hMap0Um.isOpen_inter_preimage hUm G.domain_open
  have hEq : lyDomain G a b σ = Um0 := by
    ext w
    simp [lyDomain, U, Uδ, Uf, Um, Um0] <;> tauto
  rw [hEq]
  exact hUm0

end Hilbert16.PowerAnnuli
