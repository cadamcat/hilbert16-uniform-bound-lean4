import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedProjections
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepIdentity
import Hilbert16.TerminalAnnuli.StepSolve
/-!
# The short step as one bounded analytic operation

Scaling each argument block of the step box by its half-width maps the
smaller step box onto the unit ball, and the doubled ball into the doubled
box, where the step map is analytic. The step map in scaled arguments is
therefore a bounded analytic operation on the unit ball. Step boxes exist
for every room, length bound and state half-width, with the number of steps
chosen large.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {S : MixedSpec}

theorem mixed_ext {x y : MixedPoint S} (h1 : sLen S x = sLen S y) (h2 : sSl S x = sSl S y)
    (h3 : sE S x = sE S y) (h4 : sH S x = sH S y) (h5 : sIn S x = sIn S y)
    (h6 : sPar S x = sPar S y) : x = y := by
  apply (mixedEquiv _ _ _).injective
  rw [mixedEquiv_apply, mixedEquiv_apply]
  simp only [sLen, sSl, sE, sH, sIn, sPar] at h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h5, h6]

theorem mixed_norm_lt_iff (s : MixedPoint S) {r : ℝ} (hr : 0 < r) :
    ‖s‖ < r ↔ |sLen S s| < r ∧ |sSl S s| < r ∧ ‖sE S s‖ < r ∧ ‖sH S s‖ < r ∧
      |sIn S s| < r ∧ ‖sPar S s‖ < r := by
  simp only [pi_norm_lt_iff hr, Fin.forall_fin_add, Fin.forall_fin_one]
  exact Iff.rfl

/-- Build a mixed point from its six blocks. -/
def mkMixed (L W : ℝ) (E : Space S.left.count) (H : Space S.right.count) (z : ℝ)
    (η : Space S.ordinaryDimension) : MixedPoint S :=
  (mixedEquiv _ _ _).symm (L, W, E, H, z, η)

section MkProj

variable (L W : ℝ) (E : Space S.left.count) (H : Space S.right.count) (z : ℝ)
  (η : Space S.ordinaryDimension)

@[simp] theorem sLen_mk : sLen S (mkMixed L W E H z η) = L := by
  simp [mkMixed, sLen, ← mixedEquiv_fst]
@[simp] theorem sSl_mk : sSl S (mkMixed L W E H z η) = W := by
  simp [mkMixed, sSl, ← mixedEquiv_slope]
@[simp] theorem sE_mk : sE S (mkMixed L W E H z η) = E := by
  simp [mkMixed, sE, ← mixedEquiv_left]
@[simp] theorem sH_mk : sH S (mkMixed L W E H z η) = H := by
  simp [mkMixed, sH, ← mixedEquiv_right]
@[simp] theorem sIn_mk : sIn S (mkMixed L W E H z η) = z := by
  simp [mkMixed, sIn, ← mixedEquiv_input]
@[simp] theorem sPar_mk : sPar S (mkMixed L W E H z η) = η := by
  simp [mkMixed, sPar, ← mixedEquiv_param]

end MkProj

theorem mkMixed_analytic {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {L W z : α → ℝ} {E : α → Space S.left.count} {H : α → Space S.right.count}
    {η : α → Space S.ordinaryDimension} {a : α} (hL : AnalyticAt ℝ L a) (hW : AnalyticAt ℝ W a)
    (hE : AnalyticAt ℝ E a) (hH : AnalyticAt ℝ H a) (hz : AnalyticAt ℝ z a)
    (hη : AnalyticAt ℝ η a) :
    AnalyticAt ℝ (fun a => mkMixed (S := S) (L a) (W a) (E a) (H a) (z a) (η a)) a := by
  have hp : AnalyticAt ℝ (fun a => (L a, W a, E a, H a, z a, η a)) a :=
    hL.prod (hW.prod (hE.prod (hH.prod (hz.prod hη))))
  exact AnalyticAt.comp (g := (mixedEquiv S.left.count S.right.count S.ordinaryDimension).symm)
    (f := fun a => (L a, W a, E a, H a, z a, η a))
    ((mixedEquiv S.left.count S.right.count S.ordinaryDimension).symm.toContinuousLinearMap.analyticAt
      _) hp

namespace StepBox

variable (B : StepBox S)

/-- Unscaled arguments of a scaled point. -/
def unscale (s : MixedPoint S) : MixedPoint S :=
  mkMixed (B.wL * sLen S s) (B.wW * sSl S s) (B.wE • sE S s) (B.wE • sH S s)
    (S.stateCenter + B.wZ * sIn S s) (S.parameterCenter + B.wP • sPar S s)

/-- Scaled arguments. -/
def scale (x : MixedPoint S) : MixedPoint S :=
  mkMixed (sLen S x / B.wL) (sSl S x / B.wW) (B.wE⁻¹ • sE S x) (B.wE⁻¹ • sH S x)
    ((sIn S x - S.stateCenter) / B.wZ) (B.wP⁻¹ • (sPar S x - S.parameterCenter))

theorem unscale_scale (x : MixedPoint S) : B.unscale (B.scale x) = x := by
  have h1 := B.wL_pos.ne'
  have h2 := B.wW_pos.ne'
  have h3 := B.wE_pos.ne'
  have h4 := B.wZ_pos.ne'
  have h5 := B.wP_pos.ne'
  apply mixed_ext
  · simp only [unscale, scale, sLen_mk]; field_simp
  · simp only [unscale, scale, sSl_mk]; field_simp
  · simp only [unscale, scale, sE_mk, smul_smul, mul_inv_cancel₀ h3, one_smul]
  · simp only [unscale, scale, sH_mk, smul_smul, mul_inv_cancel₀ h3, one_smul]
  · simp only [unscale, scale, sIn_mk]; field_simp; ring
  · simp only [unscale, scale, sPar_mk, smul_smul, mul_inv_cancel₀ h5, one_smul]
    abel

theorem unscale_analytic (s : MixedPoint S) : AnalyticAt ℝ B.unscale s := by
  have pL : AnalyticAt ℝ (sLen S) s := mixedLength_analytic _ _ _ s (mem_univ _)
  have pW : AnalyticAt ℝ (sSl S) s := mixedSlope_analytic _ _ _ s (mem_univ _)
  have pE : AnalyticAt ℝ (sE S) s :=
    AnalyticAt.pi fun j => mixedLeft_coord_analytic _ _ _ j s (mem_univ _)
  have pH : AnalyticAt ℝ (sH S) s :=
    AnalyticAt.pi fun j => mixedRight_coord_analytic _ _ _ j s (mem_univ _)
  have pZ : AnalyticAt ℝ (sIn S) s := mixedInput_analytic _ _ _ s (mem_univ _)
  have pP : AnalyticAt ℝ (sPar S) s :=
    AnalyticAt.pi fun j => mixedParam_coord_analytic _ _ _ j s (mem_univ _)
  have pE' : AnalyticAt ℝ (fun a => B.wE • sE S a) s :=
    (analyticAt_const (v := B.wE)).smul pE
  have pH' : AnalyticAt ℝ (fun a => B.wE • sH S a) s :=
    (analyticAt_const (v := B.wE)).smul pH
  have pP' : AnalyticAt ℝ (fun a => B.wP • sPar S a) s :=
    (analyticAt_const (v := B.wP)).smul pP
  exact mkMixed_analytic (analyticAt_const.mul pL) (analyticAt_const.mul pW)
    pE' pH' (analyticAt_const.add
      (analyticAt_const.mul pZ)) (analyticAt_const.add pP')

theorem unscale_big {s : MixedPoint S} (hs : ‖s‖ < 2) : B.unscale s ∈ B.big := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (mixed_norm_lt_iff s (by norm_num)).mp hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [unscale, sLen_mk, abs_mul, abs_of_pos B.wL_pos]
    nlinarith [B.wL_pos]
  · simp only [unscale, sSl_mk, abs_mul, abs_of_pos B.wW_pos]
    nlinarith [B.wW_pos]
  · simp only [unscale, sE_mk, norm_smul, Real.norm_eq_abs, abs_of_pos B.wE_pos]
    nlinarith [B.wE_pos]
  · simp only [unscale, sH_mk, norm_smul, Real.norm_eq_abs, abs_of_pos B.wE_pos]
    nlinarith [B.wE_pos]
  · simp only [unscale, sIn_mk, add_sub_cancel_left, abs_mul, abs_of_pos B.wZ_pos]
    nlinarith [B.wZ_pos]
  · simp only [unscale, sPar_mk, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos B.wP_pos]
    nlinarith [B.wP_pos]

theorem scale_norm_lt_one_iff (x : MixedPoint S) : ‖B.scale x‖ < 1 ↔ x ∈ B.small := by
  rw [mixed_norm_lt_iff _ one_pos]
  simp only [scale, sLen_mk, sSl_mk, sE_mk, sH_mk, sIn_mk, sPar_mk, norm_smul, Real.norm_eq_abs,
    abs_div, abs_inv, abs_of_pos B.wL_pos, abs_of_pos B.wW_pos, abs_of_pos B.wE_pos,
    abs_of_pos B.wZ_pos, abs_of_pos B.wP_pos, div_lt_one B.wL_pos, div_lt_one B.wW_pos,
    div_lt_one B.wZ_pos, inv_mul_lt_iff₀ B.wE_pos, inv_mul_lt_iff₀ B.wP_pos, mul_one]
  rfl

/-- The step map in scaled arguments, as a bounded analytic operation. -/
def op : BoundedAnalyticOperation (1 + (1 + (S.left.count + (S.right.count +
    (1 + S.ordinaryDimension))))) where
  center := 0
  radius := 1
  radius_positive := one_pos
  value := fun s => B.map (B.unscale s)
  analytic := fun s hs => by
    have hs' : ‖s‖ < 2 := by
      have := hs; rw [Metric.mem_ball, dist_zero_right] at this; linarith
    exact AnalyticAt.comp (g := B.map) (f := B.unscale) (B.map_analytic _ (B.unscale_big hs'))
      (B.unscale_analytic s)

theorem op_value_scale (x : MixedPoint S) : B.op.value (B.scale x) = B.map x := by
  show B.map (B.unscale (B.scale x)) = B.map x
  rw [unscale_scale]

theorem scale_mem_ball_iff (x : MixedPoint S) :
    B.scale x ∈ Metric.ball B.op.center B.op.radius ↔ x ∈ B.small := by
  show B.scale x ∈ Metric.ball (0 : MixedPoint S) 1 ↔ _
  rw [Metric.mem_ball, dist_zero_right, scale_norm_lt_one_iff]

end StepBox

/-- Step boxes exist for every room, length bound and state half-width
below half the state radius, when the room's parameter slack is at most half
the parameter radius. -/
theorem exists_step_box (M : MixedRoom S) (Lmax ζ : ℝ) (hLmax : 0 < Lmax) (hζ : 0 < ζ)
    (hζS : 2 * ζ < S.stateRadius) (hP : 2 * M.pSlack ≤ S.parameterRadius) :
    ∃ N : ℕ, 0 < N ∧ ∃ B : StepBox S, B.wL = Lmax / N ∧ B.wW = M.maxSlope * Lmax / N ∧
      B.wE = M.amp ∧ B.wZ = ζ ∧ B.wP = M.pSlack := by
  have hms : 0 < M.maxSlope := by linarith [M.maxSlope_large, S.slopeLimit_nonnegative]
  have hamp := M.amp_pos
  have hPR := S.profileRadius_positive
  have hBf := S.field.bound_positive
  have hRB := rateBound_nonneg S
  set q : ℝ := S.profileRadius / (2 * M.amp) with hq
  have hq1 : 1 < q := by
    rw [hq, one_lt_div (by positivity)]; linarith [M.amp_small]
  set α : ℝ := Real.log q with hα
  have hα0 : 0 < α := Real.log_pos hq1
  set C1 : ℝ := rateBound S * (2 * Lmax + 2 * (M.maxSlope * Lmax)) with hC1
  have hC1' : 0 ≤ C1 := by positivity
  set C2 : ℝ := 2 * Lmax * S.field.bound with hC2
  have hgap : 0 < S.stateRadius - 2 * ζ := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max (C1 / α) (C2 / (S.stateRadius - 2 * ζ)))
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (le_max_of_le_left (by positivity)) hN
  have hN0 : 0 < N := by exact_mod_cast hNpos
  have hN1 : C1 / α < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hN2 : C2 / (S.stateRadius - 2 * ζ) < N := lt_of_le_of_lt (le_max_right _ _) hN
  refine ⟨N, hN0, ⟨Lmax / N, M.maxSlope * Lmax / N, M.amp, ζ, M.pSlack,
    div_pos hLmax hNpos, div_pos (mul_pos hms hLmax) hNpos, hamp, hζ, M.pSlack_pos, ?_, hP, ?_⟩,
    rfl, rfl, rfl, rfl, rfl⟩
  · have he : rateBound S * (2 * (Lmax / N) + 2 * (M.maxSlope * Lmax / N)) = C1 / N := by
      rw [hC1]; field_simp
    rw [he]
    have hlt : C1 / N < α := by
      rw [div_lt_iff₀ hNpos]
      rw [div_lt_iff₀ hα0] at hN1
      linarith
    have hexp : Real.exp (C1 / N) < q := by
      calc Real.exp (C1 / N) < Real.exp α := Real.exp_lt_exp.mpr hlt
        _ = q := Real.exp_log (by linarith)
    calc 2 * M.amp * Real.exp (C1 / N) < 2 * M.amp * q :=
          mul_lt_mul_of_pos_left hexp (by positivity)
      _ = S.profileRadius := by rw [hq]; field_simp
  · have h2 : 2 * (Lmax / N) * S.field.bound = C2 / N := by rw [hC2]; ring
    rw [h2]
    have : C2 / N < S.stateRadius - 2 * ζ := by
      rw [div_lt_iff₀ hNpos]
      rw [div_lt_iff₀ hgap] at hN2
      linarith
    linarith

#print axioms StepBox.op_value_scale
#print axioms exists_step_box

end Hilbert16.TerminalAnnuli
