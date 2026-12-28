import Hilbert16.Blueprint.Systems
import Hilbert16.GeneratorJets.GraphCombinators
import Hilbert16.GeneratorJets.SplitStatements
/-!
# Positive rational-root graphs and root convergence.

For each `rationalPower` node, a positive B-th root is adjoined with the
polynomial equation `u ^ B = t`, regular on the positive domain. Positive
roots converge along convergent positive bases. These eliminate fractional
powers from the compiled jet expressions while keeping every enlarged tuple
bounded.
-/

noncomputable section

namespace Hilbert16.GeneratorJets

open Hilbert16.Blueprint Filter
open scoped Topology

namespace RootGraph

variable {N : ℕ}

/-- The B-th root branch. -/
private def rootBranch (j : Fin N) (B : ℕ) (x : Blueprint.Space N) : Blueprint.Space 1 :=
  fun _ => Real.rpow (x j) ((1 : ℝ) / B)

private theorem rootBranch_analytic (j : Fin N) (B : ℕ) :
    AnalyticOnNhd ℝ (rootBranch j B) {x : Blueprint.Space N | 0 < x j} := by
  apply AnalyticOnNhd.pi
  intro u
  have hfun : (fun x : Blueprint.Space N => rootBranch j B x u) =
      (fun x => Real.rpow (x j) ((1 : ℝ) / B)) := rfl
  rw [hfun]
  intro x hx
  have hpos : (0 : ℝ) < x j := hx
  have hcoord : AnalyticAt ℝ (fun x : Blueprint.Space N => x j) x :=
    ((ContinuousLinearMap.proj j) : Blueprint.Space N →L[ℝ] ℝ).analyticAt x
  have hlog : AnalyticAt ℝ Real.log (x j) := analyticAt_log hpos
  have hmul : AnalyticAt ℝ (fun t : ℝ => Real.log t * ((1 : ℝ) / B)) (x j) :=
    hlog.mul analyticAt_const
  have hexp : AnalyticAt ℝ (fun t : ℝ => Real.exp (Real.log t * ((1 : ℝ) / B))) (x j) :=
    analyticAt_rexp.comp hmul
  have hpos_nhds : ∀ᶠ t in 𝓝 (x j), (0 : ℝ) < t := isOpen_Ioi.mem_nhds hpos
  have heq : (fun t : ℝ => Real.exp (Real.log t * ((1 : ℝ) / B))) =ᶠ[𝓝 (x j)]
      (fun t => Real.rpow t ((1 : ℝ) / B)) := by
    filter_upwards [hpos_nhds] with t ht
    exact (Real.rpow_def_of_pos ht _).symm
  have hrpow : AnalyticAt ℝ (fun t : ℝ => Real.rpow t ((1 : ℝ) / B)) (x j) :=
    hexp.congr heq
  exact AnalyticAt.comp (f := fun x : Blueprint.Space N => x j) hrpow hcoord

/-- Powers of the root recover the base coordinate. -/
private theorem root_pow (B : ℕ) (hB : 1 ≤ B) (t : ℝ) (ht : 0 < t) :
    (Real.rpow t ((1 : ℝ) / B)) ^ B = t := by
  have hBne : (B : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : B ≠ 0)
  have h1 : ((1 : ℝ) / B) * B = 1 := div_mul_cancel₀ 1 hBne
  calc (Real.rpow t ((1 : ℝ) / B)) ^ B
      = Real.rpow (Real.rpow t ((1 : ℝ) / B)) (B : ℝ) := (Real.rpow_natCast _ _).symm
    _ = Real.rpow t (((1 : ℝ) / B) * B) :=
        (Real.rpow_mul (le_of_lt ht) _ _).symm
    _ = Real.rpow t 1 := by rw [h1]
    _ = t := Real.rpow_one t

/-- The root graph equation. -/
private def rootEquation (j : Fin N) (B : ℕ) (w : Blueprint.Space (N + 1)) :
    Blueprint.Space 1 :=
  fun _ => (w (Fin.natAdd N (0 : Fin 1))) ^ B - w (Fin.castAdd 1 j)

private theorem rootEquation_analytic (j : Fin N) (B : ℕ) (s : Set (Blueprint.Space (N + 1))) :
    AnalyticOnNhd ℝ (rootEquation j B) s := by
  apply AnalyticOnNhd.pi
  intro u
  have hfun : (fun w : Blueprint.Space (N + 1) => rootEquation j B w u) =
      (fun w => (w (Fin.natAdd N (0 : Fin 1))) ^ B - w (Fin.castAdd 1 j)) := rfl
  rw [hfun]
  apply AnalyticOnNhd.sub
  · exact ((((ContinuousLinearMap.proj (Fin.natAdd N (0 : Fin 1))) :
        Blueprint.Space (N + 1) →L[ℝ] ℝ).analyticOnNhd _).pow B)
  · exact (((ContinuousLinearMap.proj (Fin.castAdd 1 j)) :
      Blueprint.Space (N + 1) →L[ℝ] ℝ).analyticOnNhd _)

/-- The root graph ambient: both the base coordinate and the root are positive. -/
private def rootAmbient (j : Fin N) : Set (Blueprint.Space (N + 1)) :=
  {w | 0 < w (Fin.castAdd 1 j)} ∩ {w | 0 < w (Fin.natAdd N (0 : Fin 1))}

private theorem rootAmbient_open (j : Fin N) : IsOpen (rootAmbient j) := by
  apply IsOpen.inter
  · exact isOpen_Ioi.preimage (continuous_apply _)
  · exact isOpen_Ioi.preimage (continuous_apply _)

private theorem root_tied (j : Fin N) (B : ℕ) (hB : 1 ≤ B)
    (x : Blueprint.Space N) (hx : 0 < x j) :
    Fin.append x (rootBranch j B x) ∈ rootAmbient j ∧
      rootEquation j B (Fin.append x (rootBranch j B x)) = 0 := by
  have hpos : 0 < Real.rpow (x j) ((1 : ℝ) / B) :=
    Real.rpow_pos_of_pos hx _
  have c₁ : (Fin.append x (rootBranch j B x)) (Fin.castAdd 1 j) = x j := by
    simp [Fin.append_left]
  have c₂ : (Fin.append x (rootBranch j B x)) (Fin.natAdd N (0 : Fin 1)) =
      Real.rpow (x j) ((1 : ℝ) / B) := by
    simp [Fin.append_right, rootBranch]
  constructor
  · show _ ∈ _ ∩ _
    constructor
    · show (0 : ℝ) < _
      rw [c₁]
      exact hx
    · show (0 : ℝ) < _
      rw [c₂]
      exact hpos
  · funext u
    show (Fin.append x (rootBranch j B x)) (Fin.natAdd N (0 : Fin 1)) ^ B -
      (Fin.append x (rootBranch j B x)) (Fin.castAdd 1 j) = 0
    rw [c₁, c₂]
    rw [root_pow B hB (x j) hx]
    simp

/-- The scalar derivative factor at a positive root. -/
private def rootDeriv (B : ℕ) (u : ℝ) : ℝ := (B : ℝ) * u ^ (B - 1)

private theorem rootDeriv_ne (B : ℕ) (hB : 1 ≤ B) {u : ℝ} (hu : 0 < u) :
    rootDeriv B u ≠ 0 := by
  simp only [rootDeriv]
  apply mul_ne_zero
  · exact_mod_cast (by omega : B ≠ 0)
  · exact pow_ne_zero _ (ne_of_gt hu)

/-- The single coordinate projection on `Space 1`. -/
private def proj0 : Blueprint.Space 1 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (0 : Fin 1)

/-- The derivative map of the root equation in the adjoined coordinate. -/
private def rootDerivMap (B : ℕ) (u : ℝ) : Blueprint.Space 1 →L[ℝ] Blueprint.Space 1 :=
  ContinuousLinearMap.pi fun _ : Fin 1 =>
    (rootDeriv B u) • (proj0 :
      Blueprint.Space 1 →L[ℝ] ℝ)

private theorem root_regular_aux (j : Fin N) (B : ℕ) (hB : 1 ≤ B)
    (x : Blueprint.Space N) (hx : 0 < x j) :
    Function.Bijective (fderiv ℝ
      (fun y : Blueprint.Space 1 => rootEquation j B (Fin.append x y))
      (rootBranch j B x)) := by
  have hu_pos : 0 < ((proj0 :
      Blueprint.Space 1 →L[ℝ] ℝ) (rootBranch j B x)) := by
    show (0 : ℝ) < Real.rpow (x j) ((1 : ℝ) / B)
    exact Real.rpow_pos_of_pos hx _
  have hFeq : (fun y : Blueprint.Space 1 => rootEquation j B (Fin.append x y)) =
      (fun y => fun _ : Fin 1 => (y (0 : Fin 1)) ^ B - x j) := by
    funext y l
    have l0 : l = 0 := by fin_cases l <;> rfl
    subst l0
    show rootEquation j B (Fin.append x y) 0 = _
    have e1 : (Fin.append x y) (Fin.natAdd N (0 : Fin 1)) = y 0 := by
      simp [Fin.append_right]
    have e2 : (Fin.append x y) (Fin.castAdd 1 j) = x j := by
      simp [Fin.append_left]
    simp only [rootEquation]
    rw [e1, e2]
  have ecomp : ∀ v : Blueprint.Space 1, (rootDerivMap B (proj0 (rootBranch j B x))) v 0 =
      rootDeriv B (proj0 (rootBranch j B x)) * v 0 := fun v => rfl
  have hCoord : ∀ l : Fin 1, HasFDerivAt
      (fun y : Blueprint.Space 1 => rootEquation j B (Fin.append x y) l)
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 1 => ℝ) l).comp (rootDerivMap B
        (proj0 (rootBranch j B x))))
      (rootBranch j B x) := by
    intro l
    have l0 : l = (0 : Fin 1) := by fin_cases l <;> rfl
    subst l0
    have hpow : HasDerivAt (fun s : ℝ => s ^ B - x j)
        ((B : ℝ) * (proj0 (rootBranch j B x)) ^ (B - 1))
        (proj0 (rootBranch j B x)) :=
      ((hasDerivAt_pow B _).sub_const (x j))
    have hcomp := HasFDerivAt.comp (rootBranch j B x) hpow.hasFDerivAt proj0.hasFDerivAt
    have eD : (ContinuousLinearMap.toSpanSingleton ℝ
          ((B : ℝ) * (proj0 (rootBranch j B x)) ^ (B - 1))).comp
          (proj0 : Blueprint.Space 1 →L[ℝ] ℝ) =
        (proj0 : Blueprint.Space 1 →L[ℝ] ℝ).comp
          (rootDerivMap B
            (proj0 (rootBranch j B x))) := by
      ext v
      have c1 : ((ContinuousLinearMap.toSpanSingleton ℝ
          ((B : ℝ) * (proj0 (rootBranch j B x)) ^ (B - 1))).comp
          (proj0 : Blueprint.Space 1 →L[ℝ] ℝ)) v =
          ((proj0 v) • ((B : ℝ) * (proj0 (rootBranch j B x)) ^ (B - 1))) := rfl
      have c2 : (((proj0 : Blueprint.Space 1 →L[ℝ] ℝ).comp
          (rootDerivMap B (proj0 (rootBranch j B x)))) v) =
          ((rootDerivMap B (proj0 (rootBranch j B x))) v 0) := rfl
      rw [c1, c2, ecomp v]
      show ((v (0 : Fin 1)) • _) = _ * _
      rw [smul_eq_mul]
      exact mul_comm _ _
    rw [eD] at hcomp
    have hfun : (fun y : Blueprint.Space 1 => rootEquation j B (Fin.append x y) 0) =
        (fun y => (y (0 : Fin 1)) ^ B - x j) := by
      funext y
      have e1 : (Fin.append x y) (Fin.natAdd N (0 : Fin 1)) = y 0 := by
        simp [Fin.append_right]
      have e2 : (Fin.append x y) (Fin.castAdd 1 j) = x j := by
        simp [Fin.append_left]
      simp only [rootEquation]
      rw [e1, e2]
    rw [hfun]
    exact hcomp
  have hH : HasFDerivAt (fun y : Blueprint.Space 1 => rootEquation j B (Fin.append x y))
      (rootDerivMap B (proj0 (rootBranch j B x))) (rootBranch j B x) :=
    hasFDerivAt_pi'' hCoord
  have hDf : fderiv ℝ (fun y : Blueprint.Space 1 => rootEquation j B (Fin.append x y))
      (rootBranch j B x) = rootDerivMap B (proj0 (rootBranch j B x)) := hH.fderiv
  rw [hDf]
  constructor
  · intro a b hab
    have e₁ : rootDeriv B (proj0 (rootBranch j B x)) * a 0 = rootDeriv B (proj0 (rootBranch j B x)) * b 0 := by
      have h := congrArg (fun v : Blueprint.Space 1 => v 0) hab
      simp only [ecomp] at h
      exact h
    have e2 : a 0 = b 0 := by
      have hne := rootDeriv_ne B hB hu_pos
      exact mul_left_cancel₀ hne e₁
    funext l
    have l0 : l = (0 : Fin 1) := by fin_cases l <;> rfl
    subst l0
    exact e2
  · intro w
    refine ⟨fun _ : Fin 1 => (rootDeriv B (proj0 (rootBranch j B x)))⁻¹ * w 0, ?_⟩
    funext l
    have l0 : l = (0 : Fin 1) := by fin_cases l <;> rfl
    subst l0
    rw [ecomp _]
    rw [← mul_assoc, mul_inv_cancel₀ (rootDeriv_ne B hB hu_pos), one_mul]

/-- The positive B-th-root regular graph. -/
private def rootGraph (j : Fin N) (B : ℕ) (hB : 1 ≤ B) : Blueprint.RegularGraph N 1 where
  base := {x | 0 < x j}
  base_open := isOpen_Ioi.preimage (continuous_apply _)
  branch := rootBranch j B
  branch_analytic := rootBranch_analytic j B
  equation := rootEquation j B
  ambient := rootAmbient j
  ambient_open := rootAmbient_open j
  equation_analytic := rootEquation_analytic j B (rootAmbient j)
  tied := by
    intro x hx
    exact root_tied j B hB x hx
  regular := by
    intro x hx
    exact root_regular_aux j B hB x hx
  unique := by
    intro x hx y hy hzero
    have h1 : (0 : ℝ) < (Fin.append x y) (Fin.castAdd 1 j) := hy.1
    have h2 : (0 : ℝ) < (Fin.append x y) (Fin.natAdd N (0 : Fin 1)) := hy.2
    have c1 : (Fin.append x y) (Fin.castAdd 1 j) = x j := by
      simp [Fin.append_left]
    have c2 : (Fin.append x y) (Fin.natAdd N (0 : Fin 1)) = y 0 := by
      simp [Fin.append_right]
    rw [c1] at h1
    rw [c2] at h2
    have hz : ((y (0 : Fin 1)) ^ B - x j) = 0 := by
      have hze : rootEquation j B (Fin.append x y) = 0 := hzero
      have hform : rootEquation j B (Fin.append x y) =
          (fun _ : Fin 1 => (y (0 : Fin 1)) ^ B - x j) := by
        funext l
        show (Fin.append x y) (Fin.natAdd N (0 : Fin 1)) ^ B -
            (Fin.append x y) (Fin.castAdd 1 j) = (y (0 : Fin 1)) ^ B - x j
        rw [c1, c2]
      rw [hform] at hze
      exact congrFun hze 0
    have hpow_eq : (y (0 : Fin 1)) ^ B = x j := sub_eq_zero.mp hz
    have hBne : (B : ℝ) ≠ 0 := by
      have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
      exact ne_of_gt hBpos
    have hround : ∀ v : ℝ, 0 < v → Real.rpow (v ^ B) ((1 : ℝ) / B) = v := by
      intro v hv
      have e1 : (v ^ B : ℝ) = Real.rpow v (B : ℝ) := (Real.rpow_natCast v B).symm
      have step1 : Real.rpow (v ^ B) ((1 : ℝ) / B) =
          Real.rpow (Real.rpow v (B : ℝ)) ((1 : ℝ) / B) := by rw [e1]
      have step2 : Real.rpow (Real.rpow v (B : ℝ)) ((1 : ℝ) / B) =
          Real.rpow v ((B : ℝ) * ((1 : ℝ) / B)) :=
        (Real.rpow_mul (le_of_lt hv) _ _).symm
      rw [step1, step2, mul_one_div_cancel hBne]
      exact Real.rpow_one v
    have yeq : y (0 : Fin 1) = Real.rpow (x j) ((1 : ℝ) / B) := by
      rw [← hpow_eq]
      exact (hround _ h2).symm
    funext l
    have l0 : l = (0 : Fin 1) := by fin_cases l <;> rfl
    subst l0
    show y 0 = rootBranch j B x 0
    show y 0 = Real.rpow (x j) ((1 : ℝ) / B)
    exact yeq

end RootGraph

/-- M3 bridge. -/
theorem M3_proof : rootGraphStatement := by
  intro N j B hB
  refine ⟨RootGraph.rootGraph j B hB, rfl, fun x => rfl⟩

/-- M4 bridge: positive roots converge. -/
theorem M4_proof : rootConvergeStatement := by
  intro t t₀ B hB hpos ht₀ ht
  have hnn : (0 : ℝ) ≤ (1 : ℝ) / B := by positivity
  exact ((Real.continuous_rpow_const hnn).tendsto _).comp ht

end Hilbert16.GeneratorJets
