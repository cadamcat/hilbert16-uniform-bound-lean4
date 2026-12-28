import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalBox
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowState
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
/-! # State derivatives and the Euler operator preserve analyticity on formal boxes -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Asymptotics
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem additiveBFormalBox_isOpen (S : AdditiveBSpec) (r₁ r₂ : ℝ) :
    IsOpen (additiveBFormalBox S r₁ r₂) := by
  have hprofiles : Continuous (fun x : AdditiveBSlowArguments S =>
      ‖fun i : Fin (S.slow.count + 1) =>
        x (Fin.castAdd (1 + S.ordinaryDimension) i)‖) := by
    fun_prop
  have hordinary : Continuous (fun x : AdditiveBSlowArguments S =>
      ‖(fun i : Fin (1 + S.ordinaryDimension) =>
        x (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖) := by
    fun_prop
  rw [additiveBFormalBox]
  exact (hprofiles.isOpen_preimage (Iio r₁) isOpen_Iio).inter
    (hordinary.isOpen_preimage (Iio r₂) isOpen_Iio)

private theorem additiveBSlowState_joint_analytic (S : AdditiveBSpec) :
    AnalyticOnNhd ℂ
      (fun z : ℂ × AdditiveBSlowArguments S => additiveBSlowState S z.2 z.1) univ := by
  intro z hz
  apply AnalyticAt.pi
  intro i
  induction i using Fin.addCases with
  | left i =>
      have hcoord : AnalyticAt ℂ
          (fun w : ℂ × AdditiveBSlowArguments S =>
            w.2 (Fin.castAdd (1 + S.ordinaryDimension) i)) z :=
        ((ContinuousLinearMap.proj (R := ℂ)
          (Fin.castAdd (1 + S.ordinaryDimension) i)).analyticAt z.2).comp analyticAt_snd
      simpa [additiveBSlowState] using hcoord
  | right i =>
      induction i using Fin.addCases with
      | left i =>
          fin_cases i
          simpa [additiveBSlowState] using
            (analyticAt_fst : AnalyticAt ℂ
              (fun w : ℂ × AdditiveBSlowArguments S => w.1) z)
      | right i =>
          have hcoord : AnalyticAt ℂ
              (fun w : ℂ × AdditiveBSlowArguments S =>
                w.2 (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))) z :=
            ((ContinuousLinearMap.proj (R := ℂ)
              (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))).analyticAt z.2).comp
                analyticAt_snd
          simpa [additiveBSlowState] using hcoord

private def formalProfileVelocity (S : AdditiveBSpec)
    (x : AdditiveBSlowArguments S) : AdditiveBSlowArguments S :=
  Fin.append
    (fun i => (additiveSlowWeight S.slow i : ℂ) * formalProfiles S x i)
    (fun _ : Fin (1 + S.ordinaryDimension) => 0)

private theorem hasDerivAt_complexExp_zero : HasDerivAt Complex.exp 1 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have h12 : (1 : ℕ) < 2 := by norm_num
  refine (IsBigO.of_bound (1 : ℝ) ?_).trans_isLittleO (isLittleO_pow_id h12)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
  have hzball : ‖z‖ < (1 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hz' : ‖z‖ ≤ 1 := hzball.le
  simpa [Complex.exp_zero, norm_pow] using Complex.exp_bound_sq (0 : ℂ) z hz'

private theorem hasDerivAt_complexExp_mul_zero (a : ℂ) :
    HasDerivAt (fun s : ℂ => Complex.exp (a * s)) a 0 := by
  let L : ℂ →L[ℂ] ℂ := ContinuousLinearMap.toSpanSingleton ℂ a
  have hlin : HasFDerivAt (fun s : ℂ => a * s) L 0 := by
    have hL : HasFDerivAt (fun s : ℂ => L s) L 0 := L.hasFDerivAt
    simpa [L, smul_eq_mul, mul_comm] using hL
  have hExp0 : HasDerivAt Complex.exp 1 (a * 0) := by
    simpa using hasDerivAt_complexExp_zero
  have hcomp := hExp0.hasFDerivAt.comp 0 hlin
  simpa [L, Function.comp_def, smul_eq_mul, Complex.exp_zero] using hcomp.hasDerivAt

private theorem hasDerivAt_scaledProfile (a c : ℂ) :
    HasDerivAt (fun s : ℂ => Complex.exp (a * s) * c) (a * c) 0 := by
  let L : ℂ →L[ℂ] ℂ := ContinuousLinearMap.toSpanSingleton ℂ c
  have hmul : HasFDerivAt (fun z : ℂ => z * c) L (Complex.exp (a * 0)) := by
    have hL : HasFDerivAt (fun z : ℂ => L z) L (Complex.exp (a * 0)) := L.hasFDerivAt
    simpa [L, smul_eq_mul] using hL
  have hcomp := hmul.comp 0 (hasDerivAt_complexExp_mul_zero a).hasFDerivAt
  simpa [L, Function.comp_def, smul_eq_mul] using hcomp.hasDerivAt

private theorem formalProfileVelocity_analytic (S : AdditiveBSpec)
    {U : Set (AdditiveBSlowArguments S)} :
    AnalyticOnNhd ℂ (formalProfileVelocity S) U := by
  intro x hx
  apply AnalyticAt.pi
  intro i
  induction i using Fin.addCases with
  | left i =>
      have hcoord : AnalyticAt ℂ
          (fun y : AdditiveBSlowArguments S =>
            y (Fin.castAdd (1 + S.ordinaryDimension) i)) x :=
        (ContinuousLinearMap.proj (R := ℂ)
          (Fin.castAdd (1 + S.ordinaryDimension) i)).analyticAt x
      have hterm : AnalyticAt ℂ
          (fun y : AdditiveBSlowArguments S =>
            (additiveSlowWeight S.slow i : ℂ) *
              y (Fin.castAdd (1 + S.ordinaryDimension) i)) x :=
        analyticAt_const.mul hcoord
      simpa [formalProfileVelocity, formalProfiles] using hterm
  | right i =>
      simpa [formalProfileVelocity] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : AdditiveBSlowArguments S => (0 : ℂ)) x)

private theorem formalEuler_analytic (S : AdditiveBSpec)
    {U : Set (AdditiveBSlowArguments S)} (hU : IsOpen U)
    (f : AdditiveBSlowArguments S → ℂ)
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (formalEuler S f) U := by
  have hderiv : AnalyticOnNhd ℂ (fun x => fderiv ℂ f x) U := hf.fderiv
  have hvelocity : AnalyticOnNhd ℂ (formalProfileVelocity S) U :=
    formalProfileVelocity_analytic S
  let term (i : Fin (S.slow.count + 1 + (1 + S.ordinaryDimension)))
      (x : AdditiveBSlowArguments S) : ℂ :=
    formalProfileVelocity S x i *
      fderiv ℂ f x (Pi.single i (1 : ℂ))
  have hcoeff (i : Fin (S.slow.count + 1 + (1 + S.ordinaryDimension))) :
      AnalyticOnNhd ℂ (fun x => formalProfileVelocity S x i) U := by
    exact (ContinuousLinearMap.proj (R := ℂ) i).comp_analyticOnNhd hvelocity
  have hpartial (i : Fin (S.slow.count + 1 + (1 + S.ordinaryDimension))) :
      AnalyticOnNhd ℂ (fun x => fderiv ℂ f x (Pi.single i (1 : ℂ))) U :=
    let ev : (AdditiveBSlowArguments S →L[ℂ] ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ) : AdditiveBSlowArguments S)
    ev.comp_analyticOnNhd hderiv
  have hterm (i : Fin (S.slow.count + 1 + (1 + S.ordinaryDimension))) :
      AnalyticOnNhd ℂ (term i) U := by
    change AnalyticOnNhd ℂ
      (fun x => formalProfileVelocity S x i *
        fderiv ℂ f x (Pi.single i (1 : ℂ))) U
    exact (hcoeff i).mul (hpartial i)
  have hsum : AnalyticOnNhd ℂ
      (∑ i : Fin (S.slow.count + 1 + (1 + S.ordinaryDimension)), term i) U :=
    Finset.analyticOnNhd_sum Finset.univ (fun i _ => hterm i)
  apply AnalyticOnNhd.congr hU hsum
  intro x hx
  have hscale : HasDerivAt (fun s : ℂ => formalProfileScale S s x)
      (formalProfileVelocity S x) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    induction i using Fin.addCases with
    | left i =>
        have h := hasDerivAt_scaledProfile
          (additiveSlowWeight S.slow i : ℂ) (formalProfiles S x i)
        simpa [formalProfileScale, formalProfiles, formalProfileVelocity] using h
    | right i =>
        have h : HasDerivAt (fun _ : ℂ => x (Fin.natAdd (S.slow.count + 1) i)) 0 0 :=
          hasDerivAt_const 0 _
        simpa [formalProfileScale, formalProfileVelocity] using h
  have hscale0 : formalProfileScale S 0 x = x := by
    ext i
    induction i using Fin.addCases with
    | left i => simp [formalProfileScale, formalProfiles]
    | right i => simp [formalProfileScale]
  have hxscale : formalProfileScale S 0 x ∈ U := by rw [hscale0]; exact hx
  have hcomp := (hf (formalProfileScale S 0 x) hxscale).differentiableAt.hasFDerivAt.comp
    0 hscale.hasFDerivAt
  have hderivEq : formalEuler S f x =
      fderiv ℂ f x (formalProfileVelocity S x) := by
    unfold formalEuler
    simpa [hscale0, Function.comp_def] using hcomp.hasDerivAt.deriv
  have hdecomp : formalProfileVelocity S x =
      ∑ i : Fin (S.slow.count + 1 + (1 + S.ordinaryDimension)),
        Pi.single i (formalProfileVelocity S x i) := by
    ext i
    simp
  have hlinear : fderiv ℂ f x (formalProfileVelocity S x) =
      ∑ i : Fin (S.slow.count + 1 + (1 + S.ordinaryDimension)),
        formalProfileVelocity S x i *
          fderiv ℂ f x (Pi.single i (1 : ℂ)) := by
    calc
      fderiv ℂ f x (formalProfileVelocity S x) =
          fderiv ℂ f x
            (∑ i : Fin (S.slow.count + 1 + (1 + S.ordinaryDimension)),
              Pi.single i (formalProfileVelocity S x i)) := congrArg (fderiv ℂ f x) hdecomp
      _ = ∑ i : Fin (S.slow.count + 1 + (1 + S.ordinaryDimension)),
          fderiv ℂ f x (Pi.single i (formalProfileVelocity S x i)) := by rw [map_sum]
      _ = ∑ i : Fin (S.slow.count + 1 + (1 + S.ordinaryDimension)),
          formalProfileVelocity S x i *
            fderiv ℂ f x (Pi.single i (1 : ℂ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hsingle : Pi.single i (formalProfileVelocity S x i) =
              formalProfileVelocity S x i • Pi.single i (1 : ℂ) := by
            ext j
            simp [Pi.single_apply, smul_eq_mul]
          rw [hsingle, map_smul, smul_eq_mul]
  simpa only [Finset.sum_apply] using (calc
    formalEuler S f x = fderiv ℂ f x (formalProfileVelocity S x) := hderivEq
    _ = ∑ i : Fin (S.slow.count + 1 + (1 + S.ordinaryDimension)), term i x := by
      rw [hlinear]).symm

private theorem analyticOnNhd_parametricDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) (ψ : ℂ × E → E)
    (hψ : AnalyticOnNhd ℂ ψ univ) (p : E → ℂ)
    (hp : AnalyticOnNhd ℂ p U)
    (hbase : ∀ x ∈ U, ψ (p x, x) = x)
    (f : E → ℂ) (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (fun x => deriv (fun s => f (ψ (s, x))) (p x)) U := by
  let V : Set (ℂ × E) := {z | ψ z ∈ U}
  let G : ℂ × E → ℂ := fun z => f (ψ z)
  have hVopen : IsOpen V := hU.preimage hψ.continuous
  have hG : AnalyticOnNhd ℂ G V := by
    intro z hz
    exact (hf (ψ z) hz).comp (hψ z (Set.mem_univ _))
  have hderiv : AnalyticOnNhd ℂ (fun z => fderiv ℂ G z) V :=
    hG.fderiv_of_isOpen hVopen
  let e : (ℂ × E →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ (1, 0)
  have hEval : AnalyticOnNhd ℂ (fun z => fderiv ℂ G z (1, 0)) V :=
    e.comp_analyticOnNhd hderiv
  have hid : AnalyticOnNhd ℂ (fun x : E => x) U := analyticOnNhd_id
  have hpair : AnalyticOnNhd ℂ (fun x : E => (p x, x)) U := hp.prod hid
  have hpairMaps : ∀ x ∈ U, (p x, x) ∈ V := by
    intro x hx
    change ψ (p x, x) ∈ U
    rw [hbase x hx]
    exact hx
  have hcomp : AnalyticOnNhd ℂ
      (fun x => fderiv ℂ G (p x, x) (1, 0)) U := hEval.comp hpair hpairMaps
  have hEq : Set.EqOn (fun x => fderiv ℂ G (p x, x) (1, 0))
      (fun x => deriv (fun s => f (ψ (s, x))) (p x)) U := by
    intro x hx
    let z : ℂ × E := (p x, x)
    have hz : z ∈ V := by
      change ψ (p x, x) ∈ U
      rw [hbase x hx]
      exact hx
    have hcompDeriv := (hG z hz).differentiableAt.hasFDerivAt.comp (p x)
      (hasFDerivAt_prodMk_left (𝕜 := ℂ) (p x) x)
    have hderivEq : deriv (fun s => f (ψ (s, x))) (p x) =
        fderiv ℂ G (p x, x) (1, 0) := by
      simpa [G, z, Function.comp_def] using hcompDeriv.hasDerivAt.deriv
    exact hderivEq.symm
  exact AnalyticOnNhd.congr hU hcomp hEq

/- Proof sketch. The box `additiveBFormalBox S r₁ r₂` is open (sup-norm balls in the profile and
ordinary coordinates). (State.) `g(u, x) := f (additiveBSlowState S x u)` is analytic near
`(formalState S x, x)` for `x` in the box, since `additiveBSlowState S x (formalState S x) = x` and
`(u, x) ↦ additiveBSlowState S x u` is continuous linear-affine; then
`formalStateDeriv S f x = fderiv ℂ g (formalState S x, x) (1, 0)` composed with the analytic map
`x ↦ (formalState S x, x)`; `AnalyticOnNhd.fderiv` and analytic evaluation. (Euler.)
`formalProfileScale S 0 x = x`; `(s, x) ↦ formalProfileScale S s x` is analytic (entries
`exp (r_i s) * x_i`), and maps a neighbourhood of `(0, x)` into the box; the same argument with
the direction `(1, 0)` at `(0, x)`. -/
/-- On a formal box, the state derivative and the weighted Euler operator of an analytic
function are analytic. Source: `06-additive.tex:475–480,505–512`. -/
theorem analyticOnNhd_formalStateDeriv_formalEuler (S : AdditiveBSpec) (r₁ r₂ : ℝ)
    (f : AdditiveBSlowArguments S → ℂ) (hf : AnalyticOnNhd ℂ f (additiveBFormalBox S r₁ r₂)) :
    AnalyticOnNhd ℂ (formalStateDeriv S f) (additiveBFormalBox S r₁ r₂) ∧
      AnalyticOnNhd ℂ (formalEuler S f) (additiveBFormalBox S r₁ r₂) := by
  let U := additiveBFormalBox S r₁ r₂
  have hUopen : IsOpen U := additiveBFormalBox_isOpen S r₁ r₂
  have hpState : AnalyticOnNhd ℂ (formalState S) U := by
    intro x hx
    unfold formalState
    exact (ContinuousLinearMap.proj (R := ℂ)
      (Fin.natAdd (S.slow.count + 1)
        (Fin.castAdd S.ordinaryDimension (0 : Fin 1)))).analyticAt x
  have hStateBase (x : AdditiveBSlowArguments S) (hx : x ∈ U) :
      additiveBSlowState S x (formalState S x) = x := by
    ext i
    induction i using Fin.addCases with
    | left i => simp [additiveBSlowState]
    | right i =>
        induction i using Fin.addCases with
        | left i =>
            fin_cases i
            simp [additiveBSlowState, formalState]
        | right i => simp [additiveBSlowState]
  have hState := analyticOnNhd_parametricDeriv hUopen
    (fun z : ℂ × AdditiveBSlowArguments S => additiveBSlowState S z.2 z.1)
    (additiveBSlowState_joint_analytic S) (formalState S) hpState hStateBase f hf
  have hEuler := formalEuler_analytic S hUopen f hf
  change AnalyticOnNhd ℂ
    (fun x => deriv (fun s => f (additiveBSlowState S x s)) (formalState S x)) U at hState
  change AnalyticOnNhd ℂ
    (fun x => deriv (fun s => f (formalProfileScale S s x)) 0) U at hEuler
  exact ⟨hState, hEuler⟩

end Hilbert16.AdditiveB
