import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.AdditiveB.Pending.FormalDerivAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalBox
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowState
import Hilbert16.Blueprint.PrimitiveModels
/-! # Formal entries of an analytic array are analytic -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem additiveBFormalBox_isOpen_local (S : AdditiveBSpec) (r₁ r₂ : ℝ) :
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

private theorem additiveBSlowState_joint_analytic_local (S : AdditiveBSpec) :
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

private theorem additiveBSlowState_at_formalState_local (S : AdditiveBSpec)
    (x : AdditiveBSlowArguments S) :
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

private theorem formalState_additiveBSlowState_local (S : AdditiveBSpec)
    (x : AdditiveBSlowArguments S) (u : ℂ) :
    formalState S (additiveBSlowState S x u) = u := by
  simp [formalState, additiveBSlowState]

private theorem additiveBSlowState_idempotent_local (S : AdditiveBSpec)
    (x : AdditiveBSlowArguments S) (u u' : ℂ) :
    additiveBSlowState S (additiveBSlowState S x u) u' = additiveBSlowState S x u' := by
  ext i
  induction i using Fin.addCases with
  | left i => simp [additiveBSlowState]
  | right i =>
      induction i using Fin.addCases with
      | left i =>
          fin_cases i
          simp [additiveBSlowState]
      | right i => simp [additiveBSlowState]

private theorem analyticOnNhd_parametricDeriv_local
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

private theorem analyticOnNhd_formalStateDeriv_local (S : AdditiveBSpec) (r₁ r₂ : ℝ)
    (f : AdditiveBSlowArguments S → ℂ)
    (hf : AnalyticOnNhd ℂ f (additiveBFormalBox S r₁ r₂)) :
    AnalyticOnNhd ℂ (formalStateDeriv S f) (additiveBFormalBox S r₁ r₂) := by
  let U := additiveBFormalBox S r₁ r₂
  have hUopen : IsOpen U := additiveBFormalBox_isOpen_local S r₁ r₂
  have hpState : AnalyticOnNhd ℂ (formalState S) U := by
    intro x hx
    unfold formalState
    exact (ContinuousLinearMap.proj (R := ℂ)
      (Fin.natAdd (S.slow.count + 1)
        (Fin.castAdd S.ordinaryDimension (0 : Fin 1)))).analyticAt x
  have hState := analyticOnNhd_parametricDeriv_local hUopen
    (fun z : ℂ × AdditiveBSlowArguments S => additiveBSlowState S z.2 z.1)
    (additiveBSlowState_joint_analytic_local S) (formalState S) hpState
    (fun x hx => additiveBSlowState_at_formalState_local S x) f hf
  change AnalyticOnNhd ℂ
    (fun x => deriv (fun s => f (additiveBSlowState S x s)) (formalState S x)) U at hState
  exact hState

/- Proof sketch. Put `g_d x := iteratedDeriv d (fun u => c e.transform e.index j
(additiveBSlowState S x u)) (formalState S x)`, so `additiveBFormalEntry c e j = g_{e.stateOrder}`.
Since `additiveBSlowState S (additiveBSlowState S x u) u' = additiveBSlowState S x u'` and
`formalState S (additiveBSlowState S x u) = u`, `iteratedDeriv (d + 1) = deriv ∘ iteratedDeriv d`
(`iteratedDeriv_succ`) gives `g_{d+1} = formalStateDeriv S g_d` as functions. Induction on `d`
with `analyticOnNhd_formalStateDeriv_formalEuler` (first conjunct); `g_0 = c e.transform e.index j`
(`iteratedDeriv_zero`, `additiveBSlowState S x (formalState S x) = x`). -/
/-- The formal entries (with any state derivative) of an array analytic on a formal box are
analytic on that box. Source: `06-additive.tex:285–316,505–512`. -/
theorem analyticOnNhd_additiveBFormalEntry (S : AdditiveBSpec) (c : AdditiveBFormalArray S)
    (r₁ r₂ : ℝ) (hc : ∀ kind μ j, AnalyticOnNhd ℂ (c kind μ j) (additiveBFormalBox S r₁ r₂))
    (e : AdditiveBSlowEntry S) (j : ℕ) :
    AnalyticOnNhd ℂ (additiveBFormalEntry c e j) (additiveBFormalBox S r₁ r₂) := by
  let U := additiveBFormalBox S r₁ r₂
  let f : AdditiveBSlowArguments S → ℂ := fun x => c e.transform e.index j x
  let g : ℕ → AdditiveBSlowArguments S → ℂ := fun d x =>
    iteratedDeriv d (fun u => f (additiveBSlowState S x u)) (formalState S x)
  have hzero : g 0 = f := by
    funext x
    simp only [g, iteratedDeriv_zero]
    rw [additiveBSlowState_at_formalState_local]
  have hrec (d : ℕ) : g (d + 1) = formalStateDeriv S (g d) := by
    funext x
    dsimp [g, formalStateDeriv]
    rw [iteratedDeriv_succ]
    apply congrArg (fun h : ℂ → ℂ => deriv h (formalState S x))
    funext u
    simp only [formalState_additiveBSlowState_local, additiveBSlowState_idempotent_local]
  have hanalytic : ∀ d, AnalyticOnNhd ℂ (g d) U := by
    intro d
    induction d with
    | zero =>
        rw [hzero]
        exact hc e.transform e.index j
    | succ d ih =>
        simpa only [Nat.succ_eq_add_one, hrec d] using
          (analyticOnNhd_formalStateDeriv_local S r₁ r₂ (g d) ih)
  change AnalyticOnNhd ℂ (g e.stateOrder) U
  exact hanalytic e.stateOrder

end Hilbert16.AdditiveB
