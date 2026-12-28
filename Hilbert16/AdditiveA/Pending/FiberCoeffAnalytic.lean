import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.FormalTransform
import Hilbert16.AdditiveA.Pending.FormalGraphAnalytic
import Hilbert16.AdditiveA.Pending.FormalTransformAnalytic
import Hilbert16.Blueprint.PrimitiveModels
/-! # Fiber Taylor coefficients of the formal fiber change are analytic -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem formalFiber_iteratedDeriv_slice
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Set (E × ℂ)} (hW : IsOpen W) {G : E × ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G W) (x : E) (hx : (x, 0) ∈ W) (j : ℕ) :
    iteratedDeriv j (fun v => G (x, v)) 0 =
      iteratedFDeriv ℂ j G (x, 0) (fun _ => (0, 1)) := by
  let a : E × ℂ := (x, 0)
  let S : Set (E × ℂ) := (fun z : E × ℂ => z + a) ⁻¹' W
  let L : ℂ →L[ℂ] E × ℂ := ContinuousLinearMap.inr ℂ E ℂ
  let T : E × ℂ → ℂ := fun z => G (z + a)
  have hSopen : IsOpen S := by
    change IsOpen ((fun z : E × ℂ => z + a) ⁻¹' W)
    exact hW.preimage (continuous_id.add continuous_const)
  have hPreopen : IsOpen (L ⁻¹' S) := hSopen.preimage L.continuous
  have haS : (0 : E × ℂ) ∈ S := by
    change (0 : E × ℂ) + a ∈ W
    simpa [a] using hx
  have hL0 : L 0 ∈ S := by
    change L 0 + a ∈ W
    simpa [L, a] using hx
  have hT : ContDiffOn ℂ j T S := by
    intro z hz
    have hzW : z + a ∈ W := hz
    have hshift : AnalyticAt ℂ (fun y : E × ℂ => y + a) z := by fun_prop
    have hanalytic : AnalyticAt ℂ T z := by
      change AnalyticAt ℂ (G ∘ fun y : E × ℂ => y + a) z
      exact AnalyticAt.comp (f := fun y : E × ℂ => y + a) (hG (z + a) hzW) hshift
    exact hanalytic.contDiffAt.contDiffWithinAt
  have hcomp := L.iteratedFDerivWithin_comp_right (f := T) hT hSopen.uniqueDiffOn
    hPreopen.uniqueDiffOn hL0 (i := j) le_rfl
  have hTwithin : iteratedFDerivWithin ℂ j T S (0, 0) = iteratedFDeriv ℂ j T (0, 0) :=
    iteratedFDerivWithin_of_isOpen j hSopen (x := (0, 0)) (by
      change (0 : E × ℂ) + a ∈ W
      simpa [a] using hx)
  have hLinewithin :
      iteratedFDerivWithin ℂ j (T ∘ L) (L ⁻¹' S) 0 =
        iteratedFDeriv ℂ j (T ∘ L) 0 :=
    iteratedFDerivWithin_of_isOpen j hPreopen (x := 0) (by simpa using haS)
  have hEval := congrArg (fun f => f (fun _ : Fin j => (1 : ℂ))) hcomp
  have hcompEval :
      iteratedFDeriv ℂ j (T ∘ L) 0 (fun _ : Fin j => (1 : ℂ)) =
        iteratedFDeriv ℂ j T (0, 0) (fun _ : Fin j => (0, 1)) := by
    rw [← hLinewithin, ← hTwithin]
    simpa [L, ContinuousMultilinearMap.compContinuousLinearMap_apply] using hEval
  have hslice : (fun v : ℂ => G (x, v)) = T ∘ L := by
    funext v
    simp [T, L, a]
  calc
    iteratedDeriv j (fun v => G (x, v)) 0 =
        iteratedFDeriv ℂ j (fun v => G (x, v)) 0 (fun _ : Fin j => (1 : ℂ)) := by
      rw [iteratedDeriv_eq_iteratedFDeriv]
    _ = iteratedFDeriv ℂ j (T ∘ L) 0 (fun _ : Fin j => (1 : ℂ)) := by rw [hslice]
    _ = iteratedFDeriv ℂ j T 0 (fun _ : Fin j => (0, 1)) := hcompEval
    _ = iteratedFDeriv ℂ j G (x, 0) (fun _ : Fin j => (0, 1)) := by
      have hshift := iteratedFDeriv_comp_add_right (𝕜 := ℂ) (f := G) j a (0 : E × ℂ)
      have heval := congrArg (fun f : ContinuousMultilinearMap ℂ (fun _ : Fin j => E × ℂ) ℂ =>
        f (fun _ : Fin j => (0, 1))) hshift
      simpa [T, a] using heval

private theorem formalFiber_analyticOnNhd_iteratedDeriv_snd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Set (E × ℂ)} (hW : IsOpen W) {G : E × ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G W) (j : ℕ) :
    AnalyticOnNhd ℂ (fun x => iteratedDeriv j (fun v => G (x, v)) 0)
      {x | (x, 0) ∈ W} := by
  let A : Set E := {x | (x, 0) ∈ W}
  let v : Fin j → E × ℂ := fun _ => (0, 1)
  let ev : (ContinuousMultilinearMap ℂ (fun _ : Fin j => E × ℂ) ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f => f v
        map_add' := by intro f g; simp
        map_smul' := by intro c f; simp }
      (∏ i, ‖v i‖) (by intro f; simpa [mul_comm] using (f.le_opNorm v))
  have hAopen : IsOpen A := by
    change IsOpen ((fun x : E => (x, (0 : ℂ))) ⁻¹' W)
    exact hW.preimage (ContinuousLinearMap.inl ℂ E ℂ).continuous
  have hder : AnalyticOnNhd ℂ (fun y : E × ℂ => iteratedFDeriv ℂ j G y v) W := by
    have hc := ev.comp_analyticOnNhd (hG.iteratedFDeriv_of_isOpen hW j)
    have hEq : W.EqOn (fun y : E × ℂ => ev (iteratedFDeriv ℂ j G y))
        (fun y => iteratedFDeriv ℂ j G y v) := by
      intro y hy
      simp [ev, LinearMap.mkContinuous_apply]
    exact AnalyticOnNhd.congr hW hc hEq
  have hpair : AnalyticOnNhd ℂ (fun x : E => (x, (0 : ℂ))) A := by
    have hp := (ContinuousLinearMap.inl ℂ E ℂ).analyticOnNhd (s := A)
    have hpEq : A.EqOn (fun x : E => ContinuousLinearMap.inl ℂ E ℂ x)
        (fun x => (x, (0 : ℂ))) := by
      intro x hx
      simp [ContinuousLinearMap.inl_apply]
    exact AnalyticOnNhd.congr hAopen hp hpEq
  have hcomp := hder.comp hpair (by intro x hx; exact hx)
  have hEq : A.EqOn (fun x : E => iteratedFDeriv ℂ j G (x, 0) v)
      (fun x => iteratedDeriv j (fun w => G (x, w)) 0) := by
    intro x hx
    exact (formalFiber_iteratedDeriv_slice hW hG x hx j).symm
  have hcomp' : AnalyticOnNhd ℂ (fun x : E => iteratedFDeriv ℂ j G (x, 0) v) A := by
    simpa [A, Function.comp_def] using hcomp
  exact AnalyticOnNhd.congr hAopen hcomp' hEq

/- Proof sketch. `f p = formalTransform S j p.1 p.2` is analytic on the open set
`formalRoom S ρ₀ η₀ ×ˢ ball 0 (S.stateRadius / 4)` (`formal_transform_analytic`). Near `(Y, 0)`,
`iteratedDeriv m (fun u => f (Y, u)) 0 = iteratedFDeriv ℂ m f (Y, 0) (fun _ => (0, 1))`
(the slice `u ↦ (Y, u)` is `(Y, 0) + inr`; `iteratedFDeriv` of a composition with a
translation and a continuous linear map, `ContinuousLinearMap.iteratedFDeriv_comp_right`, valid
because `f` is analytic hence `ContDiff` near the slice). `AnalyticOnNhd.iteratedFDeriv` makes
`p ↦ iteratedFDeriv ℂ m f p` analytic; compose with `Y ↦ (Y, 0)` and evaluate at the constant
vector (a continuous linear map on multilinear maps). -/
/-- The `m`-th fiber Taylor coefficient of a formal fiber change coefficient is
analytic on the formal room. -/
theorem formal_fiber_coeff_analytic (S : AdditiveASpec) {ρ₀ η₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hηS : η₀ ≤ S.parameterRadius) (m j : ℕ) :
    AnalyticOnNhd ℂ (fun Y => iteratedDeriv m (formalTransform S j Y) 0 / (m.factorial : ℂ))
      (formalRoom S ρ₀ η₀) := by
  have hroom : IsOpen (formalRoom S ρ₀ η₀) :=
    (formal_graph_analytic S hρ₀ hρS hρ1 hη₀ hηS).1
  let W : Set (FormalPoint S × ℂ) :=
    formalRoom S ρ₀ η₀ ×ˢ Metric.ball (0 : ℂ) (S.stateRadius / 4)
  have hW : IsOpen W := hroom.prod isOpen_ball
  let f : FormalPoint S × ℂ → ℂ := fun p => formalTransform S j p.1 p.2
  have hf : AnalyticOnNhd ℂ f W := (formal_transform_analytic S hρ₀ hρS hρ1 hη₀ hηS j).1
  have hslice := formalFiber_analyticOnNhd_iteratedDeriv_snd hW hf m
  have hzero : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (S.stateRadius / 4) := by
    simpa [Metric.mem_ball] using
      (div_pos S.stateRadius_positive (by norm_num : (0 : ℝ) < 4))
  have hcoeff : AnalyticOnNhd ℂ
      (fun Y => iteratedDeriv m (fun u => formalTransform S j Y u) 0)
      (formalRoom S ρ₀ η₀) := by
    intro Y hY
    exact hslice Y ⟨hY, hzero⟩
  have hconst : AnalyticOnNhd ℂ (fun _ : FormalPoint S => (m.factorial : ℂ)⁻¹)
      (formalRoom S ρ₀ η₀) :=
    analyticOnNhd_const (𝕜 := ℂ) (s := formalRoom S ρ₀ η₀) (v := (m.factorial : ℂ)⁻¹)
  have hmul := hcoeff.mul hconst
  exact AnalyticOnNhd.congr hroom hmul (by
    intro Y hY
    simp [div_eq_mul_inv])

end Hilbert16.AdditiveA
