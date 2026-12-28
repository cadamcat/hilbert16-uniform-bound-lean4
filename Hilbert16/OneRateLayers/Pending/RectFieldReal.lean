import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.OneRateBoxOpen
/-!
# The rectified field is real at real points
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

private theorem complexify_append {m n : ℕ} (u : Space m) (v : Space n) :
    complexify (Fin.append u v) = Fin.append (complexify u) (complexify v) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [complexify]

private theorem append_congr {m n : ℕ} {α : Sort*}
    {u u' : Fin m → α} {v v' : Fin n → α}
    (hu : u = u') (hv : v = v') : Fin.append u v = Fin.append u' v' := by
  cases hu
  cases hv
  rfl

/- Proof sketch. The analytic state slice is real on a neighborhood of the real state, since the box is open and `R.flow_real` identifies the slice with the real base flow. Its imaginary part therefore vanishes locally, so the complex state derivative is real. The field identity expresses the rectified field as the inverse derivative times the original field at a coerced real vector; `R.field_room` puts that vector in the domain, and `S.field.real_values` makes the original field value real. -/
/-- The rectified field takes real values at real slow times, states, parameters and fast variables. -/
theorem rectField_real {S : LayerSpec} (R : LayerRectification S) {s y : ℝ}
    {η : Space S.ordinaryDimension} (hx : ((s : ℂ), (y : ℂ), complexify η) ∈ rectBox R)
    {e : Space (layerFastDimension S)} (he : ‖complexify e‖ < R.fastRadius) :
    (R.field (((s : ℂ), (y : ℂ), complexify η), complexify e)).im = 0 := by
  let x : OneRatePoint S.ordinaryDimension := ((s : ℂ), (y : ℂ), complexify η)
  let E : ComplexSpace (layerFastDimension S) := complexify e
  let P := Fin.append (Fin.append (Fin.append (Fin.append
    (fun _ : Fin 1 => x.1) (fun i => E (Fin.castAdd S.right.count i)))
    (fun i => E (Fin.natAdd S.left.count i))) (fun _ : Fin 1 => R.flow x)) x.2.2
  let p : Space (1 + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
    Fin.append (Fin.append (Fin.append (Fin.append
      (fun _ : Fin 1 => s)
      (fun i => e (Fin.castAdd S.right.count i)))
      (fun i => e (Fin.natAdd S.left.count i)))
      (fun _ : Fin 1 => S.base.flow (η, s, y))) η
  have hflow : R.flow x = (S.base.flow (η, s, y) : ℂ) := by
    exact R.flow_real s y η hx
  have hP : P = complexify p := by
    dsimp only [P, p]
    rw [complexify_append, complexify_append, complexify_append, complexify_append]
    apply append_congr
    · apply append_congr
      · apply append_congr
        · apply append_congr
          · funext i
            simp [complexify, x]
          · funext i
            simp [complexify, E]
        · funext i
          simp [complexify, E]
      · funext i
        simp [complexify, hflow]
    · funext i
      simp [complexify, x]
  have hroom : P ∈ S.field.domain := by
    exact R.field_room x E hx he
  have hdomain : complexify p ∈ S.field.domain := by
    rw [← hP]
    exact hroom
  have hvalue : (S.field.value P).im = 0 := by
    rw [hP]
    exact S.field.real_values p hdomain
  let f : ℂ → ℂ := fun z => R.flow (x.1, z, x.2.2)
  let realSlice : ℝ → OneRatePoint S.ordinaryDimension :=
    fun t => ((s : ℂ), (t : ℂ), complexify η)
  have hslice_cont : ContinuousAt realSlice y := by
    fun_prop
  have hslice_box : ∀ᶠ t : ℝ in 𝓝 y, realSlice t ∈ rectBox R :=
    hslice_cont.eventually_mem (by
      simpa [realSlice] using
        (oneRateBox_isOpen S.base.stateCenter S.base.parameterCenter
          R.timeRadius R.stateRadius R.parameterRadius).mem_nhds hx)
  have hanalytic : AnalyticAt ℂ f (y : ℂ) := by
    have hin : AnalyticAt ℂ (fun z : ℂ => (x.1, z, x.2.2)) (y : ℂ) :=
      analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
    have heq : (fun z : ℂ => (x.1, z, x.2.2)) (y : ℂ) = x := by
      simp [x]
    simpa [f, Function.comp_def] using
      (R.flow_analytic x hx).comp_of_eq hin heq
  have hcomplex : HasDerivAt f (deriv f (y : ℂ)) (y : ℂ) :=
    hanalytic.differentiableAt.hasDerivAt
  have him : HasDerivAt (fun t : ℝ => (f (t : ℂ)).im)
      (deriv f (y : ℂ)).im y := by
    simpa only [Function.comp_def, Complex.imCLM_apply] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hcomplex.comp_ofReal
  have hnear : (fun t : ℝ => (f (t : ℂ)).im) =ᶠ[𝓝 y] 0 := by
    filter_upwards [hslice_box] with t ht
    have hreal := R.flow_real s t η ht
    simp [f, x, hreal]
  have hderiv :
      (deriv (fun z : ℂ => R.flow (x.1, z, x.2.2)) x.2.1).im = 0 := by
    have hzero := hnear.deriv_eq
    have hdf : (deriv f (y : ℂ)).im = 0 := by
      simpa only [him.deriv, Pi.zero_def, deriv_const] using hzero
    simpa [f, x] using hdf
  have hdinv :
      ((deriv (fun z : ℂ => R.flow (x.1, z, x.2.2)) x.2.1)⁻¹).im = 0 := by
    rw [Complex.inv_im, hderiv]
    simp
  rw [R.field_identity x E hx he]
  rw [Complex.mul_im, hdinv, hvalue]
  simp

end Hilbert16.OneRateLayers
