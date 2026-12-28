import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.FlowExtension
/-!
# The rectified layer field of a flow extension

Dividing the original layer field by the state derivative of the extended
base flow gives the rectified field on a common fast disk.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Filter ContinuousLinearMap
open scoped Topology

private def rectificationArguments {S : LayerSpec} (E : LayerFlowExtension S)
    (x : OneRatePoint S.ordinaryDimension)
    (F : ComplexSpace (layerFastDimension S)) :
    ComplexSpace (1 + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append
    (Fin.append
      (Fin.append
        (Fin.append (fun _ : Fin 1 => x.1)
          (fun i => F (Fin.castAdd S.right.count i)))
        (fun i => F (Fin.natAdd S.left.count i)))
      (fun _ : Fin 1 => E.flow x))
    x.2.2

private def rectificationStateDirection {S : LayerSpec} : OneRatePoint S.ordinaryDimension :=
  (0, 1, 0)

private def rectificationStatePartial {S : LayerSpec} (E : LayerFlowExtension S)
    (x : OneRatePoint S.ordinaryDimension) : ℂ :=
  fderiv ℂ E.flow x rectificationStateDirection

private theorem local_comp_hasDerivAt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {f : V → ℂ} {L : V →L[ℂ] ℂ} {g : ℂ → V}
    {v : V} {x : ℂ} (hf : HasFDerivAt f L (g x)) (hg : HasDerivAt g v x) :
    HasDerivAt (fun z => f (g z)) (L v) x := by
  let G : ℂ →L[ℂ] V := toSpanSingleton ℂ v
  have hfFilter : HasFDerivAtFilter f L
      (𝓝 (g x) ×ˢ pure (g x)) := hf.hasFDerivAtFilter le_rfl
  have hgFilter : HasFDerivAtFilter g G (𝓝 x ×ˢ pure x) :=
    hg.hasFDerivAtFilter
  have hmap : Tendsto (Prod.map g g) (𝓝 x ×ˢ pure x)
      (𝓝 (g x) ×ˢ pure (g x)) :=
    hg.continuousAt.tendsto.prodMap (tendsto_pure_pure _ _)
  have hcomp : HasFDerivAtFilter (fun z => f (g z)) (L.comp G)
      (𝓝 x ×ˢ pure x) := by
    refine HasFDerivAtFilter.of_isLittleOTVS ?_
    calc
      (fun p : ℂ × ℂ => f (g p.1) - f (g p.2) - (L.comp G) (p.1 - p.2)) =
          (fun p => (f (g p.1) - f (g p.2) - L (g p.1 - g p.2)) +
            L (g p.1 - g p.2 - G (p.1 - p.2))) := by
        ext p
        simp [G, ContinuousLinearMap.comp_apply, map_sub]
      _ =o[ℂ; 𝓝 x ×ˢ pure x] (fun p => p.1 - p.2) := .add ?Houter ?Hinner
    case Houter =>
      calc
        (fun p : ℂ × ℂ => f (g p.1) - f (g p.2) - L (g p.1 - g p.2)) =o[ℂ; 𝓝 x ×ˢ pure x]
            (fun p => g p.1 - g p.2) := hfFilter.isLittleOTVS.comp_tendsto hmap
        _ =O[ℂ; 𝓝 x ×ˢ pure x] (fun p => p.1 - p.2) := hgFilter.isBigOTVS_sub
    case Hinner =>
      calc
        (fun p : ℂ × ℂ => L (g p.1 - g p.2 - G (p.1 - p.2))) =O[ℂ; 𝓝 x ×ˢ pure x]
            (fun p => g p.1 - g p.2 - G (p.1 - p.2)) := L.isBigOTVS_comp
        _ =o[ℂ; 𝓝 x ×ˢ pure x] (fun p => p.1 - p.2) := hgFilter.isLittleOTVS
  have hcompAt : HasFDerivAt (fun z => f (g z)) (L.comp G) x := by
    simpa only [HasFDerivAt, HasFDerivWithinAt, nhdsWithin_univ] using hcomp
  simpa only [ContinuousLinearMap.comp_apply, G, toSpanSingleton_apply, one_smul]
    using hcompAt.hasDerivAt

private theorem rectificationArguments_zero {S : LayerSpec}
    (E : LayerFlowExtension S) (x : OneRatePoint S.ordinaryDimension) :
    rectificationArguments E x 0 =
      Fin.append
        (Fin.append
          (Fin.append
            (Fin.append (fun _ : Fin 1 => x.1) (0 : ComplexSpace S.left.count))
            (0 : ComplexSpace S.right.count))
          (fun _ : Fin 1 => E.flow x))
        x.2.2 := by
  unfold rectificationArguments
  funext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp only [Fin.append_left]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [Fin.append_left]
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · simp only [Fin.append_left]
        refine Fin.addCases (fun k => ?_) (fun k => ?_) k
        · simp only [Fin.append_left]
        · rfl
      · rfl
    · simp only [Fin.append_right]
  · simp only [Fin.append_right]

private theorem rectificationStateDerivative_eq_partial {S : LayerSpec}
    (E : LayerFlowExtension S) (x : OneRatePoint S.ordinaryDimension)
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter E.timeRadius
      E.stateRadius E.parameterRadius) :
    deriv (fun z => E.flow (x.1, z, x.2.2)) x.2.1 = rectificationStatePartial E x := by
  have hpath : HasDerivAt (fun z : ℂ => (x.1, z, x.2.2))
      rectificationStateDirection x.2.1 := by
    convert ((hasDerivAt_const x.2.1 x.1).prodMk
      ((hasDerivAt_id x.2.1).prodMk (hasDerivAt_const x.2.1 x.2.2))) using 1
    · rfl
    · rfl
  have hflow : DifferentiableAt ℂ E.flow x :=
    (E.flow_analytic x hx).differentiableAt
  simpa only [Function.comp_def, rectificationStatePartial] using
    (local_comp_hasDerivAt hflow.hasFDerivAt hpath).deriv

private theorem rectificationArguments_mem_domain {S : LayerSpec}
    (E : LayerFlowExtension S) (x : OneRatePoint S.ordinaryDimension)
    (F : ComplexSpace (layerFastDimension S))
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter E.timeRadius
      E.stateRadius E.parameterRadius)
    (hF : ‖F‖ < S.profileRadius / 32) :
    rectificationArguments E x F ∈ S.field.domain := by
  rcases hx with ⟨⟨r, hr, htime⟩, hstate, hparameter⟩
  have htimeSlack : E.timeRadius < S.base.stateSlack := by
    nlinarith [E.time_inside, E.time_positive]
  have hleft : ‖fun i => F (Fin.castAdd S.right.count i)‖ ≤ ‖F‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg F)).2
    intro i
    exact norm_le_pi_norm F (Fin.castAdd S.right.count i)
  have hright : ‖fun i => F (Fin.natAdd S.left.count i)‖ ≤ ‖F‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg F)).2
    intro i
    exact norm_le_pi_norm F (Fin.natAdd S.left.count i)
  have hprofile : S.profileRadius / 32 < S.profileRadius := by
    linarith [S.profileRadius_positive]
  have hparam : E.parameterRadius < S.base.parameterRadius := by
    nlinarith [E.parameter_inside, E.parameter_positive]
  have hroom := S.larger_room x.1 (E.flow x)
    (fun i => F (Fin.castAdd S.right.count i))
    (fun i => F (Fin.natAdd S.left.count i)) x.2.2
    ⟨r, hr, lt_trans htime htimeSlack⟩
    (lt_of_le_of_lt hleft (lt_trans hF hprofile))
    (lt_of_le_of_lt hright (lt_trans hF hprofile))
    (E.flow_room x ⟨⟨r, hr, htime⟩, hstate, hparameter⟩)
    (lt_trans hparameter hparam)
  simpa [rectificationArguments] using hroom

private theorem analyticAt_append {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {m n : ℕ}
    {f : V → ComplexSpace m} {g : V → ComplexSpace n} {x : V}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => Fin.append (f y) (g y)) x := by
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp hf) j
  · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp hg) j

private theorem analyticAt_constVector {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {m : ℕ} {f : V → ℂ} {x : V}
    (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun y => fun _ : Fin m => f y) x := by
  apply AnalyticAt.pi
  intro i
  exact hf

private theorem rectificationArguments_analyticAt {S : LayerSpec}
    (E : LayerFlowExtension S) (y : OneRatePoint S.ordinaryDimension ×
      ComplexSpace (layerFastDimension S))
    (hy : y.1 ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      E.timeRadius E.stateRadius E.parameterRadius) :
    AnalyticAt ℂ (fun z => rectificationArguments E z.1 z.2) y := by
  have htime : AnalyticAt ℂ (fun z => z.1.1) y :=
    analyticAt_fst.comp analyticAt_fst
  have hleft : AnalyticAt ℂ
      (fun z => fun i => z.2 (Fin.castAdd S.right.count i)) y := by
    apply AnalyticAt.pi
    intro i
    exact ((ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin (layerFastDimension S) => ℂ)
      (Fin.castAdd S.right.count i)).analyticAt _).comp analyticAt_snd
  have hright : AnalyticAt ℂ
      (fun z => fun i => z.2 (Fin.natAdd S.left.count i)) y := by
    apply AnalyticAt.pi
    intro i
    exact ((ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin (layerFastDimension S) => ℂ)
      (Fin.natAdd S.left.count i)).analyticAt _).comp analyticAt_snd
  have hflow : AnalyticAt ℂ (fun z => E.flow z.1) y :=
    (E.flow_analytic y.1 hy).comp analyticAt_fst
  have hparameter : AnalyticAt ℂ (fun z => z.1.2.2) y :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have htimeVec : AnalyticAt ℂ (fun z => fun _ : Fin 1 => z.1.1) y :=
    analyticAt_constVector (m := 1) htime
  have hflowVec : AnalyticAt ℂ (fun z => fun _ : Fin 1 => E.flow z.1) y :=
    analyticAt_constVector (m := 1) hflow
  simpa [rectificationArguments] using
    (analyticAt_append (analyticAt_append (analyticAt_append
      (analyticAt_append htimeVec hleft) hright) hflowVec) hparameter)

/- Proof sketch. Take `fastRadius := S.profileRadius / 32` and use the state
partial of `E.flow` to divide the original field. The room follows from
`S.larger_room`, the bounds on the two fast blocks, and `E.flow_room`. The
partial is nonzero and analytic by the derivative lower bound and
`AnalyticOnNhd.fderiv`; the field argument map is analytic coordinatewise.
The zero-fast value follows from `S.zero_layers`, and the field bound follows
from `S.field.bounded` and `E.derivative_lower`. -/
/-- A flow extension rectifies the original layer field on a common fast disk.
Source: `07-regular.tex:68–81`. -/

theorem LayerFlowExtension.nonempty_rectification {S : LayerSpec} (E : LayerFlowExtension S) :
    Nonempty (LayerRectification S) := by
  refine ⟨{
    timeRadius := E.timeRadius
    time_positive := E.time_positive
    time_inside := E.time_inside
    stateRadius := E.stateRadius
    state_positive := E.state_positive
    state_inside := E.state_inside
    parameterRadius := E.parameterRadius
    parameter_positive := E.parameter_positive
    parameter_inside := E.parameter_inside
    fastRadius := S.profileRadius / 32
    fast_positive := div_pos S.profileRadius_positive (by norm_num)
    fast_inside := by linarith [S.profileRadius_positive]
    flow := E.flow
    flow_analytic := E.flow_analytic
    flow_real := E.flow_real
    flow_initial := E.flow_initial
    flow_regular := by
      intro x hx
      have hlow := E.derivative_lower x hx
      exact norm_pos_iff.mp (lt_of_lt_of_le E.derivativeLower_positive hlow)
    field := fun y => (rectificationStatePartial E y.1)⁻¹ *
      S.field.value (rectificationArguments E y.1 y.2)
    field_analytic := by
      intro y hy
      rcases hy with ⟨hybox, hyfast⟩
      have hpartial : AnalyticOnNhd ℂ
          (fun x => fderiv ℂ E.flow x rectificationStateDirection)
          (oneRateBox S.base.stateCenter S.base.parameterCenter E.timeRadius
            E.stateRadius E.parameterRadius) := by
        have hfd : AnalyticOnNhd ℂ (fderiv ℂ E.flow)
            (oneRateBox S.base.stateCenter S.base.parameterCenter E.timeRadius
              E.stateRadius E.parameterRadius) := E.flow_analytic.fderiv
        let L : (OneRatePoint S.ordinaryDimension →L[ℂ] ℂ) →L[ℂ] ℂ :=
          ContinuousLinearMap.apply ℂ ℂ rectificationStateDirection
        have hEval : AnalyticOnNhd ℂ (L ∘ fderiv ℂ E.flow)
            (oneRateBox S.base.stateCenter S.base.parameterCenter E.timeRadius
              E.stateRadius E.parameterRadius) := L.comp_analyticOnNhd hfd
        simpa only [Function.comp_def, L, ContinuousLinearMap.apply_apply] using hEval
      have hpartialAt : AnalyticAt ℂ
          (fun z => fderiv ℂ E.flow z.1 rectificationStateDirection) y :=
        (hpartial y.1 hybox).comp analyticAt_fst
      have hpartialNe : rectificationStatePartial E y.1 ≠ 0 := by
        apply norm_pos_iff.mp
        have hlow := E.derivative_lower y.1 hybox
        have hlow' : E.derivativeLower ≤ ‖rectificationStatePartial E y.1‖ := by
          rw [← rectificationStateDerivative_eq_partial E y.1 hybox]
          exact hlow
        exact lt_of_lt_of_le E.derivativeLower_positive hlow'
      have hinv := hpartialAt.inv hpartialNe
      have hargs := rectificationArguments_analyticAt E y hybox
      have hargsMem := rectificationArguments_mem_domain E y.1 y.2 hybox
        (by simpa using hyfast)
      have hvalue : AnalyticAt ℂ
          (fun z => S.field.value (rectificationArguments E z.1 z.2)) y := by
        show AnalyticAt ℂ (fun z => S.field.value (rectificationArguments E z.1 z.2)) y
        exact AnalyticAt.comp (f := fun z : OneRatePoint S.ordinaryDimension ×
          ComplexSpace (layerFastDimension S) => rectificationArguments E z.1 z.2)
          (g := S.field.value)
          (S.field.analytic (rectificationArguments E y.1 y.2) hargsMem) hargs
      exact hinv.mul hvalue
    bound := S.field.bound / E.derivativeLower
    bound_positive := div_pos S.field.bound_positive E.derivativeLower_positive
    bounded := by
      intro x F hx hF
      have hmem := rectificationArguments_mem_domain E x F hx (by simpa using hF)
      have hlow := E.derivative_lower x hx
      have hlow' : E.derivativeLower ≤ ‖rectificationStatePartial E x‖ := by
        rw [← rectificationStateDerivative_eq_partial E x hx]
        exact hlow
      have hpartialPos : 0 < ‖rectificationStatePartial E x‖ :=
        lt_of_lt_of_le E.derivativeLower_positive hlow'
      have hnorm : ‖(rectificationStatePartial E x)⁻¹‖ ≤ E.derivativeLower⁻¹ := by
        rw [norm_inv]
        exact (inv_le_inv₀ hpartialPos E.derivativeLower_positive).2 hlow'
      calc
        ‖(rectificationStatePartial E x)⁻¹ *
            S.field.value (rectificationArguments E x F)‖ =
            ‖(rectificationStatePartial E x)⁻¹‖ *
              ‖S.field.value (rectificationArguments E x F)‖ := norm_mul _ _
        _ ≤ E.derivativeLower⁻¹ * S.field.bound :=
          mul_le_mul hnorm (S.field.bounded _ hmem) (norm_nonneg _) (inv_nonneg.mpr E.derivativeLower_positive.le)
        _ = S.field.bound / E.derivativeLower := by rw [div_eq_mul_inv, mul_comm]
    field_room := by
      intro x F hx hF
      exact rectificationArguments_mem_domain E x F hx (by simpa using hF)
    field_identity := by
      intro x F hx hF
      rw [rectificationStateDerivative_eq_partial E x hx]
      simp [rectificationArguments]
    zero_fast := by
      intro x hx
      have hzero : S.field.value (rectificationArguments E x 0) = 0 := by
        rw [rectificationArguments_zero]
        exact S.zero_layers x.1 (E.flow x) x.2.2
      rw [hzero, mul_zero]
  }⟩

end Hilbert16.OneRateLayers
