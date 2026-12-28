import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.Pending.LateralFieldAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Analyticity of the slope entries -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem isOpen_additiveAParameterDomain {S : AdditiveASpec}
    (G : AdditiveLateralGeometry) (profileRadius parameterRadius : ℝ)
    (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R)
    (hfield : LateralFieldRoom S G profileRadius parameterRadius) :
    IsOpen (additiveAParameterDomain G S profileRadius parameterRadius upper q R) := by
  obtain ⟨h1, h2, h3, -, -⟩ := lateral_field_analytic S G profileRadius parameterRadius upper q R hq hR hfield
  exact h1.prod (h2.prod h3)

private theorem state_slope_eq_fderiv {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {upper : Bool} {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    {x : AdditiveLateralPoint S}
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R) :
    additiveAStateSlope L.geometry S upper q R x (L.graph upper q R x) =
      fderiv ℂ (fun y : AdditiveLateralPoint S × ℂ =>
        additiveAFieldValue L.geometry S upper q R y.1 y.2)
        (x, L.graph upper q R x) (0, 1) := by
  have hfield : LateralFieldRoom S L.geometry L.profileRadius L.parameterRadius := L.field_room
  obtain ⟨-, -, -, -, hfield_an⟩ := lateral_field_analytic S L.geometry L.profileRadius L.parameterRadius upper q R hq hR hfield
  have hsmall := L.graph_small upper q R x hq hR hx
  have hlt : ‖L.graph upper q R x‖ < S.stateRadius := by
    have h1 : L.stateRadius < S.stateRadius / 4 := L.stateRadius_small
    have h2 : 0 < L.stateRadius := L.stateRadius_positive
    linarith
  have hmem : ((x, L.graph upper q R x) : AdditiveLateralPoint S × ℂ) ∈
      {y : AdditiveLateralPoint S × ℂ | y.1 ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R ∧
        ‖y.2‖ < S.stateRadius} := ⟨hx, hlt⟩
  have hdiff : DifferentiableAt ℂ
      (fun y : AdditiveLateralPoint S × ℂ => additiveAFieldValue L.geometry S upper q R y.1 y.2)
      (x, L.graph upper q R x) :=
    (hfield_an (x, L.graph upper q R x) hmem).differentiableAt
  have hfprod := hasFDerivAt_prodMk_right (𝕜 := ℂ) x (L.graph upper q R x)
  have hcomp := HasFDerivAt.comp (x := L.graph upper q R x) hdiff.hasFDerivAt hfprod
  have hderiv := hcomp.hasDerivAt
  have hderiv_eq := hderiv.deriv
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hderiv_eq
  exact hderiv_eq

/- Proof sketch. `lateral_field_analytic` (with `L.field_room` as the field room) gives the
analyticity of the profiles and the joint analyticity of `(x, v) ↦ additiveAFieldValue … x v`
on `paramDomain × ball 0 S.stateRadius`. The state derivative is `fderiv` of that joint
function applied to `(0, 1)` (`AnalyticOnNhd.fderiv`, `deriv` of the partial map via
`HasFDerivAt.comp` with `v ↦ (x, v)`), hence jointly analytic; compose with
`x ↦ (x, L.graph upper q R x)` (`L.graph_analytic`, `‖graph‖ ≤ stateRadius / 16 < S.stateRadius`).
For the linear slope add `S.sign * (1 + last profile)` and divide by `x.2.1`, which is nonzero
on the domain (`0 ∉ polygon` by the obstacle, and `‖0 - (± factor R)‖ = factor R >
vertexRadius`). -/
/-- The state slope and the linear slope at the actual graph, and all lateral
profiles, are analytic on the lateral parameter domain. -/
theorem slope_entry_analytic {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {upper : Bool} {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R) :
    AnalyticOnNhd ℂ (fun x => additiveAStateSlope L.geometry S upper q R x (L.graph upper q R x))
      (additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R) ∧
    AnalyticOnNhd ℂ
      (fun x => additiveALinearSlope L.geometry S upper q R x (L.graph upper q R x))
      (additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R) ∧
    ∀ i, AnalyticOnNhd ℂ (fun x => lateralSlowProfiles L.geometry S.slow upper q R x i)
      (additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R) := by
  have hfield : LateralFieldRoom S L.geometry L.profileRadius L.parameterRadius := L.field_room
  obtain ⟨-, -, -, hprof_an, hfield_an⟩ :=
    lateral_field_analytic S L.geometry L.profileRadius L.parameterRadius upper q R hq hR hfield
  set U := additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R
  have hU_open : IsOpen U :=
    isOpen_additiveAParameterDomain L.geometry L.profileRadius L.parameterRadius upper q R hq hR hfield
  have hstate_an : AnalyticOnNhd ℂ
      (fun x => additiveAStateSlope L.geometry S upper q R x (L.graph upper q R x)) U := by
    intro x hx
    have hsmall := L.graph_small upper q R x hq hR hx
    have hlt : ‖L.graph upper q R x‖ < S.stateRadius := by
      have h1 : L.stateRadius < S.stateRadius / 4 := L.stateRadius_small
      have h2 : 0 < L.stateRadius := L.stateRadius_positive
      linarith
    have hmem : ((x, L.graph upper q R x) : AdditiveLateralPoint S × ℂ) ∈
        {y : AdditiveLateralPoint S × ℂ | y.1 ∈ U ∧ ‖y.2‖ < S.stateRadius} := ⟨hx, hlt⟩
    have hΦ_an : AnalyticAt ℂ
        (fun y : AdditiveLateralPoint S × ℂ => additiveAFieldValue L.geometry S upper q R y.1 y.2)
        (x, L.graph upper q R x) := hfield_an (x, L.graph upper q R x) hmem
    have hfderiv_an := hΦ_an.fderiv
    have hclm : AnalyticAt ℂ
        (fun L' : AdditiveLateralPoint S × ℂ →L[ℂ] ℂ => L' ((0, 1) : AdditiveLateralPoint S × ℂ))
        (fderiv ℂ (fun y => additiveAFieldValue L.geometry S upper q R y.1 y.2)
          (x, L.graph upper q R x)) :=
      (ContinuousLinearMap.apply ℂ ℂ ((0, 1) : AdditiveLateralPoint S × ℂ)).analyticAt _
    have hΨ_an : AnalyticAt ℂ
        (fun y => fderiv ℂ (fun z => additiveAFieldValue L.geometry S upper q R z.1 z.2) y
          ((0, 1) : AdditiveLateralPoint S × ℂ))
        (x, L.graph upper q R x) := hclm.comp hfderiv_an
    have hγ_an : AnalyticAt ℂ (fun x' => (x', L.graph upper q R x')) x :=
      analyticAt_id.prod (L.graph_analytic upper q R hq hR x hx)
    have hcomp_an : AnalyticAt ℂ
        (fun x' => fderiv ℂ (fun z => additiveAFieldValue L.geometry S upper q R z.1 z.2)
          (x', L.graph upper q R x') ((0, 1) : AdditiveLateralPoint S × ℂ)) x :=
      AnalyticAt.comp_of_eq hΨ_an hγ_an rfl
    have hnhd : U ∈ nhds x := hU_open.mem_nhds hx
    have heq : Filter.EventuallyEq (nhds x)
        (fun x' => fderiv ℂ (fun z => additiveAFieldValue L.geometry S upper q R z.1 z.2)
          (x', L.graph upper q R x') ((0, 1) : AdditiveLateralPoint S × ℂ))
        (fun x' => additiveAStateSlope L.geometry S upper q R x' (L.graph upper q R x')) :=
      Filter.eventuallyEq_of_mem hnhd (fun x' hx' => (state_slope_eq_fderiv L hq hR hx').symm)
    exact hcomp_an.congr heq
  have hlin_an : AnalyticOnNhd ℂ
      (fun x => additiveALinearSlope L.geometry S upper q R x (L.graph upper q R x)) U := by
    intro x hx
    have hprof : AnalyticAt ℂ
        (fun x' => lateralSlowProfiles L.geometry S.slow upper q R x' (Fin.last S.slow.count)) x :=
      hprof_an (Fin.last S.slow.count) x hx
    have hterm1 : AnalyticAt ℂ
        (fun x' => (S.sign : ℂ) * (1 + lateralSlowProfiles L.geometry S.slow upper q R x'
          (Fin.last S.slow.count))) x :=
      analyticAt_const.mul (analyticAt_const.add hprof)
    have hstate : AnalyticAt ℂ
        (fun x' => additiveAStateSlope L.geometry S upper q R x' (L.graph upper q R x')) x :=
      hstate_an x hx
    have hw : AnalyticAt ℂ (fun x' : AdditiveLateralPoint S => x'.2.1) x :=
      analyticAt_fst.comp analyticAt_snd
    have hw_ne : x.2.1 ≠ 0 := by
      have he := L.geometry.exponential upper q R x.2.1 hq hR hx.2.1
      rw [← he]
      exact Complex.exp_ne_zero _
    have hterm2 : AnalyticAt ℂ
        (fun x' => additiveAStateSlope L.geometry S upper q R x' (L.graph upper q R x') / x'.2.1) x :=
      hstate.div hw hw_ne
    exact hterm1.add hterm2
  exact ⟨hstate_an, hlin_an, hprof_an⟩

end Hilbert16.AdditiveA
