import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveA.Pending.PolygonStar
import Hilbert16.AdditiveA.Pending.StarPrimitive
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAArguments
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Analytic primitives of the lateral linear slope -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : AdditiveASpec}

private lemma slopePrimitive_isOpen_radialProfileBox (S : SlowProfileList) {p : ℕ}
    (η : ComplexSpace p) (profileRadius parameterRadius R : ℝ) :
    IsOpen (radialProfileBox S η profileRadius parameterRadius R) := by
  have hcont1 : Continuous (fun z : ComplexSpace (S.count + 1 + p) =>
      fun i : Fin (S.count + 1) => z (Fin.castAdd p i) *
        (if 0 < additiveSlowWeight S i then
          (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)) := by
    apply continuous_pi
    intro i
    exact (continuous_apply (Fin.castAdd p i)).mul continuous_const
  have hcont2 : Continuous (fun z : ComplexSpace (S.count + 1 + p) =>
      (fun i : Fin p => z (Fin.natAdd (S.count + 1) i)) - η) := by
    apply Continuous.sub
    · apply continuous_pi
      intro i
      exact continuous_apply (Fin.natAdd (S.count + 1) i)
    · exact continuous_const
  have h1 : IsOpen {z : ComplexSpace (S.count + 1 + p) |
      ‖fun i : Fin (S.count + 1) => z (Fin.castAdd p i) *
        (if 0 < additiveSlowWeight S i then
          (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ < profileRadius} :=
    isOpen_lt (continuous_norm.comp hcont1) continuous_const
  have h2 : IsOpen {z : ComplexSpace (S.count + 1 + p) |
      ‖(fun i : Fin p => z (Fin.natAdd (S.count + 1) i)) - η‖ < parameterRadius} :=
    isOpen_lt (continuous_norm.comp hcont2) continuous_const
  have heq : radialProfileBox S η profileRadius parameterRadius R =
    {z | ‖fun i : Fin (S.count + 1) => z (Fin.castAdd p i) *
        (if 0 < additiveSlowWeight S i then
          (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ < profileRadius} ∩
    {z | ‖(fun i : Fin p => z (Fin.natAdd (S.count + 1) i)) - η‖ < parameterRadius} := by
    ext z
    simp only [radialProfileBox, mem_inter_iff]
    rfl
  rw [heq]
  exact h1.inter h2

private lemma slopePrimitive_isOpen_innerRoom (G : AdditiveLateralGeometry)
    (upper : Bool) {q R : ℝ} (hq : 0 < q) (hR : 4 * q < R) :
    IsOpen (G.innerRoom upper q R) := by
  have hpoly := (polygon_facts G upper hq hR).1
  have h1 : IsOpen {z : ℂ | z ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper} := by
    simpa using hpoly
  have h2 : IsOpen {z : ℂ | q / 2 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have h3 : IsOpen {z : ℂ | ‖z‖ < 2 * q} := isOpen_lt continuous_norm continuous_const
  have heq : G.innerRoom upper q R =
      {z | z ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper} ∩
        ({z | q / 2 < ‖z‖} ∩ {z | ‖z‖ < 2 * q}) := by
    ext z
    rfl
  rw [heq]
  exact h1.inter (h2.inter h3)

private lemma slopePrimitive_isOpen_parameterDomain {S : AdditiveASpec}
    (G : AdditiveLateralGeometry) (profileRadius parameterRadius : ℝ) (upper : Bool)
    (q R : ℝ) (hq : 0 < q) (hR : 4 * q < R) :
    IsOpen (additiveAParameterDomain G S profileRadius parameterRadius upper q R) := by
  have hpoly := (polygon_facts G upper hq hR).1
  have hinner := slopePrimitive_isOpen_innerRoom G upper hq hR
  have hdomain : IsOpen (G.domain upper q R) := by
    dsimp [AdditiveLateralGeometry.domain, additiveExtendedPolygon]
    exact (hpoly.union Metric.isOpen_ball).union Metric.isOpen_ball
  have hbox := slopePrimitive_isOpen_radialProfileBox S.slow
    (complexify S.parameterCenter) profileRadius parameterRadius R
  have h1 : IsOpen {x : AdditiveLateralPoint S | x.1 ∈ G.innerRoom upper q R} :=
    hinner.preimage continuous_fst
  have h2 : IsOpen {x : AdditiveLateralPoint S | x.2.1 ∈ G.domain upper q R} :=
    hdomain.preimage (continuous_fst.comp continuous_snd)
  have h3 : IsOpen {x : AdditiveLateralPoint S |
      x.2.2 ∈ radialProfileBox S.slow (complexify S.parameterCenter)
        profileRadius parameterRadius R} :=
    hbox.preimage (continuous_snd.comp continuous_snd)
  have heq : additiveAParameterDomain G S profileRadius parameterRadius upper q R =
      {x | x.1 ∈ G.innerRoom upper q R} ∩
        ({x | x.2.1 ∈ G.domain upper q R} ∩
          {x | x.2.2 ∈ radialProfileBox S.slow (complexify S.parameterCenter)
            profileRadius parameterRadius R}) := by
    ext x
    simp [additiveAParameterDomain]
  rw [heq]
  exact h1.inter (h2.inter h3)

private def slopePrimitiveCoordProj {S : AdditiveASpec}
    (k : Fin (S.slow.count + 1 + S.ordinaryDimension)) :
    AdditiveLateralPoint S →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) k).comp
    ((ContinuousLinearMap.snd ℂ ℂ (ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))))

private def slopePrimitiveSecondProj {S : AdditiveASpec} :
    AdditiveLateralPoint S →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ (ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))).comp
    (ContinuousLinearMap.snd ℂ ℂ (ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)))

private def slopePrimitiveFirstProj {S : AdditiveASpec} :
    AdditiveLateralPoint S →L[ℂ] ℂ :=
  ContinuousLinearMap.fst ℂ ℂ (ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))

private lemma slopePrimitive_innerRoom_subset_domain (G : AdditiveLateralGeometry)
    (upper : Bool) (q R : ℝ) {z : ℂ} (hz : z ∈ G.innerRoom upper q R) :
    z ∈ G.domain upper q R := by
  exact Or.inl (Or.inl hz.1)

private lemma slopePrimitive_slowProfiles_analyticAt {S : AdditiveASpec}
    (L : AdditiveALateralLinearization S) (upper : Bool) (q R : ℝ)
    (hq : L.geometry.threshold < q) (hR : 4 * q < R) (x : AdditiveLateralPoint S)
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    (k : Fin (S.slow.count + 1)) :
    AnalyticAt ℂ (fun y => lateralSlowProfiles L.geometry S.slow upper q R y k) x := by
  have hcoord : AnalyticAt ℂ
      (fun y : AdditiveLateralPoint S => y.2.2 (Fin.castAdd S.ordinaryDimension k)) x :=
    (slopePrimitiveCoordProj (Fin.castAdd S.ordinaryDimension k)).analyticAt x
  have hlog21 : AnalyticAt ℂ
      (fun y : AdditiveLateralPoint S =>
        L.geometry.logarithm upper q R (slopePrimitiveSecondProj y)) x :=
    AnalyticAt.comp (f := (slopePrimitiveSecondProj : AdditiveLateralPoint S → ℂ))
      (L.geometry.analytic upper q R hq hR (slopePrimitiveSecondProj x) hx.2.1)
      (slopePrimitiveSecondProj.analyticAt x)
  have hx1 : slopePrimitiveFirstProj x ∈ L.geometry.domain upper q R :=
    slopePrimitive_innerRoom_subset_domain L.geometry upper q R hx.1
  have hlog1 : AnalyticAt ℂ
      (fun y : AdditiveLateralPoint S =>
        L.geometry.logarithm upper q R (slopePrimitiveFirstProj y)) x :=
    AnalyticAt.comp (f := (slopePrimitiveFirstProj : AdditiveLateralPoint S → ℂ))
      (L.geometry.analytic upper q R hq hR (slopePrimitiveFirstProj x) hx1)
      (slopePrimitiveFirstProj.analyticAt x)
  have hif : AnalyticAt ℂ (fun y : AdditiveLateralPoint S =>
      if 0 < additiveSlowWeight S.slow k then
        L.geometry.logarithm upper q R y.2.1
      else L.geometry.logarithm upper q R y.2.1 - L.geometry.logarithm upper q R y.1) x := by
    split_ifs with hw
    · exact hlog21
    · exact hlog21.sub hlog1
  have harg : AnalyticAt ℂ (fun y : AdditiveLateralPoint S =>
      (additiveSlowWeight S.slow k : ℂ) *
        (if 0 < additiveSlowWeight S.slow k then
          L.geometry.logarithm upper q R y.2.1
        else L.geometry.logarithm upper q R y.2.1 - L.geometry.logarithm upper q R y.1)) x :=
    analyticAt_const.mul hif
  have hexp : AnalyticAt ℂ (fun y : AdditiveLateralPoint S =>
      Complex.exp ((additiveSlowWeight S.slow k : ℂ) *
        (if 0 < additiveSlowWeight S.slow k then
          L.geometry.logarithm upper q R y.2.1
        else L.geometry.logarithm upper q R y.2.1 - L.geometry.logarithm upper q R y.1))) x := by
    change AnalyticAt ℂ (Complex.exp ∘ fun y : AdditiveLateralPoint S =>
      (additiveSlowWeight S.slow k : ℂ) *
        (if 0 < additiveSlowWeight S.slow k then
          L.geometry.logarithm upper q R y.2.1
        else L.geometry.logarithm upper q R y.2.1 - L.geometry.logarithm upper q R y.1)) x
    exact AnalyticAt.comp
      (f := fun y : AdditiveLateralPoint S =>
        (additiveSlowWeight S.slow k : ℂ) *
          (if 0 < additiveSlowWeight S.slow k then
            L.geometry.logarithm upper q R y.2.1
          else L.geometry.logarithm upper q R y.2.1 - L.geometry.logarithm upper q R y.1))
      analyticAt_cexp harg
  exact hcoord.mul hexp

private def slopePrimitiveArgProj {S : AdditiveASpec}
    (k : Fin (S.slow.count + 1 + S.ordinaryDimension)) :
    AdditiveLateralPoint S × ℂ →L[ℂ] ℂ :=
  (slopePrimitiveCoordProj k).comp
    (ContinuousLinearMap.fst ℂ (AdditiveLateralPoint S) ℂ)

private lemma slopePrimitive_arguments_analyticAt {S : AdditiveASpec}
    (L : AdditiveALateralLinearization S) (upper : Bool) (q R : ℝ)
    (hq : L.geometry.threshold < q) (hR : 4 * q < R) (x : AdditiveLateralPoint S)
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    (v : ℂ) :
    AnalyticAt ℂ (fun p : AdditiveLateralPoint S × ℂ =>
      additiveAArguments L.geometry S upper q R p.1 p.2) (x, v) := by
  refine AnalyticAt.pi ?_
  intro j
  induction j using Fin.addCases with
  | left j1 =>
    induction j1 using Fin.addCases with
    | left i =>
      simp only [additiveAArguments, Fin.append_left]
      have h1 := slopePrimitive_slowProfiles_analyticAt L upper q R hq hR x hx
        (Fin.castAdd 1 i)
      exact AnalyticAt.comp (f := (ContinuousLinearMap.fst ℂ (AdditiveLateralPoint S) ℂ :
        AdditiveLateralPoint S × ℂ → AdditiveLateralPoint S)) h1
        ((ContinuousLinearMap.fst ℂ (AdditiveLateralPoint S) ℂ).analyticAt (x, v))
    | right i =>
      simp only [additiveAArguments, Fin.append_left, Fin.append_right]
      exact (ContinuousLinearMap.snd ℂ (AdditiveLateralPoint S) ℂ).analyticAt (x, v)
  | right i =>
    simp only [additiveAArguments, Fin.append_right]
    exact (slopePrimitiveArgProj (Fin.natAdd (S.slow.count + 1) i)).analyticAt (x, v)

private lemma slopePrimitive_fieldValue_analyticAt {S : AdditiveASpec}
    (L : AdditiveALateralLinearization S) (upper : Bool) (q R : ℝ)
    (hq : L.geometry.threshold < q) (hR : 4 * q < R) (x : AdditiveLateralPoint S)
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    (v : ℂ) (hv : ‖v‖ < S.stateRadius) :
    AnalyticAt ℂ (fun p : AdditiveLateralPoint S × ℂ =>
      additiveAFieldValue L.geometry S upper q R p.1 p.2) (x, v) := by
  have hroom : additiveAArguments L.geometry S upper q R x v ∈ S.field.domain :=
    L.field_room upper q R x v hq hR hx hv
  have hfield : AnalyticAt ℂ S.field.value
      (additiveAArguments L.geometry S upper q R x v) := S.field.analytic _ hroom
  have hargs : AnalyticAt ℂ (fun p : AdditiveLateralPoint S × ℂ =>
      additiveAArguments L.geometry S upper q R p.1 p.2) (x, v) :=
    slopePrimitive_arguments_analyticAt L upper q R hq hR x hx v
  exact AnalyticAt.comp (f := (fun p : AdditiveLateralPoint S × ℂ =>
    additiveAArguments L.geometry S upper q R p.1 p.2)) hfield hargs

private lemma slopePrimitive_stateSlope_eq_fderiv {S : AdditiveASpec}
    (L : AdditiveALateralLinearization S) {upper : Bool} {q R : ℝ}
    (hq : L.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveLateralPoint S}
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R) :
    additiveAStateSlope L.geometry S upper q R x (L.graph upper q R x) =
      fderiv ℂ (fun y : AdditiveLateralPoint S × ℂ =>
        additiveAFieldValue L.geometry S upper q R y.1 y.2)
        (x, L.graph upper q R x) (0, 1) := by
  have hsmall := L.graph_small upper q R x hq hR hx
  have hlt : ‖L.graph upper q R x‖ < S.stateRadius := by
    have h1 : L.stateRadius < S.stateRadius / 4 := L.stateRadius_small
    have h2 : 0 < L.stateRadius := L.stateRadius_positive
    linarith
  have hfield := slopePrimitive_fieldValue_analyticAt L upper q R hq hR x hx
    (L.graph upper q R x) hlt
  have hdiff : DifferentiableAt ℂ
      (fun y : AdditiveLateralPoint S × ℂ =>
        additiveAFieldValue L.geometry S upper q R y.1 y.2)
      (x, L.graph upper q R x) := hfield.differentiableAt
  have hfprod := hasFDerivAt_prodMk_right (𝕜 := ℂ) x (L.graph upper q R x)
  have hcomp := HasFDerivAt.comp (x := L.graph upper q R x)
    hdiff.hasFDerivAt hfprod
  have hderiv := hcomp.hasDerivAt
  have hderiv_eq := hderiv.deriv
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hderiv_eq
  exact hderiv_eq

private lemma slopePrimitive_linearSlope_analyticAt {S : AdditiveASpec}
    (L : AdditiveALateralLinearization S) (upper : Bool) (q R : ℝ)
    (hq : L.geometry.threshold < q) (hR : 4 * q < R) (x : AdditiveLateralPoint S)
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R) :
    AnalyticAt ℂ (fun x =>
      additiveALinearSlope L.geometry S upper q R x (L.graph upper q R x)) x := by
  let U := additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R
  have hUopen : IsOpen U := by
    exact slopePrimitive_isOpen_parameterDomain L.geometry L.profileRadius L.parameterRadius
      upper q R (by linarith [L.geometry.threshold_large, hq]) hR
  have hfield := slopePrimitive_fieldValue_analyticAt L upper q R hq hR x hx
    (L.graph upper q R x) (by
      have hsmall := L.graph_small upper q R x hq hR hx
      have h1 : L.stateRadius < S.stateRadius / 4 := L.stateRadius_small
      have h2 : 0 < L.stateRadius := L.stateRadius_positive
      linarith)
  have hfderiv_an := hfield.fderiv
  have hclm : AnalyticAt ℂ
      (fun L' : AdditiveLateralPoint S × ℂ →L[ℂ] ℂ => L' ((0, 1) : AdditiveLateralPoint S × ℂ))
      (fderiv ℂ (fun y : AdditiveLateralPoint S × ℂ =>
        additiveAFieldValue L.geometry S upper q R y.1 y.2)
        (x, L.graph upper q R x)) :=
    (ContinuousLinearMap.apply ℂ ℂ ((0, 1) : AdditiveLateralPoint S × ℂ)).analyticAt _
  have hΨ : AnalyticAt ℂ
      (fun y => fderiv ℂ (fun z : AdditiveLateralPoint S × ℂ =>
        additiveAFieldValue L.geometry S upper q R z.1 z.2) y ((0, 1) : AdditiveLateralPoint S × ℂ))
      (x, L.graph upper q R x) := hclm.comp hfderiv_an
  have hγ : AnalyticAt ℂ (fun y => (y, L.graph upper q R y)) x :=
    analyticAt_id.prod (L.graph_analytic upper q R hq hR x hx)
  have hcomp : AnalyticAt ℂ
      (fun y => fderiv ℂ (fun z : AdditiveLateralPoint S × ℂ =>
        additiveAFieldValue L.geometry S upper q R z.1 z.2)
        (y, L.graph upper q R y) ((0, 1) : AdditiveLateralPoint S × ℂ)) x :=
    AnalyticAt.comp_of_eq hΨ hγ rfl
  have hnhd : U ∈ nhds x := hUopen.mem_nhds hx
  have heq : Filter.EventuallyEq (nhds x)
      (fun y => fderiv ℂ (fun z : AdditiveLateralPoint S × ℂ =>
        additiveAFieldValue L.geometry S upper q R z.1 z.2)
        (y, L.graph upper q R y) ((0, 1) : AdditiveLateralPoint S × ℂ))
      (fun y => additiveAStateSlope L.geometry S upper q R y (L.graph upper q R y)) :=
    Filter.eventuallyEq_of_mem hnhd (fun y hy =>
      (slopePrimitive_stateSlope_eq_fderiv L hq hR hy).symm)
  have hstate := hcomp.congr heq
  have hprof : AnalyticAt ℂ
      (fun y => lateralSlowProfiles L.geometry S.slow upper q R y (Fin.last S.slow.count)) x :=
    slopePrimitive_slowProfiles_analyticAt L upper q R hq hR x hx (Fin.last S.slow.count)
  have hterm1 : AnalyticAt ℂ (fun y => (S.sign : ℂ) *
      (1 + lateralSlowProfiles L.geometry S.slow upper q R y (Fin.last S.slow.count))) x :=
    analyticAt_const.mul (analyticAt_const.add hprof)
  have hterm2base : AnalyticAt ℂ
      (fun y => additiveAStateSlope L.geometry S upper q R y (L.graph upper q R y)) x := hstate
  have hw : AnalyticAt ℂ (fun y : AdditiveLateralPoint S => y.2.1) x :=
    analyticAt_fst.comp analyticAt_snd
  have hw_ne : x.2.1 ≠ 0 := by
    have he := L.geometry.exponential upper q R x.2.1 hq hR hx.2.1
    rw [← he]
    exact Complex.exp_ne_zero _
  have hterm2 : AnalyticAt ℂ (fun y =>
      additiveAStateSlope L.geometry S upper q R y (L.graph upper q R y) / y.2.1) x :=
    hterm2base.div hw hw_ne
  exact hterm1.add hterm2

/- Proof sketch. Let `V = {(z, a) | z ∈ innerRoom ∧ a ∈ radialProfileBox …}` (open) and
`P` the polygon (open, star-shaped about `lateralApex upper * q`, `polygon_facts`). The
slope `λ x = additiveALinearSlope … x (L.graph … x)` is analytic on
`lateralPolygonDomain L upper q R` (⊆ the parameter domain, the polygon lies in
`L.geometry.domain`): `L.graph_analytic`; the profiles are analytic through
`L.geometry.analytic` (logarithm) and `Complex.exp`; the field term
`deriv (fun v => S.field.value (additiveAArguments … x v)) (graph x)` is analytic since
`(x, v) ↦ S.field.value (additiveAArguments … x v)` is jointly analytic near
`{v | ‖v‖ < S.stateRadius}` (`L.field_room`, `S.field.analytic`) and the `v`-derivative of a
jointly analytic map is analytic (e.g. by the Cauchy integral in `v`, or
`AnalyticAt.deriv` after currying via `analyticAt_iff` on `fderiv`). Apply
`exists_star_primitive` to `f (z, a) w = λ (z, w, a)` on `V ×ˢ P` and put
`Λ (z, w, a) = F (z, a) w`. -/
/-- The linear slope of one lateral construction has an analytic primitive in
the endpoint variable over the polygon. Source: `06-additive.tex:230–245,1065–1072`. -/
theorem exists_slope_primitive (L : AdditiveALateralLinearization S) (upper : Bool) {q R : ℝ}
    (hq : L.geometry.threshold < q) (hR : 4 * q < R) :
    ∃ Λ : AdditiveLateralPoint S → ℂ, AnalyticOnNhd ℂ Λ (lateralPolygonDomain L upper q R) ∧
      IsSlopePrimitive L upper q R Λ := by
  have hqpos : 0 < q := by linarith [L.geometry.threshold_large, hq]
  let E := ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)
  let W := additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
    L.geometry.tilt q R upper
  let V : Set E := {p | p.1 ∈ L.geometry.innerRoom upper q R ∧
    p.2 ∈ radialProfileBox S.slow (complexify S.parameterCenter)
      L.profileRadius L.parameterRadius R}
  have hWfacts := polygon_facts L.geometry upper hqpos hR
  have hWopen : IsOpen W := by simpa [W] using hWfacts.1
  have hs : lateralApex upper * q ∈ W := by simpa [W] using hWfacts.2.1
  have hstar : ∀ w ∈ W, ∀ τ ∈ Icc (0 : ℝ) 1,
      lateralApex upper * q + (τ : ℂ) * (w - lateralApex upper * q) ∈ W := by
    simpa [W] using hWfacts.2.2.1
  have hinnerOpen := slopePrimitive_isOpen_innerRoom L.geometry upper hqpos hR
  have hboxOpen := slopePrimitive_isOpen_radialProfileBox S.slow
    (complexify S.parameterCenter) L.profileRadius L.parameterRadius R
  have hVopen : IsOpen V := by
    have h1 : IsOpen {p : E | p.1 ∈ L.geometry.innerRoom upper q R} :=
      hinnerOpen.preimage continuous_fst
    have h2 : IsOpen {p : E | p.2 ∈ radialProfileBox S.slow
        (complexify S.parameterCenter) L.profileRadius L.parameterRadius R} :=
      hboxOpen.preimage continuous_snd
    have heq : V = {p : E | p.1 ∈ L.geometry.innerRoom upper q R} ∩
        {p : E | p.2 ∈ radialProfileBox S.slow
          (complexify S.parameterCenter) L.profileRadius L.parameterRadius R} := by
      ext p
      rfl
    rw [heq]
    exact h1.inter h2
  let f : E → ℂ → ℂ := fun p w =>
    additiveALinearSlope L.geometry S upper q R (p.1, w, p.2)
      (L.graph upper q R (p.1, w, p.2))
  have hf : AnalyticOnNhd ℂ (fun y : E × ℂ => f y.1 y.2) (V ×ˢ W) := by
    intro y hy
    have hyV : y.1 ∈ V := hy.1
    have hyW : y.2 ∈ W := hy.2
    have hx : (y.1.1, y.2, y.1.2) ∈
        additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R := by
      refine ⟨hyV.1, ?_, hyV.2⟩
      exact Or.inl (Or.inl hyW)
    have hmap : AnalyticAt ℂ (fun u : E × ℂ => (u.1.1, u.2, u.1.2)) y := by
      exact ((analyticAt_fst.comp analyticAt_fst).prod
        (analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst)))
    have hlin := slopePrimitive_linearSlope_analyticAt L upper q R hq hR
      (y.1.1, y.2, y.1.2) hx
    have hcomp := AnalyticAt.comp
      (f := fun u : E × ℂ => (u.1.1, u.2, u.1.2)) hlin hmap
    simpa [f, Function.comp_def] using hcomp
  obtain ⟨F, hFanalytic, hFderiv, _⟩ :=
    exists_star_primitive (E := E) (V := V) (W := W) hVopen hWopen hs hstar hf
  let Λ : AdditiveLateralPoint S → ℂ := fun x => F (x.1, x.2.2) x.2.1
  refine ⟨Λ, ?_, ?_⟩
  · intro x hx
    have hp : (x.1, x.2.2) ∈ V := ⟨hx.1, hx.2.2⟩
    have hw : x.2.1 ∈ W := hx.2.1
    have hmap : AnalyticAt ℂ (fun y : AdditiveLateralPoint S =>
        ((y.1, y.2.2), y.2.1)) x := by
      exact (analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd)).prod
        (analyticAt_fst.comp analyticAt_snd)
    have hF : AnalyticAt ℂ (fun y : E × ℂ => F y.1 y.2)
        ((x.1, x.2.2), x.2.1) := hFanalytic _ ⟨hp, hw⟩
    have hcomp := AnalyticAt.comp
      (f := fun y : AdditiveLateralPoint S => ((y.1, y.2.2), y.2.1)) hF hmap
    simpa [Λ, Function.comp_def] using hcomp
  · intro x hx
    have hp : (x.1, x.2.2) ∈ V := ⟨hx.1, hx.2.2⟩
    have hw : x.2.1 ∈ W := hx.2.1
    have h := hFderiv (x.1, x.2.2) hp x.2.1 hw
    simpa [IsSlopePrimitive, Λ, f] using h

end Hilbert16.AdditiveA
