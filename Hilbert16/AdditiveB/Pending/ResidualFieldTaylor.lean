import Hilbert16.AdditiveB.ResidualParts
import Hilbert16.AdditivePrimitives.ParametricJets
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBFieldTaylor
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Field Taylor coefficients are analytic in the lateral arguments -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma innerRoom_subset_domain (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) :
    G.innerRoom upper q R ⊆ G.domain upper q R := by
  intro z hz
  exact Or.inl (Or.inl hz.1)

private theorem mixedAppendZeroRight (n : ℕ) (x : ComplexSpace n) :
    Fin.append x (0 : ComplexSpace 0) = x := by
  have h0 : (0 : ComplexSpace 0) = Fin.elim0 := Subsingleton.elim _ _
  rw [h0, Fin.append_elim0]
  funext i
  simp

private theorem mixedProfileTaylorCoefficientZero {n : ℕ} (μ : Fin n → ℕ)
    (f : ComplexSpace n → ℂ) :
    profileTaylorCoefficient (p := 0) μ f 0 =
      complexProfileJet ((List.finRange n).flatMap fun i => List.replicate (μ i) i) f 0 /
        ∏ i : Fin n, ((μ i).factorial : ℂ) := by
  unfold profileTaylorCoefficient
  have hslice : (fun x : ComplexSpace n => f (Fin.append x (0 : ComplexSpace 0))) = f := by
    funext x
    rw [mixedAppendZeroRight n x]
  rw [hslice]

private def jetSliceJointJet {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {n : ℕ} (word : List (Fin n)) (F : ComplexSpace n × W → ℂ) :
    ComplexSpace n × W → ℂ :=
  match word with
  | [] => F
  | i :: rest => fun z => fderiv ℂ (jetSliceJointJet rest F) z (Pi.single i 1, 0)

private theorem jetSliceJointJet_analytic {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] [CompleteSpace W] {n : ℕ}
    {F : ComplexSpace n × W → ℂ} {O : Set (ComplexSpace n × W)}
    (hO : IsOpen O) (hF : AnalyticOnNhd ℂ F O) :
    ∀ word : List (Fin n), AnalyticOnNhd ℂ (jetSliceJointJet word F) O := by
  intro word
  induction word with
  | nil => exact hF
  | cons i rest ih =>
      exact (ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ), (0 : W))).comp_analyticOnNhd
        (ih.fderiv_of_isOpen hO)

private theorem jetSlice_eq_joint {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] [CompleteSpace W] {n : ℕ}
    {F : ComplexSpace n × W → ℂ} {O : Set (ComplexSpace n × W)}
    (hO : IsOpen O) (hF : AnalyticOnNhd ℂ F O) :
    ∀ (word : List (Fin n)) (X : ComplexSpace n) (w : W), (X, w) ∈ O →
      complexProfileJet word (fun Y => F (Y, w)) X = jetSliceJointJet word F (X, w) := by
  intro word
  induction word with
  | nil => intro X w hXw; rfl
  | cons i rest ih =>
      intro X w hXw
      let V : Set (ComplexSpace n) := {Y | (Y, w) ∈ O}
      have hV : IsOpen V := by
        change IsOpen ((fun Y : ComplexSpace n => (Y, w)) ⁻¹' O)
        exact hO.preimage (continuous_id.prodMk continuous_const)
      have hXV : X ∈ V := hXw
      have hfun : EqOn
          (fun Y => complexProfileJet rest (fun Y' => F (Y', w)) Y)
          (fun Y => jetSliceJointJet rest F (Y, w)) V := by
        intro Y hY
        exact ih Y w hY
      have hderivEq :
          fderiv ℂ (fun Y => complexProfileJet rest (fun Y' => F (Y', w)) Y) X =
            fderiv ℂ (fun Y => jetSliceJointJet rest F (Y, w)) X := by
        calc
          _ = fderivWithin ℂ
              (fun Y => complexProfileJet rest (fun Y' => F (Y', w)) Y) V X :=
            (fderivWithin_of_isOpen hV hXV).symm
          _ = fderivWithin ℂ (fun Y => jetSliceJointJet rest F (Y, w)) V X :=
            fderivWithin_congr hfun (ih X w hXw)
          _ = _ := fderivWithin_of_isOpen hV hXV
      have hJoint : AnalyticOnNhd ℂ (jetSliceJointJet rest F) O :=
        jetSliceJointJet_analytic hO hF rest
      have hJointDiff : DifferentiableAt ℂ (jetSliceJointJet rest F) (X, w) :=
        (hJoint (X, w) hXw).differentiableAt
      have hmapDiff : DifferentiableAt ℂ (fun Y : ComplexSpace n => (Y, w)) X :=
        (hasFDerivAt_prodMk_left X w).differentiableAt
      have hmapFDeriv : fderiv ℂ (fun Y : ComplexSpace n => (Y, w)) X =
          ContinuousLinearMap.inl ℂ (ComplexSpace n) W :=
        (hasFDerivAt_prodMk_left X w).fderiv
      calc
        complexProfileJet (i :: rest) (fun Y => F (Y, w)) X =
            fderiv ℂ (fun Y => complexProfileJet rest (fun Y' => F (Y', w)) Y) X
              (Pi.single i 1) := rfl
        _ = fderiv ℂ (fun Y => jetSliceJointJet rest F (Y, w)) X
              (Pi.single i 1) := by
          exact congrArg (fun D => D (Pi.single i 1)) hderivEq
        _ = fderiv ℂ (jetSliceJointJet rest F) (X, w) (Pi.single i 1, 0) := by
          change fderiv ℂ (jetSliceJointJet rest F ∘
            (fun Y : ComplexSpace n => (Y, w))) X (Pi.single i 1) = _
          rw [fderiv_comp X hJointDiff hmapDiff, hmapFDeriv]
          simp [ContinuousLinearMap.comp_apply]

private theorem analyticOnNhd_jet_slice {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [CompleteSpace W] {n : ℕ} {F : ComplexSpace n × W → ℂ} {O : Set (ComplexSpace n × W)}
    (hO : IsOpen O) (hF : AnalyticOnNhd ℂ F O) (word : List (Fin n)) (X₀ : ComplexSpace n) :
    AnalyticOnNhd ℂ (fun w => complexProfileJet word (fun X => F (X, w)) X₀) {w | (X₀, w) ∈ O} := by
  let A : Set W := {w | (X₀, w) ∈ O}
  have hA : IsOpen A := by
    change IsOpen ((fun w : W => (X₀, w)) ⁻¹' O)
    exact hO.preimage (continuous_const.prodMk continuous_id)
  have hJoint : AnalyticOnNhd ℂ (jetSliceJointJet word F) O :=
    jetSliceJointJet_analytic hO hF word
  have hpair : AnalyticOnNhd ℂ (fun w : W => (X₀, w)) A := by
    intro w hw
    exact analyticAt_const.prod analyticAt_id
  have hcomp : AnalyticOnNhd ℂ (fun w : W => jetSliceJointJet word F (X₀, w)) A := by
    exact hJoint.comp hpair (by intro w hw; exact hw)
  have hEq : A.EqOn (fun w => jetSliceJointJet word F (X₀, w))
      (fun w => complexProfileJet word (fun X => F (X, w)) X₀) := by
    intro w hw
    exact (jetSlice_eq_joint hO hF word X₀ w hw).symm
  exact AnalyticOnNhd.congr hA hcomp hEq

private theorem mixedAnalyticAtFinAppend {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {m k : ℕ} {f : E → ComplexSpace m} {g : E → ComplexSpace k}
    {x : E} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => Fin.append (f y) (g y)) x := by
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp hf) j
  · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp hg) j

abbrev LateralBPoint (S : AdditiveBSpec) :=
  ℂ × ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)

private lemma lateralSlowProfiles_analyticAt (G : AdditiveLateralGeometry) (S : SlowProfileList)
    {p : ℕ} (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R)
    (x : ℂ × ℂ × ComplexSpace (S.count + 1 + p))
    (hx1 : x.1 ∈ G.innerRoom upper q R) (hx2 : x.2.1 ∈ G.domain upper q R)
    (k : Fin (S.count + 1)) :
    AnalyticAt ℂ (fun y => lateralSlowProfiles G S upper q R y k) x := by
  let coordProj : (ℂ × ℂ × ComplexSpace (S.count + 1 + p)) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (Fin.castAdd p k)).comp
      ((ContinuousLinearMap.snd ℂ ℂ (ComplexSpace (S.count + 1 + p))).comp
        (ContinuousLinearMap.snd ℂ ℂ (ℂ × ComplexSpace (S.count + 1 + p))))
  have hcoord : AnalyticAt ℂ (fun y => y.2.2 (Fin.castAdd p k)) x :=
    coordProj.analyticAt x
  let clockProj : (ℂ × ℂ × ComplexSpace (S.count + 1 + p)) →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ (ComplexSpace (S.count + 1 + p))).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × ComplexSpace (S.count + 1 + p)))
  have hclock : AnalyticAt ℂ clockProj x :=
    clockProj.analyticAt x
  let firstProj : (ℂ × ℂ × ComplexSpace (S.count + 1 + p)) →L[ℂ] ℂ :=
    ContinuousLinearMap.fst ℂ ℂ (ℂ × ComplexSpace (S.count + 1 + p))
  have hfirst : AnalyticAt ℂ firstProj x :=
    firstProj.analyticAt x
  have hlog21 : AnalyticAt ℂ (fun y => G.logarithm upper q R y.2.1) x := by
    have hg : AnalyticAt ℂ (G.logarithm upper q R) (clockProj x) :=
      G.analytic upper q R hq hR x.2.1 hx2
    have hcomp : AnalyticAt ℂ (G.logarithm upper q R ∘ clockProj) x :=
      AnalyticAt.comp hg (f := clockProj) hclock
    exact hcomp
  have hx1_dom : x.1 ∈ G.domain upper q R := innerRoom_subset_domain G upper q R hx1
  have hlog1 : AnalyticAt ℂ (fun y => G.logarithm upper q R y.1) x := by
    have hg : AnalyticAt ℂ (G.logarithm upper q R) (firstProj x) :=
      G.analytic upper q R hq hR x.1 hx1_dom
    have hcomp : AnalyticAt ℂ (G.logarithm upper q R ∘ firstProj) x :=
      AnalyticAt.comp hg (f := firstProj) hfirst
    exact hcomp
  have hif : AnalyticAt ℂ (fun y =>
      if 0 < additiveSlowWeight S k then
        G.logarithm upper q R y.2.1
      else G.logarithm upper q R y.2.1 - G.logarithm upper q R y.1) x := by
    split_ifs with hw
    · exact hlog21
    · exact hlog21.sub hlog1
  have harg : AnalyticAt ℂ (fun y =>
      (additiveSlowWeight S k : ℂ) *
        (if 0 < additiveSlowWeight S k then
          G.logarithm upper q R y.2.1
        else G.logarithm upper q R y.2.1 - G.logarithm upper q R y.1)) x :=
    analyticAt_const.mul hif
  have hexp : AnalyticAt ℂ (fun y =>
      Complex.exp ((additiveSlowWeight S k : ℂ) *
        (if 0 < additiveSlowWeight S k then
          G.logarithm upper q R y.2.1
        else G.logarithm upper q R y.2.1 - G.logarithm upper q R y.1))) x :=
    analyticAt_cexp.comp harg
  exact hcoord.mul hexp

private def additiveBFieldJoint (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (upper : Bool) (q R : ℝ)
    (p : ComplexSpace (S.left.count + S.right.count + 1) × AdditiveBPoint S) : ℂ :=
  additiveBFieldValue G S upper q R p.2
    (fun i => p.1 (Fin.castAdd 1 i)) (p.2.2 + p.1 (Fin.last (S.left.count + S.right.count)))

private def additiveBFieldJointArgs (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (upper : Bool) (q R : ℝ)
    (p : ComplexSpace (S.left.count + S.right.count + 1) × AdditiveBPoint S) :
    ComplexSpace (S.slow.count + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (Fin.append (Fin.append
    (fun i => lateralSlowProfiles G S.slow upper q R p.2.1 (Fin.castAdd 1 i))
    (fun i => p.1 (Fin.castAdd 1 (Fin.castAdd S.right.count i))))
    (fun i => p.1 (Fin.castAdd 1 (Fin.natAdd S.left.count i))))
    (fun _ : Fin 1 => p.2.2 + p.1 (Fin.last (S.left.count + S.right.count))))
    (fun i => p.2.1.2.2 (Fin.natAdd (S.slow.count + 1) i))

private lemma additiveBFieldJoint_analyticAt (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius : ℝ) (upper : Bool) (q R : ℝ)
    (hq : G.threshold < q) (hR : 4 * q < R)
    (hroom : ResidualProfileRoom S G profileRadius parameterRadius stateRadius)
    (hη : parameterRadius ≤ S.parameterRadius) (hr : stateRadius ≤ S.stateRadius)
    (x : AdditiveBPoint S)
    (hx : x ∈ additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R) :
    AnalyticAt ℂ (additiveBFieldJoint G S upper q R) (0, x) := by
  let K := S.left.count + S.right.count
  let E := ComplexSpace (K + 1) × AdditiveBPoint S
  have hroom_lt : ‖lateralSlowProfiles G S.slow upper q R x.1‖ < S.profileRadius :=
    (hroom upper q R x hq hR hx).trans_le (min_le_left _ _)
  have hX : ‖fun i : Fin S.slow.count =>
      lateralSlowProfiles G S.slow upper q R x.1 (Fin.castAdd 1 i)‖ < S.profileRadius :=
    lt_of_le_of_lt
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
        norm_le_pi_norm (lateralSlowProfiles G S.slow upper q R x.1) (Fin.castAdd 1 i))
      hroom_lt
  have hE : ‖(0 : ComplexSpace S.left.count)‖ < S.profileRadius := by
    rw [norm_zero]
    exact S.profileRadius_positive
  have hH : ‖(0 : ComplexSpace S.right.count)‖ < S.profileRadius := by
    rw [norm_zero]
    exact S.profileRadius_positive
  have hz : ‖(x.2 + (0 : ComplexSpace (K + 1)) (Fin.last K)) - (S.stateCenter : ℂ)‖ < S.stateRadius := by
    have : (0 : ComplexSpace (K + 1)) (Fin.last K) = 0 := rfl
    rw [this, add_zero]
    exact hx.2.2.2.trans_le hr
  have hη' : ‖(fun i : Fin S.ordinaryDimension => x.1.2.2 (Fin.natAdd (S.slow.count + 1) i)) -
      complexify S.parameterCenter‖ < S.parameterRadius :=
    hx.2.2.1.2.trans_le hη
  have hdomain_mem : additiveBFieldJointArgs G S upper q R (0, x) ∈ S.field.domain := by
    have hroom_call := S.larger_room
      (fun i => lateralSlowProfiles G S.slow upper q R x.1 (Fin.castAdd 1 i))
      0 0 (x.2 + (0 : ComplexSpace (K + 1)) (Fin.last K))
      (fun i => x.1.2.2 (Fin.natAdd (S.slow.count + 1) i))
      hX hE hH hz hη'
    exact hroom_call
  let Lat : LateralBPoint S := x.1
  have hLat1 : Lat.1 ∈ G.innerRoom upper q R := hx.1
  have hLat2 : Lat.2.1 ∈ G.domain upper q R := hx.2.1
  have hf1 : AnalyticAt ℂ (fun p : E => fun i : Fin S.slow.count =>
      lateralSlowProfiles G S.slow upper q R p.2.1 (Fin.castAdd 1 i)) (0, x) := by
    apply AnalyticAt.pi
    intro i
    let Llat : E →L[ℂ] LateralBPoint S :=
      (ContinuousLinearMap.fst ℂ (LateralBPoint S) ℂ).comp
        (ContinuousLinearMap.snd ℂ (ComplexSpace (K + 1)) (AdditiveBPoint S))
    have hLlat : AnalyticAt ℂ Llat (0, x) := Llat.analyticAt (0, x)
    have hprof := lateralSlowProfiles_analyticAt G S.slow upper q R hq hR Lat hLat1 hLat2 (Fin.castAdd 1 i)
    exact hprof.comp hLlat
  have hf2 : AnalyticAt ℂ (fun p : E => fun i : Fin S.left.count =>
      p.1 (Fin.castAdd 1 (Fin.castAdd S.right.count i))) (0, x) := by
    apply AnalyticAt.pi
    intro i
    let L : E →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (Fin.castAdd 1 (Fin.castAdd S.right.count i))).comp
        (ContinuousLinearMap.fst ℂ (ComplexSpace (K + 1)) (AdditiveBPoint S))
    have hL_eq : (fun p : E => p.1 (Fin.castAdd 1 (Fin.castAdd S.right.count i))) = ⇑L := rfl
    rw [hL_eq]
    exact L.analyticAt (0, x)
  have hf3 : AnalyticAt ℂ (fun p : E => fun i : Fin S.right.count =>
      p.1 (Fin.castAdd 1 (Fin.natAdd S.left.count i))) (0, x) := by
    apply AnalyticAt.pi
    intro i
    let L : E →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (Fin.castAdd 1 (Fin.natAdd S.left.count i))).comp
        (ContinuousLinearMap.fst ℂ (ComplexSpace (K + 1)) (AdditiveBPoint S))
    have hL_eq : (fun p : E => p.1 (Fin.castAdd 1 (Fin.natAdd S.left.count i))) = ⇑L := rfl
    rw [hL_eq]
    exact L.analyticAt (0, x)
  have hf4 : AnalyticAt ℂ (fun p : E => fun _ : Fin 1 =>
      p.2.2 + p.1 (Fin.last K)) (0, x) := by
    apply AnalyticAt.pi
    intro _
    let L1 : E →L[ℂ] ℂ :=
      (ContinuousLinearMap.snd ℂ (LateralBPoint S) ℂ).comp
        (ContinuousLinearMap.snd ℂ (ComplexSpace (K + 1)) (AdditiveBPoint S))
    let L2 : E →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (Fin.last K)).comp
        (ContinuousLinearMap.fst ℂ (ComplexSpace (K + 1)) (AdditiveBPoint S))
    have hL_eq : (fun p : E => p.2.2 + p.1 (Fin.last K)) = (fun p => L1 p + L2 p) := rfl
    rw [hL_eq]
    exact (L1.analyticAt (0, x)).add (L2.analyticAt (0, x))
  have hf5 : AnalyticAt ℂ (fun p : E => fun i : Fin S.ordinaryDimension =>
      p.2.1.2.2 (Fin.natAdd (S.slow.count + 1) i)) (0, x) := by
    apply AnalyticAt.pi
    intro i
    let pr : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) →L[ℂ] ℂ :=
      ContinuousLinearMap.proj (Fin.natAdd (S.slow.count + 1) i)
    let si : ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) →L[ℂ]
        ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
      ContinuousLinearMap.snd ℂ ℂ (ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    let so : LateralBPoint S →L[ℂ]
        ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
      ContinuousLinearMap.snd ℂ ℂ (ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    let sp : AdditiveBPoint S →L[ℂ] LateralBPoint S :=
      ContinuousLinearMap.fst ℂ (LateralBPoint S) ℂ
    let se : E →L[ℂ] AdditiveBPoint S :=
      ContinuousLinearMap.snd ℂ (ComplexSpace (K + 1)) (AdditiveBPoint S)
    let L : E →L[ℂ] ℂ := pr.comp (si.comp (so.comp (sp.comp se)))
    have hL_eq : (fun p : E => p.2.1.2.2 (Fin.natAdd (S.slow.count + 1) i)) = ⇑L := rfl
    rw [hL_eq]
    exact L.analyticAt (0, x)
  have hargs : AnalyticAt ℂ (additiveBFieldJointArgs G S upper q R) (0, x) :=
    mixedAnalyticAtFinAppend (mixedAnalyticAtFinAppend (mixedAnalyticAtFinAppend
      (mixedAnalyticAtFinAppend hf1 hf2) hf3) hf4) hf5
  have hval : AnalyticAt ℂ (S.field.value ∘ additiveBFieldJointArgs G S upper q R) (0, x) :=
    AnalyticAt.comp (S.field.analytic _ hdomain_mem) hargs
  exact hval

/- Proof sketch. Fix `x₀` in the domain. The map
`(x, y) ↦ additiveBFieldValue G S upper q R x (fun i => y (Fin.castAdd 1 i)) (x.2 + y (Fin.last _))`
is analytic near `(x₀, 0)`: `S.field.value` is analytic on the open `S.field.domain`, and its
argument (an `Fin.append` of the lateral profiles, the fast slots, the shifted state and the
ordinary slots) is analytic in `(x, y)` and lies in `S.field.domain` near `(x₀, 0)` by
`S.larger_room` (profiles: `hroom` gives `‖·‖ < S.profileRadius`; ordinary slots: the box gives
`< parameterRadius ≤ S.parameterRadius`; state: `‖x₀.2 - S.stateCenter‖ < stateRadius ≤ S.stateRadius`,
strict, so a neighbourhood works; fast slots small). The profiles are analytic in `x` because
`G.logarithm upper q R` is analytic on the extended polygon (`G.analytic`). Then
`additiveBFieldTaylor … x α = complexProfileJet word (fun X => F (x, X)) 0 / ∏ α_i!`, and
jets of a jointly analytic function are analytic in the parameter (see
`Hilbert16/AdditivePrimitives/ParametricJets.lean`, `JetCauchy.lean`, `TorusAveraging.lean:162`). -/
/-- Every Taylor coefficient of the original field in the fast and state increments, at zero
fast variables and the current state, is analytic on the residual domain.
Source: `06-additive.tex:255–264,373–379`. -/
theorem analyticOnNhd_additiveBFieldTaylor (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius : ℝ) (upper : Bool) (q R : ℝ)
    (hq : G.threshold < q) (hR : 4 * q < R)
    (hroom : ResidualProfileRoom S G profileRadius parameterRadius stateRadius)
    (hη : parameterRadius ≤ S.parameterRadius) (hr : stateRadius ≤ S.stateRadius)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
    AnalyticOnNhd ℂ (fun x => additiveBFieldTaylor G S upper q R x α)
      (additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R) := by
  let K := S.left.count + S.right.count
  let word := (List.finRange (K + 1)).flatMap fun i => List.replicate (α i) i
  let denom := ∏ i : Fin (K + 1), ((α i).factorial : ℂ)
  let F := additiveBFieldJoint G S upper q R
  let O : Set (ComplexSpace (K + 1) × AdditiveBPoint S) := {p | AnalyticAt ℂ F p}
  have hO : IsOpen O := isOpen_analyticAt ℂ F
  have hF : AnalyticOnNhd ℂ F O := fun p hp => hp
  have hjet := analyticOnNhd_jet_slice hO hF word (0 : ComplexSpace (K + 1))
  intro x hx
  have hJointAt : (0, x) ∈ O := additiveBFieldJoint_analyticAt S G profileRadius parameterRadius
    stateRadius upper q R hq hR hroom hη hr x hx
  have hx_slice : x ∈ {w | ((0 : ComplexSpace (K + 1)), w) ∈ O} := hJointAt
  have hjet_at : AnalyticAt ℂ (fun w => complexProfileJet word (fun X => F (X, w)) 0) x :=
    hjet x hx_slice
  have hjet_div : AnalyticAt ℂ (fun w => complexProfileJet word (fun X => F (X, w)) 0 / denom) x :=
    hjet_at.div_const
  have heq : (fun w => additiveBFieldTaylor G S upper q R w α) =
      (fun w => complexProfileJet word (fun X => F (X, w)) 0 / denom) := by
    funext w
    dsimp [additiveBFieldTaylor, F, additiveBFieldJoint, word, denom]
    rw [mixedProfileTaylorCoefficientZero]
  rw [heq]
  exact hjet_div

end Hilbert16.AdditiveB
