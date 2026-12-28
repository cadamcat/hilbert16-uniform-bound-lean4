import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # The formal Taylor coefficients of the field are analytic -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem formalTaylor_mixedAppendZeroRight {n : ℕ} (x : ComplexSpace n) :
    Fin.append x (0 : ComplexSpace 0) = x := by
  have h0 : (0 : ComplexSpace 0) = Fin.elim0 := Subsingleton.elim _ _
  rw [h0, Fin.append_elim0]
  funext i
  simp

private theorem formalTaylor_profileTaylorCoefficientZero {n : ℕ}
    (μ : Fin n → ℕ) (f : ComplexSpace n → ℂ) :
    profileTaylorCoefficient (p := 0) μ f 0 =
      complexProfileJet ((List.finRange n).flatMap fun i => List.replicate (μ i) i) f 0 /
        ∏ i : Fin n, ((μ i).factorial : ℂ) := by
  unfold profileTaylorCoefficient
  have hslice : (fun x : ComplexSpace n => f (Fin.append x (0 : ComplexSpace 0))) = f := by
    funext x
    rw [formalTaylor_mixedAppendZeroRight x]
  rw [hslice]

private def formalTaylorJetSliceJointJet {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] {n : ℕ} (word : List (Fin n))
    (F : ComplexSpace n × W → ℂ) : ComplexSpace n × W → ℂ :=
  match word with
  | [] => F
  | i :: rest => fun z => fderiv ℂ (formalTaylorJetSliceJointJet rest F) z (Pi.single i 1, 0)

private theorem formalTaylorJetSliceJointJet_analytic {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] [CompleteSpace W] {n : ℕ}
    {F : ComplexSpace n × W → ℂ} {O : Set (ComplexSpace n × W)}
    (hO : IsOpen O) (hF : AnalyticOnNhd ℂ F O) :
    ∀ word : List (Fin n), AnalyticOnNhd ℂ (formalTaylorJetSliceJointJet word F) O := by
  intro word
  induction word with
  | nil => exact hF
  | cons i rest ih =>
      exact (ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ), (0 : W))).comp_analyticOnNhd
        (ih.fderiv_of_isOpen hO)

private theorem formalTaylorJetSlice_eq_joint {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] [CompleteSpace W] {n : ℕ}
    {F : ComplexSpace n × W → ℂ} {O : Set (ComplexSpace n × W)}
    (hO : IsOpen O) (hF : AnalyticOnNhd ℂ F O) :
    ∀ (word : List (Fin n)) (X : ComplexSpace n) (w : W), (X, w) ∈ O →
      complexProfileJet word (fun Y => F (Y, w)) X = formalTaylorJetSliceJointJet word F (X, w) := by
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
          (fun Y => formalTaylorJetSliceJointJet rest F (Y, w)) V := by
        intro Y hY
        exact ih Y w hY
      have hderivEq :
          fderiv ℂ (fun Y => complexProfileJet rest (fun Y' => F (Y', w)) Y) X =
            fderiv ℂ (fun Y => formalTaylorJetSliceJointJet rest F (Y, w)) X := by
        calc
          _ = fderivWithin ℂ
              (fun Y => complexProfileJet rest (fun Y' => F (Y', w)) Y) V X :=
            (fderivWithin_of_isOpen hV hXV).symm
          _ = fderivWithin ℂ (fun Y => formalTaylorJetSliceJointJet rest F (Y, w)) V X :=
            fderivWithin_congr hfun (ih X w hXw)
          _ = _ := fderivWithin_of_isOpen hV hXV
      have hJoint : AnalyticOnNhd ℂ (formalTaylorJetSliceJointJet rest F) O :=
        formalTaylorJetSliceJointJet_analytic hO hF rest
      have hJointDiff : DifferentiableAt ℂ (formalTaylorJetSliceJointJet rest F) (X, w) :=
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
        _ = fderiv ℂ (fun Y => formalTaylorJetSliceJointJet rest F (Y, w)) X
              (Pi.single i 1) := congrArg (fun D => D (Pi.single i 1)) hderivEq
        _ = fderiv ℂ (formalTaylorJetSliceJointJet rest F) (X, w) (Pi.single i 1, 0) := by
          change fderiv ℂ (formalTaylorJetSliceJointJet rest F ∘
            (fun Y : ComplexSpace n => (Y, w))) X (Pi.single i 1) = _
          rw [fderiv_comp X hJointDiff hmapDiff, hmapFDeriv]
          simp [ContinuousLinearMap.comp_apply]

private theorem analyticOnNhd_formalTaylor_jetSlice {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] [CompleteSpace W] {n : ℕ} {F : ComplexSpace n × W → ℂ}
    {O : Set (ComplexSpace n × W)} (hO : IsOpen O) (hF : AnalyticOnNhd ℂ F O)
    (word : List (Fin n)) (X₀ : ComplexSpace n) :
    AnalyticOnNhd ℂ (fun w => complexProfileJet word (fun X => F (X, w)) X₀)
      {w | (X₀, w) ∈ O} := by
  let A : Set W := {w | (X₀, w) ∈ O}
  have hA : IsOpen A := by
    change IsOpen ((fun w : W => (X₀, w)) ⁻¹' O)
    exact hO.preimage (continuous_const.prodMk continuous_id)
  have hJoint : AnalyticOnNhd ℂ (formalTaylorJetSliceJointJet word F) O :=
    formalTaylorJetSliceJointJet_analytic hO hF word
  have hpair : AnalyticOnNhd ℂ (fun w : W => (X₀, w)) A := by
    intro w hw
    exact analyticAt_const.prod analyticAt_id
  have hcomp : AnalyticOnNhd ℂ (fun w : W => formalTaylorJetSliceJointJet word F (X₀, w)) A :=
    hJoint.comp hpair (by intro w hw; exact hw)
  have hEq : A.EqOn (fun w => formalTaylorJetSliceJointJet word F (X₀, w))
      (fun w => complexProfileJet word (fun X => F (X, w)) X₀) := by
    intro w hw
    exact (formalTaylorJetSlice_eq_joint hO hF word X₀ w hw).symm
  exact AnalyticOnNhd.congr hA hcomp hEq

private theorem formalTaylor_mixedAnalyticAtFinAppend {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {m k : ℕ} {f : E → ComplexSpace m} {g : E → ComplexSpace k}
    {x : E} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => Fin.append (f y) (g y)) x := by
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp hf) j
  · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp hg) j

private theorem analyticAt_residualFormalFieldJoint (S : AdditiveBSpec)
    (x : AdditiveBSlowArguments S) (hx : x ∈ residualFormalFieldBox S) :
    AnalyticAt ℂ
      (fun p : ComplexSpace (S.left.count + S.right.count + 1) × AdditiveBSlowArguments S =>
        residualFormalFieldValue S p.2 (fun i => p.1 (Fin.castAdd 1 i))
          (formalState S p.2 + p.1 (Fin.last (S.left.count + S.right.count)))) (0, x) := by
  let K := S.left.count + S.right.count
  let E := ComplexSpace (K + 1) × AdditiveBSlowArguments S
  let profiles : E → ComplexSpace S.slow.count := fun p i =>
    p.2 (Fin.castAdd (1 + S.ordinaryDimension) (Fin.castAdd 1 i))
  let leftFast : E → ComplexSpace S.left.count := fun p i =>
    p.1 (Fin.castAdd 1 (Fin.castAdd S.right.count i))
  let rightFast : E → ComplexSpace S.right.count := fun p i =>
    p.1 (Fin.castAdd 1 (Fin.natAdd S.left.count i))
  let state : E → ComplexSpace 1 := fun p _ =>
    formalState S p.2 + p.1 (Fin.last K)
  let ordinary : E → ComplexSpace S.ordinaryDimension := fun p i =>
    p.2 (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))
  let arg : E → ComplexSpace _ := fun p =>
    Fin.append (Fin.append (Fin.append (Fin.append (profiles p) (leftFast p))
      (rightFast p)) (state p)) (ordinary p)
  have hprofiles : AnalyticAt ℂ profiles (0, x) := by
    apply AnalyticAt.pi
    intro i
    let L : E →L[ℂ] ℂ := (ContinuousLinearMap.proj
      (Fin.castAdd (1 + S.ordinaryDimension) (Fin.castAdd 1 i))).comp
        (ContinuousLinearMap.snd ℂ (ComplexSpace (K + 1)) (AdditiveBSlowArguments S))
    have hL : (fun p : E => profiles p i) = ⇑L := rfl
    rw [hL]
    exact L.analyticAt (0, x)
  have hleft : AnalyticAt ℂ leftFast (0, x) := by
    apply AnalyticAt.pi
    intro i
    let L : E →L[ℂ] ℂ := (ContinuousLinearMap.proj
      (Fin.castAdd 1 (Fin.castAdd S.right.count i))).comp
        (ContinuousLinearMap.fst ℂ (ComplexSpace (K + 1)) (AdditiveBSlowArguments S))
    have hL : (fun p : E => leftFast p i) = ⇑L := rfl
    rw [hL]
    exact L.analyticAt (0, x)
  have hright : AnalyticAt ℂ rightFast (0, x) := by
    apply AnalyticAt.pi
    intro i
    let L : E →L[ℂ] ℂ := (ContinuousLinearMap.proj
      (Fin.castAdd 1 (Fin.natAdd S.left.count i))).comp
        (ContinuousLinearMap.fst ℂ (ComplexSpace (K + 1)) (AdditiveBSlowArguments S))
    have hL : (fun p : E => rightFast p i) = ⇑L := rfl
    rw [hL]
    exact L.analyticAt (0, x)
  have hstate : AnalyticAt ℂ state (0, x) := by
    apply AnalyticAt.pi
    intro i
    let L₁ : E →L[ℂ] ℂ := (ContinuousLinearMap.proj
      (Fin.natAdd (S.slow.count + 1) (Fin.castAdd S.ordinaryDimension (0 : Fin 1)))).comp
        (ContinuousLinearMap.snd ℂ (ComplexSpace (K + 1)) (AdditiveBSlowArguments S))
    let L₂ : E →L[ℂ] ℂ := (ContinuousLinearMap.proj (Fin.last K)).comp
        (ContinuousLinearMap.fst ℂ (ComplexSpace (K + 1)) (AdditiveBSlowArguments S))
    have hL : (fun p : E => state p i) = fun p => L₁ p + L₂ p := by
      funext p
      rfl
    rw [hL]
    exact (L₁.analyticAt (0, x)).add (L₂.analyticAt (0, x))
  have hordinary : AnalyticAt ℂ ordinary (0, x) := by
    apply AnalyticAt.pi
    intro i
    let L : E →L[ℂ] ℂ := (ContinuousLinearMap.proj
      (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))).comp
        (ContinuousLinearMap.snd ℂ (ComplexSpace (K + 1)) (AdditiveBSlowArguments S))
    have hL : (fun p : E => ordinary p i) = ⇑L := rfl
    rw [hL]
    exact L.analyticAt (0, x)
  have harg : AnalyticAt ℂ arg (0, x) :=
    formalTaylor_mixedAnalyticAtFinAppend
      (formalTaylor_mixedAnalyticAtFinAppend
        (formalTaylor_mixedAnalyticAtFinAppend
          (formalTaylor_mixedAnalyticAtFinAppend hprofiles hleft) hright) hstate) hordinary
  have hprofiles_norm :
      ‖fun i : Fin S.slow.count => formalProfiles S x (Fin.castAdd 1 i)‖ < S.profileRadius := by
    have hle : ‖fun i : Fin S.slow.count => formalProfiles S x (Fin.castAdd 1 i)‖ ≤
        ‖formalProfiles S x‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
        norm_le_pi_norm (formalProfiles S x) (Fin.castAdd 1 i)
    exact hle.trans_lt (hx.1.trans_le (min_le_left _ _))
  have hordinaryAll :
      ‖(fun i : Fin (1 + S.ordinaryDimension) =>
          x (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ <
        min S.parameterRadius S.stateRadius := hx.2
  let ordinaryVector : ComplexSpace (1 + S.ordinaryDimension) := fun i =>
    x (Fin.natAdd (S.slow.count + 1) i)
  have hstate_norm :
      ‖formalState S x - (S.stateCenter : ℂ)‖ < S.stateRadius := by
    have hle := norm_le_pi_norm (ordinaryVector - additiveBSlowCenter S)
      (Fin.castAdd S.ordinaryDimension (0 : Fin 1))
    have hle' : ‖formalState S x - (S.stateCenter : ℂ)‖ ≤
        ‖ordinaryVector - additiveBSlowCenter S‖ := by
      simpa [ordinaryVector, formalState, additiveBSlowCenter] using hle
    exact hle'.trans_lt (hordinaryAll.trans_le (min_le_right _ _))
  let parameterVector : ComplexSpace S.ordinaryDimension := fun i =>
    x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))
  have hparameters_norm :
      ‖(fun i : Fin S.ordinaryDimension =>
          x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))) -
        complexify S.parameterCenter‖ < S.parameterRadius := by
    have hle :
        ‖parameterVector - complexify S.parameterCenter‖ ≤
          ‖ordinaryVector - additiveBSlowCenter S‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro i
      simpa [parameterVector, ordinaryVector, additiveBSlowCenter, complexify] using
        norm_le_pi_norm (ordinaryVector - additiveBSlowCenter S)
        (Fin.natAdd 1 i)
    exact hle.trans_lt (hordinaryAll.trans_le (min_le_left _ _))
  have harg_mem : arg (0, x) ∈ S.field.domain := by
    have hleft_zero : leftFast (0, x) = 0 := by
      funext i
      simp [leftFast]
    have hright_zero : rightFast (0, x) = 0 := by
      funext i
      simp [rightFast]
    have hleft_bound : ‖leftFast (0, x)‖ < S.profileRadius := by
      rw [hleft_zero]
      simpa using S.profileRadius_positive
    have hright_bound : ‖rightFast (0, x)‖ < S.profileRadius := by
      rw [hright_zero]
      simpa using S.profileRadius_positive
    have hroom := S.larger_room (profiles (0, x)) (leftFast (0, x)) (rightFast (0, x))
      (formalState S x) (ordinary (0, x))
      (by simpa [profiles, formalProfiles] using hprofiles_norm) hleft_bound hright_bound
      hstate_norm (by simpa [ordinary] using hparameters_norm)
    change Fin.append (Fin.append (Fin.append (Fin.append (profiles (0, x))
      (leftFast (0, x))) (rightFast (0, x))) (state (0, x))) (ordinary (0, x)) ∈
        S.field.domain
    simpa [profiles, state, ordinary, formalProfiles, formalState] using hroom
  change AnalyticAt ℂ (S.field.value ∘ arg) (0, x)
  exact (S.field.analytic _ harg_mem).comp harg

/- Proof sketch. As `analyticOnNhd_additiveBFieldTaylor` (`Pending/ResidualFieldTaylor.lean`) with
independent slow arguments. The map `(x, y) ↦ residualFormalFieldValue S x (fast y)
(formalState S x + y last)` is the field composed with a continuous affine map; at `x` in the field
box and `y` near `0` its argument lies in `S.field.domain` (`S.larger_room`: profiles without the
clock correction `< S.profileRadius`, fast slots small, state and ordinary slots in their balls), so
it is jointly analytic near `(x, 0)` (`S.field.analytic`, `S.field.domain_open`). A fixed
`complexProfileJet` in `y` at `y = 0` of a jointly analytic function is analytic in `x` (iterate
`AnalyticOnNhd.fderiv` and evaluate at the basis directions); divide by the factorials. -/
/-- Each formal Taylor coefficient of the field is analytic on the field box.
Source: `06-additive.tex:255–264,475–493`. -/
theorem analyticOnNhd_residualFormalTaylor (S : AdditiveBSpec)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
    AnalyticOnNhd ℂ (fun x => residualFormalTaylor S x α) (residualFormalFieldBox S) := by
  let K := S.left.count + S.right.count
  let n := K + 1
  let word := (List.finRange n).flatMap fun i => List.replicate (α i) i
  let denom := ∏ i : Fin n, ((α i).factorial : ℂ)
  let F : ComplexSpace n × AdditiveBSlowArguments S → ℂ := fun p =>
    residualFormalFieldValue S p.2 (fun i => p.1 (Fin.castAdd 1 i))
      (formalState S p.2 + p.1 (Fin.last K))
  let O : Set (ComplexSpace n × AdditiveBSlowArguments S) := {p | AnalyticAt ℂ F p}
  have hO : IsOpen O := isOpen_analyticAt ℂ F
  have hF : AnalyticOnNhd ℂ F O := fun p hp => hp
  have hjet := analyticOnNhd_formalTaylor_jetSlice hO hF word (0 : ComplexSpace n)
  intro x hx
  have hJointAt : (0, x) ∈ O :=
    analyticAt_residualFormalFieldJoint S x hx
  have hx_slice : x ∈ {w | ((0 : ComplexSpace n), w) ∈ O} := hJointAt
  have hjet_at :
      AnalyticAt ℂ (fun w => complexProfileJet word (fun X => F (X, w)) 0) x :=
    hjet x hx_slice
  have hjet_div :
      AnalyticAt ℂ (fun w => complexProfileJet word (fun X => F (X, w)) 0 / denom) x :=
    hjet_at.div_const
  have heq : (fun w => residualFormalTaylor S w α) =
      (fun w => complexProfileJet word (fun X => F (X, w)) 0 / denom) := by
    funext w
    dsimp [residualFormalTaylor, F, word, denom]
    rw [formalTaylor_profileTaylorCoefficientZero]
  rw [heq]
  exact hjet_div

end Hilbert16.AdditiveB
