import Hilbert16.AdditiveB.ResidualParts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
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
/-! # Pure state increments of the field have zero Taylor coefficients -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- A derivative in the last coordinate, at a point of an open set where the function vanishes
whenever the earlier coordinates are zero, is zero: the affine line in that direction preserves
the earlier coordinates and meets the open set in a neighbourhood of the base point. -/
private lemma fderiv_last_zero_of_fast_slice {n : ℕ}
    (U : Set (Fin (n + 1) → ℂ)) (hU : IsOpen U)
    (f : (Fin (n + 1) → ℂ) → ℂ) {Y : Fin (n + 1) → ℂ}
    (hY : Y ∈ U) (hfast : ∀ i : Fin n, Y (Fin.castAdd 1 i) = 0)
    (hf : ∀ Z, Z ∈ U → (∀ i : Fin n, Z (Fin.castAdd 1 i) = 0) → f Z = 0) :
    fderiv ℂ f Y (Pi.single (Fin.last n) 1) = 0 := by
  by_cases hd : DifferentiableAt ℂ f Y
  · let v : Fin (n + 1) → ℂ := Pi.single (Fin.last n) 1
    let line : ℂ → Fin (n + 1) → ℂ := fun s => Y + s • v
    let L : ℂ →L[ℂ] (Fin (n + 1) → ℂ) := ContinuousLinearMap.toSpanSingleton ℂ v
    have hlineContinuous : Continuous line := by
      have hlineEq : line = fun s => Y + L s := by
        funext s
        simp [line, L, v, ContinuousLinearMap.toSpanSingleton_apply]
      rw [hlineEq]
      exact continuous_const.add L.continuous
    let V : Set ℂ := {s | line s ∈ U}
    have hV : IsOpen V := hU.preimage hlineContinuous
    have hV0 : (0 : ℂ) ∈ V := by
      change line 0 ∈ U
      simpa [line] using hY
    have hlineFast : ∀ s i, line s (Fin.castAdd 1 i) = 0 := by
      intro s i
      have hne : Fin.castAdd 1 i ≠ Fin.last n := Fin.castSucc_ne_last i
      simp [line, v, hfast i, hne]
    have hEq : EqOn (fun s => f (line s)) (fun _ : ℂ => (0 : ℂ)) V := by
      intro s hs
      exact hf (line s) hs (hlineFast s)
    have hderivZero : deriv (fun s => f (line s)) 0 = 0 := by
      rw [← derivWithin_of_isOpen hV hV0]
      rw [derivWithin_congr hEq (hEq hV0)]
      simp
    have hlineHas : HasFDerivAt line L 0 := by
      simpa [line, L, ContinuousLinearMap.toSpanSingleton_apply] using
        (L.hasFDerivAt).const_add Y
    have hd' : HasFDerivAt f (fderiv ℂ f Y) (line 0) := by
      simpa [line] using hd.hasFDerivAt
    have hcomp : HasFDerivAt (fun s => f (line s))
        ((fderiv ℂ f Y).comp L) 0 := by
      simpa [Function.comp_def] using
        (HasFDerivAt.comp (g := f) (f := line) (x := (0 : ℂ)) hd' hlineHas)
    have hformula : deriv (fun s => f (line s)) 0 =
        fderiv ℂ f Y (Pi.single (Fin.last n) 1) := by
      rw [deriv, hcomp.fderiv]
      simp [L, v]
    rw [hformula] at hderivZero
    exact hderivZero
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simp

/- Iterated profile derivatives along a word that uses only the last coordinate vanish on the
fast-zero slice, by induction on the word. -/
private lemma complexProfileJet_last_zero_of_fast_slice {n : ℕ}
    (U : Set (Fin (n + 1) → ℂ)) (hU : IsOpen U)
    (w : List (Fin (n + 1))) (hw : ∀ i ∈ w, i = Fin.last n)
    (f : (Fin (n + 1) → ℂ) → ℂ)
    (hf : ∀ Y, Y ∈ U → (∀ i : Fin n, Y (Fin.castAdd 1 i) = 0) → f Y = 0)
    {Y : Fin (n + 1) → ℂ} (hY : Y ∈ U)
    (hfast : ∀ i : Fin n, Y (Fin.castAdd 1 i) = 0) :
    complexProfileJet w f Y = 0 := by
  induction w generalizing Y hY hfast with
  | nil =>
      simpa [complexProfileJet] using hf Y hY hfast
  | cons i rest ih =>
      have hi : i = Fin.last n := hw i (by simp)
      subst i
      simp only [complexProfileJet]
      apply fderiv_last_zero_of_fast_slice U hU (complexProfileJet rest f) hY hfast
      intro Z hZ hZfast
      exact ih (fun j hj => hw j (List.mem_cons_of_mem _ hj)) hZ hZfast

/- Proof sketch. `S.zero_fast`: `G(X, 0, 0, z) = 0` for `‖X‖ < S.profileRadius`,
`‖z - S.stateCenter‖ < S.stateRadius` and ordinary slots in the parameter ball. At `x` in the
domain these hold for `X` the profiles (`hroom`), all `z` near `x.2` (strict state bound,
`hr`) and the ordinary slots (`hη`). So the function `y ↦ additiveBFieldValue … x (fast y) (x.2 + y last)`
vanishes on a neighbourhood of `0` intersected with `{y | fast y = 0}`. A multi-index `α` with
`α (Fin.castAdd 1 i) = 0` for all `i` differentiates only in the last coordinate; its jet at `0`
is the iterated derivative of the zero function of the last coordinate (the word consists of
`Fin.last` only; `complexProfileJet` of a function vanishing near `0` along that line: show by
induction on the word that the jet restricted to the line `{fast = 0}` is the jet of the
restriction, which is `0`). -/
/-- Taylor coefficients of the field in the state increment alone vanish on the residual
domain, because `G(X, 0, 0, z) = 0`. Source: `06-additive.tex:62–79,252–256`. -/
theorem additiveBFieldTaylor_pure_increment (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius : ℝ) (upper : Bool) (q R : ℝ)
    (hq : G.threshold < q) (hR : 4 * q < R)
    (hroom : ResidualProfileRoom S G profileRadius parameterRadius stateRadius)
    (hη : parameterRadius ≤ S.parameterRadius) (hr : stateRadius ≤ S.stateRadius)
    (x : AdditiveBPoint S)
    (hx : x ∈ additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) (hα : ∀ i, α (Fin.castAdd 1 i) = 0) :
    additiveBFieldTaylor G S upper q R x α = 0 := by
  let n : ℕ := S.left.count + S.right.count
  let profiles : ComplexSpace (S.slow.count + 1) :=
    lateralSlowProfiles G S.slow upper q R x.1
  let X : ComplexSpace S.slow.count := fun i => profiles (Fin.castAdd 1 i)
  let ηη : ComplexSpace S.ordinaryDimension :=
    fun i => x.1.2.2 (Fin.natAdd (S.slow.count + 1) i)
  have hprofiles : ‖profiles‖ < S.profileRadius :=
    lt_of_lt_of_le (hroom upper q R x hq hR hx) (min_le_left _ _)
  have hXnorm : ‖X‖ < S.profileRadius := by
    refine lt_of_le_of_lt ?_ hprofiles
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg profiles)).2 ?_
    intro i
    simpa [X] using norm_le_pi_norm profiles (Fin.castAdd 1 i)
  have hx' := hx
  simp only [additiveBParameterDomain, Set.mem_ofPred_eq] at hx'
  obtain ⟨_, _, hbox, hstate⟩ := hx'
  simp only [radialProfileBox, Set.mem_ofPred_eq] at hbox
  obtain ⟨_, hparam⟩ := hbox
  have hηηlt : ‖ηη - complexify S.parameterCenter‖ < S.parameterRadius :=
    lt_of_lt_of_le (by simpa [ηη] using hparam) hη
  have hstateS : ‖x.2 - (S.stateCenter : ℂ)‖ < S.stateRadius :=
    lt_of_lt_of_le hstate hr
  let U : Set (Fin (n + 1) → ℂ) :=
    {Y | ‖x.2 + Y (Fin.last n) - (S.stateCenter : ℂ)‖ < S.stateRadius}
  have hU : IsOpen U := by
    have hEq : U =
        (fun Y : Fin (n + 1) → ℂ => x.2 + Y (Fin.last n)) ⁻¹'
          Metric.ball (S.stateCenter : ℂ) S.stateRadius := by
      ext Y
      simp only [U, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
    rw [hEq]
    exact Metric.isOpen_ball.preimage
      (continuous_const.add (continuous_apply (Fin.last n)))
  have h0 : (0 : Fin (n + 1) → ℂ) ∈ U := by
    simpa [U, Pi.zero_apply, add_zero] using hstateS
  let g : (Fin (n + 1) → ℂ) → ℂ := fun Y =>
    additiveBFieldValue G S upper q R x
      (fun i => Y (Fin.castAdd 1 i)) (x.2 + Y (Fin.last n))
  have hg : ∀ Y, Y ∈ U → (∀ i : Fin n, Y (Fin.castAdd 1 i) = 0) → g Y = 0 := by
    intro Y hY hfast
    have hLeft : (fun i : Fin S.left.count =>
        Y (Fin.castAdd 1 (Fin.castAdd S.right.count i))) = 0 := by
      funext i
      exact hfast (Fin.castAdd S.right.count i)
    have hRight : (fun i : Fin S.right.count =>
        Y (Fin.castAdd 1 (Fin.natAdd S.left.count i))) = 0 := by
      funext i
      exact hfast (Fin.natAdd S.left.count i)
    have hz : ‖x.2 + Y (Fin.last n) - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      simpa [U] using hY
    unfold g additiveBFieldValue
    rw [hLeft, hRight]
    exact S.zero_fast X (x.2 + Y (Fin.last n)) ηη hXnorm hz hηηlt
  have hα' : ∀ i : Fin (n + 1), i ≠ Fin.last n → α i = 0 := by
    intro i hi
    obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hi
    rw [← hj]
    exact hα j
  let word : List (Fin (n + 1)) :=
    (List.finRange (n + 1)).flatMap (fun i => List.replicate (α i) i)
  have hword : ∀ i, i ∈ word → i = Fin.last n := by
    intro i hi
    rcases List.mem_flatMap.mp hi with ⟨j, _, hij⟩
    have hij' : i = j := List.eq_of_mem_replicate hij
    have hpos : α j ≠ 0 := (List.mem_replicate.mp hij).1
    have hj' : j = Fin.last n := by
      by_contra hne
      exact hpos (hα' j hne)
    exact hij'.trans hj'
  have hjet : complexProfileJet word g 0 = 0 :=
    complexProfileJet_last_zero_of_fast_slice U hU word hword g hg h0 (by intro i; simp)
  have happ (Y : Fin (n + 1) → ℂ) : Fin.append Y (0 : Fin 0 → ℂ) = Y := by
    rw [show (0 : Fin 0 → ℂ) = Fin.elim0 from Subsingleton.elim _ _, Fin.append_elim0]
    simp
  have hfun : (fun Y : Fin (n + 1) → ℂ =>
      additiveBFieldValue G S upper q R x
        (fun i => (Fin.append Y (0 : Fin 0 → ℂ)) (Fin.castAdd 1 i))
        (x.2 + (Fin.append Y (0 : Fin 0 → ℂ)) (Fin.last n))) = g := by
    funext Y
    rw [happ Y]
  unfold additiveBFieldTaylor profileTaylorCoefficient
  rw [hfun, hjet]
  simp only [zero_div]

end Hilbert16.AdditiveB
