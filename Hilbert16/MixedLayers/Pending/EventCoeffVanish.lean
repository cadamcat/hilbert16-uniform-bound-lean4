import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedEventCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Forests
/-!
# Coefficients without a fast factor vanish
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private theorem mixed_fderiv_single_eq_zero_of_vanishing {n : ℕ}
    (U : Set (ComplexSpace n)) (hU : IsOpen U) (fast : Fin n → Prop)
    (i : Fin n) (hi : ¬ fast i) (f : ComplexSpace n → ℂ)
    (hf : ∀ Y, Y ∈ U → (∀ k, fast k → Y k = 0) → f Y = 0)
    {Y : ComplexSpace n} (hY : Y ∈ U)
    (hfast : ∀ k, fast k → Y k = 0) :
    fderiv ℂ f Y (Pi.single i 1) = 0 := by
  by_cases hd : DifferentiableAt ℂ f Y
  · let v : ComplexSpace n := Pi.single i 1
    let line : ℂ → ComplexSpace n := fun s => Y + s • v
    have hlineContinuous : Continuous line := by fun_prop
    let V : Set ℂ := {s | line s ∈ U}
    have hV : IsOpen V := hU.preimage hlineContinuous
    have hV0 : (0 : ℂ) ∈ V := by
      change line 0 ∈ U
      simpa [line] using hY
    have hlineFast : ∀ s k, fast k → line s k = 0 := by
      intro s k hk
      have hki : k ≠ i := fun heq => hi (heq ▸ hk)
      simp [line, v, hfast k hk, hki]
    have hEq : EqOn (fun s => f (line s)) (fun _ : ℂ => (0 : ℂ)) V := by
      intro s hs
      exact hf (line s) hs (hlineFast s)
    have hderivZero : deriv (fun s => f (line s)) 0 = 0 := by
      rw [← derivWithin_of_isOpen hV hV0]
      rw [derivWithin_congr hEq (hEq hV0)]
      simp
    let L : ℂ →L[ℂ] ComplexSpace n := ContinuousLinearMap.toSpanSingleton ℂ v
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
        fderiv ℂ f Y (Pi.single i 1) := by
      rw [deriv, hcomp.fderiv]
      simp [L, v]
    rw [hformula] at hderivZero
    exact hderivZero
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simp

private theorem mixed_complexProfileJet_eq_zero_of_vanishing {n : ℕ}
    (U : Set (ComplexSpace n)) (hU : IsOpen U) (fast : Fin n → Prop)
    (f : ComplexSpace n → ℂ)
    (hf : ∀ Y, Y ∈ U → (∀ k, fast k → Y k = 0) → f Y = 0) :
    ∀ (w : List (Fin n)), (∀ i ∈ w, ¬ fast i) →
      ∀ Y, Y ∈ U → (∀ k, fast k → Y k = 0) →
        complexProfileJet w f Y = 0 := by
  intro w
  induction w with
  | nil =>
      intro _ Y hY hfast
      simpa [complexProfileJet] using hf Y hY hfast
  | cons i rest ih =>
      intro hw Y hY hfast
      simp only [complexProfileJet]
      apply mixed_fderiv_single_eq_zero_of_vanishing U hU fast i
        (hw i (by simp)) (complexProfileJet rest f)
      · intro Z hZ hz
        exact ih (fun k hk => hw k (by simp [hk])) Z hZ hz
      · exact hY
      · exact hfast

/- Proof sketch. Let `g Y = S.field.value (…)` be the function whose jet defines
`mixedEventCoefficient S μ j x` (variables `Y : ComplexSpace (l + r + 1)`, state
`σ + Y last` with `σ = if S.damped then 0 else x.2.2.1`). On a small ball `B` around `0`
the argument lies in the room of `S.larger_room` (for the state use `‖σ - c‖ < stateRadius/2`;
in the damped model `σ = 0 = stateCenter` by `S.damped_center`), so `g` is analytic on `B`
(`S.field.analytic` composed with a continuous affine map) and, by `S.fast_vanishing`, `g = 0`
on `V ∩ B` where `V = {Y | Y vanishes on every fast left and fast right coordinate}`.
Since `μ` is not fast, every letter of the jet word (`List.mem_flatMap`, `List.mem_replicate`:
a letter `i` needs `0 < (Fin.append μ (fun _ => j)) i`) is a non-fast coordinate or the last
one, so `Pi.single i 1 ∈ V`. By induction on the word, each jet vanishes on `V ∩ B`: at
`Y ∈ V ∩ B` with direction `v ∈ V`, `fderiv h Y v` is the derivative at `0` of `t ↦ h (Y + t v)`,
which vanishes near `0` (`Y + t v ∈ V ∩ B`), hence is `0` (`HasFDerivAt.comp`,
`HasDerivAt.deriv`, `Filter.EventuallyEq.deriv_eq`). At `Y = 0` the coefficient is `0 / … = 0`. -/
/-- Field Taylor coefficients whose profile index has no fast factor vanish. -/
theorem mixedEventCoefficient_eq_zero_of_not_fast (S : MixedSpec) {x : MixedCoefficientPoint S}
    (hx : x ∈ mixedCoefficientBox S S.profileRadius (S.stateRadius / 2) S.parameterRadius)
    (μ : MixedFastIndex S) (hμ : ¬ IsMixedFast S μ) (j : ℕ) :
    mixedEventCoefficient S μ j x = 0 := by
  rcases hx with ⟨hxL, hxR, hxState, hxParameter⟩
  let m : ℕ := S.left.count + S.right.count
  let n : ℕ := m + 1
  let index : Fin n → ℕ := Fin.append μ (fun _ : Fin 1 => j)
  let word : List (Fin n) :=
    (List.finRange n).flatMap (fun i => List.replicate (index i) i)
  let fast : Fin n → Prop := fun i =>
    (∃ k ∈ S.left.fast, i = Fin.castAdd 1 (Fin.castAdd S.right.count k)) ∨
      ∃ k ∈ S.right.fast, i = Fin.castAdd 1 (Fin.natAdd S.left.count k)
  let σ : ℂ := if S.damped then 0 else x.2.2.1
  let leftProfile : ComplexSpace n → ComplexSpace S.left.count :=
    fun y i => y (Fin.castAdd 1 (Fin.castAdd S.right.count i))
  let rightProfile : ComplexSpace n → ComplexSpace S.right.count :=
    fun y i => y (Fin.castAdd 1 (Fin.natAdd S.left.count i))
  let stateProfile : ComplexSpace n → ℂ := fun y => σ + y (Fin.last m)
  let fieldInput : ComplexSpace n → ComplexSpace
      (S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
    fun y => Fin.append (Fin.append (Fin.append (leftProfile y) (rightProfile y))
      (fun _ : Fin 1 => stateProfile y)) x.2.2.2
  let U : Set (ComplexSpace n) :=
    leftProfile ⁻¹' Metric.ball 0 S.profileRadius ∩
      (rightProfile ⁻¹' Metric.ball 0 S.profileRadius ∩
        stateProfile ⁻¹' Metric.ball (S.stateCenter : ℂ) S.stateRadius)
  let f : ComplexSpace n → ℂ := fun y => S.field.value (fieldInput y)
  have hσ : ‖σ - (S.stateCenter : ℂ)‖ < S.stateRadius := by
    by_cases hd : S.damped = true
    · have hc := S.damped_center hd
      simp [σ, hd, hc, S.stateRadius_positive]
    · have hd' : S.damped = false := Bool.eq_false_of_not_eq_true hd
      calc
        ‖σ - (S.stateCenter : ℂ)‖ = ‖x.2.2.1 - (S.stateCenter : ℂ)‖ := by
          simp [σ, hd']
        _ < S.stateRadius / 2 := hxState
        _ < S.stateRadius := by linarith [S.stateRadius_positive]
  have hleftContinuous : Continuous leftProfile := by fun_prop
  have hrightContinuous : Continuous rightProfile := by fun_prop
  have hstateContinuous : Continuous stateProfile := by fun_prop
  have hU : IsOpen U := by
    change IsOpen (leftProfile ⁻¹' Metric.ball 0 S.profileRadius ∩
      (rightProfile ⁻¹' Metric.ball 0 S.profileRadius ∩
        stateProfile ⁻¹' Metric.ball (S.stateCenter : ℂ) S.stateRadius))
    exact (Metric.isOpen_ball.preimage hleftContinuous).inter
      ((Metric.isOpen_ball.preimage hrightContinuous).inter
        (Metric.isOpen_ball.preimage hstateContinuous))
  have hzeroU : (0 : ComplexSpace n) ∈ U := by
    change leftProfile 0 ∈ Metric.ball 0 S.profileRadius ∧
      (rightProfile 0 ∈ Metric.ball 0 S.profileRadius ∧
        stateProfile 0 ∈ Metric.ball (S.stateCenter : ℂ) S.stateRadius)
    refine ⟨?_, ?_, ?_⟩
    · have hzero : leftProfile (0 : ComplexSpace n) = 0 := by
        ext i
        simp [leftProfile]
      rw [hzero]
      simpa [Metric.mem_ball, dist_eq_norm] using S.profileRadius_positive
    · have hzero : rightProfile (0 : ComplexSpace n) = 0 := by
        ext i
        simp [rightProfile]
      rw [hzero]
      simpa [Metric.mem_ball, dist_eq_norm] using S.profileRadius_positive
    · simpa [stateProfile, Metric.mem_ball, dist_eq_norm] using hσ
  have hf : ∀ y, y ∈ U → (∀ k, fast k → y k = 0) → f y = 0 := by
    intro y hy hfast
    rcases hy with ⟨hyL, hyR, hyState⟩
    have hleftNorm : ‖leftProfile y‖ < S.profileRadius := by
      simpa [Metric.mem_ball, dist_eq_norm] using hyL
    have hrightNorm : ‖rightProfile y‖ < S.profileRadius := by
      simpa [Metric.mem_ball, dist_eq_norm] using hyR
    have hstateNorm : ‖stateProfile y - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      simpa [Metric.mem_ball, dist_eq_norm] using hyState
    have hleftZero : ∀ k ∈ S.left.fast, leftProfile y k = 0 := by
      intro k hk
      exact hfast _ (Or.inl ⟨k, hk, rfl⟩)
    have hrightZero : ∀ k ∈ S.right.fast, rightProfile y k = 0 := by
      intro k hk
      exact hfast _ (Or.inr ⟨k, hk, rfl⟩)
    change S.field.value (fieldInput y) = 0
    simpa [fieldInput, leftProfile, rightProfile, stateProfile] using
      S.fast_vanishing (leftProfile y) (rightProfile y) (stateProfile y) x.2.2.2
        hleftNorm hrightNorm hstateNorm hxParameter hleftZero hrightZero
  have hword : ∀ i ∈ word, ¬ fast i := by
    intro i hi hfi
    have hpos : 0 < index i := by
      have hi' : i ∈ (List.finRange n).flatMap
          (fun k => List.replicate (index k) k) := hi
      rcases List.mem_flatMap.mp hi' with ⟨k, hk, hrep⟩
      have hmem : i ∈ List.replicate (index k) k := by simpa using hrep
      have hcount : 0 < index k := by
        by_contra hz
        have hz' : index k = 0 := by omega
        simp [hz'] at hmem
      have hki : i = k := List.eq_of_mem_replicate hmem
      rw [hki]
      exact hcount
    rcases hfi with ⟨k, hk, hki⟩ | ⟨k, hk, hki⟩
    · have hpos' : 0 < μ (Fin.castAdd S.right.count k) := by
        simpa [index, hki, Fin.append_left] using hpos
      exact hμ (Or.inl ⟨k, hk, hpos'⟩)
    · have hpos' : 0 < μ (Fin.natAdd S.left.count k) := by
        simpa [index, hki, Fin.append_left] using hpos
      exact hμ (Or.inr ⟨k, hk, hpos'⟩)
  have hjet : complexProfileJet word f (0 : ComplexSpace n) = 0 :=
    mixed_complexProfileJet_eq_zero_of_vanishing U hU fast f hf word hword
      (0 : ComplexSpace n) hzeroU (by simp)
  have hcompose : (fun y : ComplexSpace n =>
      f (Fin.append (m := n) (n := 0) y (0 : ComplexSpace 0))) = f := by
    funext y
    rw [show (0 : ComplexSpace 0) = Fin.elim0 from Subsingleton.elim _ _]
    simp [f, fieldInput, leftProfile, rightProfile, stateProfile]
  unfold mixedEventCoefficient profileTaylorCoefficient
  rw [hcompose]
  change complexProfileJet word f (0 : ComplexSpace n) /
    (∏ i : Fin n, ((index i).factorial : ℂ)) = 0
  rw [hjet]
  simp

end Hilbert16.MixedLayers
