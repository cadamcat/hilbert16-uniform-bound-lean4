import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedEventCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.MixedLayers.TreeMajorant
/-!
# Cauchy estimate for the event coefficients
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The field argument of one event, as a function of the expansion variables. -/
private def eventArgument (S : MixedSpec) (x : MixedCoefficientPoint S)
    (y : ComplexSpace (S.left.count + S.right.count + 1)) :
    ComplexSpace (S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append
    (Fin.append
      (Fin.append
        (fun i => y (Fin.castAdd 1 (Fin.castAdd S.right.count i)))
        (fun i => y (Fin.castAdd 1 (Fin.natAdd S.left.count i))))
      (fun _ : Fin 1 => (if S.damped then 0 else x.2.2.1) +
        y (Fin.last (S.left.count + S.right.count))))
    x.2.2.2

private theorem eventArgument_analyticAt (S : MixedSpec) (x : MixedCoefficientPoint S)
    (y₀ : ComplexSpace (S.left.count + S.right.count + 1)) :
    AnalyticAt ℂ (eventArgument S x) y₀ := by
  apply AnalyticAt.pi
  intro i
  let n := S.left.count + S.right.count + 1
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) k
      · have hcoord : AnalyticAt ℂ (fun y : ComplexSpace n =>
            y (Fin.castAdd 1 (Fin.castAdd S.right.count l))) y₀ :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ)
            (Fin.castAdd 1 (Fin.castAdd S.right.count l))).analyticAt y₀
        simpa [eventArgument, Fin.append_left, Fin.append_right] using hcoord
      · have hcoord : AnalyticAt ℂ (fun y : ComplexSpace n =>
            y (Fin.castAdd 1 (Fin.natAdd S.left.count l))) y₀ :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ)
            (Fin.castAdd 1 (Fin.natAdd S.left.count l))).analyticAt y₀
        simpa [eventArgument, Fin.append_left, Fin.append_right] using hcoord
    · have hcoord : AnalyticAt ℂ (fun y : ComplexSpace n =>
          (if S.damped then 0 else x.2.2.1) + y (Fin.last (S.left.count + S.right.count))) y₀ :=
        analyticAt_const.add ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ)
          (Fin.last (S.left.count + S.right.count))).analyticAt y₀)
      simpa [eventArgument, Fin.append_left, Fin.append_right] using hcoord
  · simpa [eventArgument, Fin.append_right] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ComplexSpace n => x.2.2.2 j) y₀)

/- Proof sketch. The event coefficient is the Taylor coefficient at `0` of
`y ↦ S.field.value (E(y), H(y), z₀ + y_last, η)` with `z₀ = (if S.damped then 0 else x.2.2.1)`.
On the closed polydisc with fast radii `S.profileRadius / 2` and state radius
`S.stateRadius / 2` the arguments stay in the field's room (`S.larger_room`: the fast norms are
`< S.profileRadius`; `‖z₀ + y_last - stateCenter‖ < S.stateRadius / 4 + S.stateRadius / 2`
using `S.damped_center` in the damped case and the box in the undamped one; the parameter is
within `S.parameterRadius / 4`), so the function is analytic there and bounded by
`S.field.bound` (`S.field.bounded`). The several-variable Cauchy estimate on a polydisc
(iterate the one-variable estimate `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`
coordinate by coordinate, or Cauchy's formula on the distinguished boundary) bounds the
coefficient by `bound * ∏ (2 / radius_i) ^ α_i`, which is the claimed product. -/
/-- Explicit Cauchy estimate on one event's Taylor coefficient. -/
theorem mixedEventCoefficient_norm_le (S : MixedSpec) {amplitude inputRadius parameterRadius : ℝ}
    (ha : 0 < amplitude) (ha' : 16 * amplitude < S.profileRadius)
    (hi : 0 < inputRadius) (hi' : 16 * inputRadius < S.stateRadius)
    (hp : 0 < parameterRadius) (hp' : 16 * parameterRadius < S.parameterRadius)
    (μ : MixedFastIndex S) (arity : ℕ) (x : MixedCoefficientPoint S)
    (hx : x ∈ mixedCoefficientBox S (4 * amplitude) (4 * inputRadius) (4 * parameterRadius)) :
    ‖mixedEventCoefficient S μ arity x‖ ≤
      S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree μ * (2 / S.stateRadius) ^ arity := by
  set s := S.left.count + S.right.count with hs
  have hR := S.profileRadius_positive
  have hRs := S.stateRadius_positive
  have hRp := S.parameterRadius_positive
  simp only [mixedCoefficientBox, Set.mem_ofPred_eq] at hx
  obtain ⟨_, _, hxs, hxp⟩ := hx
  let r : Fin (s + 1) → ℝ :=
    Fin.append (fun _ : Fin s => S.profileRadius / 2) (fun _ : Fin 1 => S.stateRadius / 2)
  have hr_left : ∀ i : Fin s, r (Fin.castAdd 1 i) = S.profileRadius / 2 := fun i => by
    simp [r, Fin.append_left]
  have hr_last : r (Fin.last s) = S.stateRadius / 2 := by
    have : Fin.last s = Fin.natAdd s (0 : Fin 1) := by ext; simp
    rw [this]
    simp [r, Fin.append_right]
  have hr : ∀ i, 0 < r i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [hr_left]; positivity
    · simp [r, Fin.append_right]; positivity
  let U : Set (ComplexSpace (s + 1)) := eventArgument S x ⁻¹' S.field.domain
  have hU : ∀ y : ComplexSpace (s + 1), (∀ i, ‖y i - (0 : ComplexSpace (s + 1)) i‖ ≤ r i) →
      y ∈ U := by
    intro y hy
    have hy' : ∀ i, ‖y i‖ ≤ r i := fun i => by simpa using hy i
    have hleft : ‖fun i : Fin S.left.count =>
        y (Fin.castAdd 1 (Fin.castAdd S.right.count i))‖ < S.profileRadius := by
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
        (half_lt_self hR)
      simpa [hr_left] using hy' (Fin.castAdd 1 (Fin.castAdd S.right.count i))
    have hright : ‖fun i : Fin S.right.count =>
        y (Fin.castAdd 1 (Fin.natAdd S.left.count i))‖ < S.profileRadius := by
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
        (half_lt_self hR)
      simpa [hr_left] using hy' (Fin.castAdd 1 (Fin.natAdd S.left.count i))
    have hbase : ‖(if S.damped then 0 else x.2.2.1) - (S.stateCenter : ℂ)‖ ≤
        S.stateRadius / 4 := by
      by_cases hd : S.damped
      · simp only [if_pos hd]
        rw [S.damped_center hd]
        simp
        positivity
      · simp only [if_neg hd]
        linarith
    have hstate : ‖(if S.damped then 0 else x.2.2.1) + y (Fin.last s) -
        (S.stateCenter : ℂ)‖ < S.stateRadius := by
      have heq : (if S.damped then 0 else x.2.2.1) + y (Fin.last s) - (S.stateCenter : ℂ) =
          ((if S.damped then 0 else x.2.2.1) - (S.stateCenter : ℂ)) + y (Fin.last s) := by
        abel
      rw [heq]
      have hl := hy' (Fin.last s)
      rw [hr_last] at hl
      calc
        _ ≤ ‖(if S.damped then 0 else x.2.2.1) - (S.stateCenter : ℂ)‖ + ‖y (Fin.last s)‖ :=
          norm_add_le _ _
        _ < S.stateRadius := by linarith
    have hpar : ‖x.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius := by linarith
    exact S.larger_room _ _ _ _ hleft hright hstate hpar
  have hf : AnalyticOnNhd ℂ (fun y => S.field.value (eventArgument S x y)) U :=
    S.field.analytic.comp (fun y _ => eventArgument_analyticAt S x y) (fun y hy => hy)
  have hM : ∀ y : ComplexSpace (s + 1), (∀ i, ‖y i - (0 : ComplexSpace (s + 1)) i‖ ≤ r i) →
      ‖S.field.value (eventArgument S x y)‖ ≤ S.field.bound :=
    fun y hy => S.field.bounded _ (hU y hy)
  have hmain := norm_complexProfileJet_div_factorial_le hf hr hU hM
    (Fin.append μ (fun _ : Fin 1 => arity))
  have hprod : ∏ i : Fin (s + 1), (r i)⁻¹ ^ (Fin.append μ (fun _ : Fin 1 => arity) i) =
      (2 / S.profileRadius) ^ additiveFastDegree μ * (2 / S.stateRadius) ^ arity := by
    rw [Fin.prod_univ_add]
    simp [r, Fin.append_left, Fin.append_right, Finset.prod_pow_eq_pow_sum, additiveFastDegree,
      inv_div]
    erw [Fin.append_right]
  rw [hprod, ← mul_assoc] at hmain
  have hzero0 : (0 : ComplexSpace 0) = Fin.elim0 := Subsingleton.elim _ _
  change ‖profileTaylorCoefficient (p := 0) (Fin.append μ (fun _ : Fin 1 => arity))
    (fun y => S.field.value (eventArgument S x y)) 0‖ ≤ _
  rw [profileTaylorCoefficient]
  simp only [hzero0, Fin.append_elim0]
  exact hmain

end Hilbert16.MixedLayers
