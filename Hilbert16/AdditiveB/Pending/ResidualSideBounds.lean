import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.AdditiveB.Pending.CompositionAnalytic
import Hilbert16.AdditiveB.Pending.DerivDoubledBall
import Hilbert16.AdditiveB.Pending.DriftProductAnalytic
import Hilbert16.AdditiveB.Pending.ResidualCompositionBound
import Hilbert16.AdditiveB.Pending.ResidualDomainOpen
import Hilbert16.AdditiveB.Pending.ResidualDriftBound
import Hilbert16.AdditiveB.Pending.ResidualFieldCauchy
import Hilbert16.AdditiveB.Pending.ResidualPureIncrement
import Hilbert16.AdditiveB.ResidualParts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBCompositionCoefficient
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBDriftProduct
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBFieldTaylor
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveRightCharge
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # The actual coefficients are bounded by the recursive majorant in the vertex weights -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.AdditiveA

/- Proof sketch. Write `b := residualRecursiveBound S J cauchy` with `cauchy μ` as in the
statement, `deg` the side degree, `D k` the parameter domain with state radius `radius k`,
`ω μ w := residualIndexWeight G S upper q R μ w`. Well-founded induction on `μ` (`<` on
`Fin _ → ℕ`, `Pi.wellFoundedLT`); unfold `b μ` (`WellFounded.fix_eq`; the restricted families
are `ν ↦ if ν < μ then (b ν).1 else 0` and the same for `.2`). Fix `x ∈ D (deg μ)`; note
`D (deg μ) ⊆ D (deg ν)` for `ν ≤ μ` (`deg` monotone, `radius` antitone) and `⊆ D 0 ⊆` the domain
of `C` (`radius 0 ≤ r/2`).
(0) Scales: `s := residualFastScale G S upper q R x.1.2.1`, `1 ≤ s j`, and
`∏ⱼ s j ^ ν j = ω ν x.1.2.1` (exp of sums: `additiveLeftCharge`, `additiveRightCharge`).
(1) Field: `‖additiveBFieldTaylor … x α‖ ≤ residualFieldMajorant S α` for all `α`: zero fast part by
`additiveBFieldTaylor_pure_increment` (both sides `0`), otherwise `norm_additiveBFieldTaylor_le`
(`hroom` gives the profiles, `x.2` within `r/2`, the radial box gives the parameters `< ρη ≤ S.η`).
(2) Composition: `norm_additiveBCompositionCoefficient_le` with `β := (b ·).1` and the induction
hypothesis (`t 0 = 0` from `C.transform_balanced`) gives `‖Comp_μ x‖ ≤ ω μ · F_μ`.
(3) Drift: termwise, for `ν + ν' = μ`: if `c ν' x = 0` trivial; otherwise `ν'` is balanced of
positive left charge (`C.drift_support`), hence also of positive right charge, hence `ν'` has
nonzero left and right parts and `deg ν < deg μ`; `ν ≠ 0` or the term vanishes (`t 0 ≡ 0`).
Then `‖c ν' x‖ ≤ (b ν').2 ω ν'` (induction, `ν' < μ`) and, by `norm_deriv_le_of_doubled_ball`
on the state disk of radius `(radius (deg μ - 1) - radius (deg μ)) / 2` about `x.2`, inside
`D (deg ν)` where `‖t ν‖ ≤ (b ν).1 ω ν` (`C.transform_analytic` gives differentiability in `u`),
`‖∂ᵤ t ν x‖ ≤ cauchy μ (b ν).1 ω ν`; `norm_additiveBDriftProduct_le` with `L := cauchy μ`.
(4) Balanced `μ`: `t μ = 0` (`C.transform_balanced`); `c μ x = Comp_μ x` if the left charge is
positive (`C.drift_equation`), else `0` (`C.drift_support`); this is `(b μ).2 ω μ` or `0`.
(5) Imbalanced `μ`: `c μ = 0`. Fix `z, a, u` and apply `hJ μ` to `w ↦ t μ ((z, w, a), u)` with
`f w := Comp_μ - Drift_μ` at `((z, w, a), u)` (continuous: `analyticOnNhd_additiveBCompositionCoefficient`,
`analyticOnNhd_additiveBDriftProduct`, `isOpen_additiveBParameterDomain`), `M := F_μ + cauchy μ * D_μ`
(by (2), (3) at every `w` of `G.domain`; the weight of `μ` at `w` is `ω μ w`), the equation
`C.transform_equation`, and `γ := a_last * z`: `lateralSlowProfiles … (Fin.last _) = γ / w`
(last slow weight `-1`, `G.exponential` at `w` and `z`), `θ₀ ‖γ‖ ≤ 2 θ₀ ρP q ≤ q` (`‖a_last‖ < ρP`
from the radial box, `‖z‖ < 2 q`); zero data from `C.boundary`. This gives
`‖t μ x‖ ≤ J μ * M * ω μ = (b μ).1 * ω μ`. -/
lemma radius_antitone {radius : ℕ → ℝ}
    (hrad : ∀ k, 0 < radius (k + 1) ∧ radius (k + 1) < radius k)
    {m n : ℕ} (hmn : m ≤ n) : radius n ≤ radius m := by
  induction hmn with
  | refl => rfl
  | step h ih => exact (hrad _).2.le.trans ih

lemma radius_pos {radius : ℕ → ℝ}
    (hrad : ∀ k, 0 < radius (k + 1) ∧ radius (k + 1) < radius k)
    (k : ℕ) : 0 < radius k := by
  cases k with
  | zero => exact (hrad 0).1.trans (hrad 0).2
  | succ n => exact (hrad n).1

lemma residualLeftExcess_nonneg (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) (w : ℂ) :
    0 ≤ residualLeftExcess G upper q R w := by
  dsimp [residualLeftExcess]
  split_ifs <;> [exact norm_nonneg _; rfl]

lemma residualRightExcess_nonneg (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) (w : ℂ) :
    0 ≤ residualRightExcess G upper q R w := by
  dsimp [residualRightExcess]
  split_ifs <;> [exact norm_nonneg _; rfl]

lemma one_le_residualFastScale (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (upper : Bool) (q R : ℝ) (w : ℂ) (j : Fin (S.left.count + S.right.count)) :
    1 ≤ residualFastScale G S upper q R w j := by
  dsimp [residualFastScale]
  refine Fin.addCases (fun i => ?_) (fun j => ?_) j
  · rw [Fin.append_left]
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (2 * (S.left.weight i : ℝ) * residualRightExcess G upper q R w) := by
        rw [Real.exp_le_exp]
        exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
          (residualRightExcess_nonneg G upper q R w)
  · rw [Fin.append_right]
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (2 * (S.right.weight j : ℝ) * residualLeftExcess G upper q R w) := by
        rw [Real.exp_le_exp]
        exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
          (residualLeftExcess_nonneg G upper q R w)

lemma residualFastScale_prod_pow (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (upper : Bool) (q R : ℝ) (w : ℂ) (μ : AdditiveFastIndex S) :
    ∏ j, residualFastScale G S upper q R w j ^ μ j =
      residualIndexWeight G S upper q R μ w := by
  dsimp [residualIndexWeight, residualWeight, residualFastScale]
  rw [Fin.prod_univ_add]
  have hL : (∏ i : Fin S.left.count,
        (Real.exp (2 * (S.left.weight i : ℝ) * residualRightExcess G upper q R w)) ^
          μ (Fin.castAdd S.right.count i)) =
      Real.exp (2 * (additiveLeftCharge S μ : ℝ) * residualRightExcess G upper q R w) := by
    simp_rw [← Real.exp_nat_mul]
    rw [← Real.exp_sum]
    congr 1
    dsimp [additiveLeftCharge]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hR : (∏ j : Fin S.right.count,
        (Real.exp (2 * (S.right.weight j : ℝ) * residualLeftExcess G upper q R w)) ^
          μ (Fin.natAdd S.left.count j)) =
      Real.exp (2 * (additiveRightCharge S μ : ℝ) * residualLeftExcess G upper q R w) := by
    simp_rw [← Real.exp_nat_mul]
    rw [← Real.exp_sum]
    congr 1
    dsimp [additiveRightCharge]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [Fin.append_left, Fin.append_right]
  rw [hL, hR, ← Real.exp_add]
  congr 1
  ring

lemma deg_le_of_le (side : Bool) {S : AdditiveBSpec} {ν μ : AdditiveFastIndex S} (h : ν ≤ μ) :
    (if side then ∑ i, residualLeftPart ν i else ∑ j, residualRightPart ν j) ≤
    (if side then ∑ i, residualLeftPart μ i else ∑ j, residualRightPart μ j) := by
  split_ifs with hside
  · dsimp [residualLeftPart]
    exact Finset.sum_le_sum fun i _ => h _
  · dsimp [residualRightPart]
    exact Finset.sum_le_sum fun j _ => h _

lemma additiveBParameterDomain_mono (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (ρP ρη r₁ r₂ : ℝ) (hr : r₁ ≤ r₂) (upper : Bool) (q R : ℝ) :
    additiveBParameterDomain G S ρP ρη r₁ upper q R ⊆
      additiveBParameterDomain G S ρP ρη r₂ upper q R := by
  intro x hx
  rcases hx with ⟨hz, hw, ha, hu⟩
  exact ⟨hz, hw, ha, hu.trans_le hr⟩

lemma deg_add (side : Bool) {S : AdditiveBSpec} (ν ν' : AdditiveFastIndex S) :
    (if side then ∑ i, residualLeftPart (ν + ν') i else ∑ j, residualRightPart (ν + ν') j) =
    (if side then ∑ i, residualLeftPart ν i else ∑ j, residualRightPart ν j) +
    (if side then ∑ i, residualLeftPart ν' i else ∑ j, residualRightPart ν' j) := by
  split_ifs with hside
  · dsimp [residualLeftPart]
    exact Finset.sum_add_distrib
  · dsimp [residualRightPart]
    exact Finset.sum_add_distrib

lemma one_le_deg_of_balanced_charge (side : Bool) (S : AdditiveBSpec) (ν : AdditiveFastIndex S)
    (hL : 0 < additiveLeftCharge S ν) (hbal : additiveImbalance S ν = 0) :
    1 ≤ if side then ∑ i, residualLeftPart ν i else ∑ j, residualRightPart ν j := by
  split_ifs with hside
  · by_contra! h0
    have hz : (∑ i, residualLeftPart ν i) = 0 := by omega
    have hzero : ∀ i, residualLeftPart ν i = 0 := by
      intro i
      have := Finset.single_le_sum (f := residualLeftPart ν) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hch : additiveLeftCharge S ν = 0 := by
      dsimp [additiveLeftCharge, residualLeftPart] at *
      have : (fun i => S.left.weight i * ν (Fin.castAdd S.right.count i)) = fun _ => 0 := by
        ext i; rw [hzero i, mul_zero]
      rw [this, Finset.sum_const_zero]
    omega
  · by_contra! h0
    have hz : (∑ j, residualRightPart ν j) = 0 := by omega
    have hzero : ∀ j, residualRightPart ν j = 0 := by
      intro j
      have := Finset.single_le_sum (f := residualRightPart ν) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    have hchR : additiveRightCharge S ν = 0 := by
      dsimp [additiveRightCharge, residualRightPart] at *
      have : (fun j => S.right.weight j * ν (Fin.natAdd S.left.count j)) = fun _ => 0 := by
        ext j; rw [hzero j, mul_zero]
      rw [this, Finset.sum_const_zero]
    have himb : additiveImbalance S ν = - (additiveLeftCharge S ν : ℤ) := by
      dsimp [additiveImbalance]
      rw [hchR, Nat.cast_zero, zero_sub]
    have : (additiveLeftCharge S ν : ℤ) = 0 := by linarith [hbal, himb]
    omega

lemma additiveSlowWeight_last (S : SlowProfileList) :
    additiveSlowWeight S (Fin.last S.count) = -1 := by
  have hlast : Fin.last S.count = Fin.natAdd S.count (0 : Fin 1) := Fin.ext (by simp)
  dsimp [additiveSlowWeight]
  rw [hlast, Fin.append_right]

lemma lateralSlowProfiles_last (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R)
    (z w : ℂ) (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    (hz : z ∈ G.innerRoom upper q R) (hw : w ∈ G.domain upper q R) :
    lateralSlowProfiles G S.slow upper q R (z, w, a) (Fin.last S.slow.count) =
      (a (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) * z) / w := by
  dsimp [lateralSlowProfiles]
  have hw_exp : Complex.exp (G.logarithm upper q R w) = w :=
    G.exponential upper q R w hq hR hw
  have hz_domain : z ∈ G.domain upper q R := Or.inl (Or.inl hz.1)
  have hz_exp : Complex.exp (G.logarithm upper q R z) = z :=
    G.exponential upper q R z hq hR hz_domain
  have hweight : additiveSlowWeight S.slow (Fin.last S.slow.count) = -1 :=
    additiveSlowWeight_last S.slow
  have hnot : ¬ (0 < additiveSlowWeight S.slow (Fin.last S.slow.count)) := by
    rw [hweight]; norm_num
  rw [if_neg hnot, hweight]
  push_cast
  have : (-1 : ℂ) * (G.logarithm upper q R w - G.logarithm upper q R z) =
      G.logarithm upper q R z - G.logarithm upper q R w := by ring
  rw [this, Complex.exp_sub, hz_exp, hw_exp]
  ring

lemma transformCoefficient_slice_analytic (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (ρP ρη r : ℝ) (C : ResidualCoefficients S G ρP ρη r)
    (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R)
    (μ : AdditiveFastIndex S)
    (z : ℂ) (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (u : ℂ) :
    AnalyticOnNhd ℂ (fun w => C.transformCoefficient upper q R μ ((z, w, a), u))
      {w | ((z, w, a), u) ∈ additiveBParameterDomain G S ρP ρη r upper q R} := by
  intro w hw
  have hC : AnalyticAt ℂ (C.transformCoefficient upper q R μ) ((z, w, a), u) :=
    C.transform_analytic upper q R μ hq hR ((z, w, a), u) hw
  have hΦ : AnalyticAt ℂ (fun w : ℂ => (((z, w, a) : ℂ × ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)), u)) w := by
    refine ((analyticAt_const.prod (analyticAt_id.prod analyticAt_const)).prod analyticAt_const)
  exact AnalyticAt.comp_of_eq hC hΦ rfl

lemma residual_forcing_continuousOn (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (ρP ρη : ℝ) (C : ResidualCoefficients S G ρP ρη (S.stateRadius / 2))
    (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R)
    (μ : AdditiveFastIndex S) (Δ : ℤ) (κ : ℝ) (γ : ℂ)
    (z : ℂ) (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (u : ℂ)
    (hz : z ∈ G.innerRoom upper q R)
    (ha : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) ρP ρη R)
    (hu : ‖u - (S.stateCenter : ℂ)‖ < S.stateRadius / 2)
    (t f : ℂ → ℂ)
    (ht : t = fun w => C.transformCoefficient upper q R μ ((z, w, a), u))
    (hderiv : ∀ w ∈ G.domain upper q R,
      HasDerivAt t (f w - ((Δ : ℂ) * (1 + γ / w) + (κ : ℂ) / w) * t w) w) :
    ContinuousOn f (G.domain upper q R) := by
  let U := {w : ℂ | ((z, w, a), u) ∈
    additiveBParameterDomain G S ρP ρη (S.stateRadius / 2) upper q R}
  have hU_open : IsOpen U := by
    have hopen := isOpen_additiveBParameterDomain G S ρP ρη (S.stateRadius / 2) upper q R
    have hcont : Continuous (fun w : ℂ =>
        (((z, w, a) : ℂ × ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)), u)) := by
      exact ((continuous_const.prodMk (continuous_id.prodMk continuous_const)).prodMk continuous_const)
    exact hopen.preimage hcont
  have hsub : G.domain upper q R ⊆ U := by
    intro w hw
    exact ⟨hz, hw, ha, hu⟩
  have ht_an : AnalyticOnNhd ℂ t U := by
    rw [ht]
    exact transformCoefficient_slice_analytic S G ρP ρη (S.stateRadius / 2) C upper q R hq hR μ z a u
  have hdt_an : AnalyticOnNhd ℂ (deriv t) U := ht_an.deriv_of_isOpen hU_open
  have hdt_cont : ContinuousOn (deriv t) (G.domain upper q R) :=
    hdt_an.continuousOn.mono hsub
  have ht_cont : ContinuousOn t (G.domain upper q R) :=
    ht_an.continuousOn.mono hsub
  have hinv_cont : ContinuousOn (fun w : ℂ => w⁻¹) (G.domain upper q R) := by
    apply continuousOn_inv₀.mono
    intro w hw hw0
    have := G.exponential upper q R w hq hR hw
    rw [hw0] at this
    exact Complex.exp_ne_zero _ this
  have hdiv_cont : ContinuousOn (fun w : ℂ => (Δ : ℂ) * (1 + γ / w) + (κ : ℂ) / w) (G.domain upper q R) := by
    have h1 : ContinuousOn (fun w : ℂ => 1 + γ * w⁻¹) (G.domain upper q R) :=
      continuousOn_const.add (continuousOn_const.mul hinv_cont)
    have h2 : ContinuousOn (fun w : ℂ => (κ : ℂ) * w⁻¹) (G.domain upper q R) :=
      continuousOn_const.mul hinv_cont
    have h3 : (fun w : ℂ => (Δ : ℂ) * (1 + γ / w) + (κ : ℂ) / w) =
        (fun w : ℂ => (Δ : ℂ) * (1 + γ * w⁻¹) + (κ : ℂ) * w⁻¹) := by
      ext w
      simp only [div_eq_mul_inv]
    rw [h3]
    exact (continuousOn_const.mul h1).add h2
  have hrhs_cont : ContinuousOn (fun w => deriv t w +
      ((Δ : ℂ) * (1 + γ / w) + (κ : ℂ) / w) * t w) (G.domain upper q R) :=
    hdt_cont.add (hdiv_cont.mul ht_cont)
  refine hrhs_cont.congr fun w hw => by
    have hd := (hderiv w hw).deriv
    dsimp only
    rw [hd]
    ring

/-- Along one side (`side = true`: rows, the state radius shrinking with the left degree;
`false`: columns, with the right degree), every actual transformation and drift coefficient is
bounded on its reserved state disk by the recursive majorant times its vertex weight, with the
kernel constants `J` and the state-derivative loss `cauchy` of the drift products.
Source: `06-additive.tex:333–347,357–430`. -/
theorem residual_side_bounds (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (hG : StandardGeometry G) (θ₀ : ℝ) (hθ₀ : θ₀ ≤ G.threshold) (ρP ρη : ℝ) (hρP : 0 < ρP)
    (hγ : 2 * θ₀ * ρP ≤ 1) (hρη : 0 < ρη) (hρηS : ρη ≤ S.parameterRadius)
    (hroom : ResidualProfileRoom S G ρP ρη (S.stateRadius / 2))
    (C : ResidualCoefficients S G ρP ρη (S.stateRadius / 2))
    (J : AdditiveFastIndex S → ℝ) (hJ0 : ∀ μ, 0 ≤ J μ)
    (hJ : ∀ μ, additiveImbalance S μ ≠ 0 → ResidualKernelBound G θ₀ (additiveImbalance S μ)
      (additiveFastPower S μ : ℝ) (2 * (additiveRightCharge S μ : ℝ))
      (2 * (additiveLeftCharge S μ : ℝ)) (J μ))
    (side : Bool) (radius : ℕ → ℝ) (hrad0 : radius 0 ≤ S.stateRadius / 2)
    (hrad : ∀ k, 0 < radius (k + 1) ∧ radius (k + 1) < radius k) :
    let deg : AdditiveFastIndex S → ℕ := fun μ =>
      if side then ∑ i, residualLeftPart μ i else ∑ j, residualRightPart μ j
    let b := residualRecursiveBound S J
      (fun μ => 2 * (radius (deg μ - 1) - radius (deg μ))⁻¹)
    ∀ (upper : Bool) (q R : ℝ) (μ : AdditiveFastIndex S) (x : AdditiveBPoint S),
      G.threshold < q → 4 * q < R →
      x ∈ additiveBParameterDomain G S ρP ρη (radius (deg μ)) upper q R →
      ‖C.transformCoefficient upper q R μ x‖ ≤
          (b μ).1 * residualIndexWeight G S upper q R μ x.1.2.1 ∧
        ‖C.driftCoefficient upper q R μ x‖ ≤
          (b μ).2 * residualIndexWeight G S upper q R μ x.1.2.1 := by
  intro deg b
  have hrec : ∀ (μ : AdditiveFastIndex S) (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S),
      G.threshold < q → 4 * q < R →
      x ∈ additiveBParameterDomain G S ρP ρη (radius (deg μ)) upper q R →
      ‖C.transformCoefficient upper q R μ x‖ ≤
          (b μ).1 * residualIndexWeight G S upper q R μ x.1.2.1 ∧
        ‖C.driftCoefficient upper q R μ x‖ ≤
          (b μ).2 * residualIndexWeight G S upper q R μ x.1.2.1 := by
    intro μ'
    refine (wellFounded_lt (α := AdditiveFastIndex S)).induction (C := fun μ =>
      ∀ (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S),
        G.threshold < q → 4 * q < R →
        x ∈ additiveBParameterDomain G S ρP ρη (radius (deg μ)) upper q R →
        ‖C.transformCoefficient upper q R μ x‖ ≤
            (b μ).1 * residualIndexWeight G S upper q R μ x.1.2.1 ∧
          ‖C.driftCoefficient upper q R μ x‖ ≤
            (b μ).2 * residualIndexWeight G S upper q R μ x.1.2.1) μ' ?_
    intro μ ih
    intro upper q R x hq hR hx
    classical
    have hb : b μ =
      (if additiveImbalance S μ ≠ 0 then
          J μ * (residualCompositionMajorant S (fun ν => if ν < μ then (b ν).1 else 0) μ +
            2 * (radius (deg μ - 1) - radius (deg μ))⁻¹ *
              residualDriftMajorant S (fun ν => if ν < μ then (b ν).1 else 0)
                (fun ν => if ν < μ then (b ν).2 else 0) μ)
        else 0,
       if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
          residualCompositionMajorant S (fun ν => if ν < μ then (b ν).1 else 0) μ else 0) := by
      change (wellFounded_lt (α := AdditiveFastIndex S)).fix _ μ = _
      rw [WellFounded.fix_eq]
      rfl
    have hrad_le_half : radius (deg μ) ≤ S.stateRadius / 2 :=
      (radius_antitone hrad (Nat.zero_le (deg μ))).trans hrad0
    have hy_sub : additiveBParameterDomain G S ρP ρη (radius (deg μ)) upper q R ⊆
        additiveBParameterDomain G S ρP ρη (S.stateRadius / 2) upper q R :=
      additiveBParameterDomain_mono G S ρP ρη (radius (deg μ)) (S.stateRadius / 2) hrad_le_half upper q R
    have hfield (y : AdditiveBPoint S)
        (hy : y ∈ additiveBParameterDomain G S ρP ρη (radius (deg μ)) upper q R)
        (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
        ‖additiveBFieldTaylor G S upper q R y α‖ ≤ residualFieldMajorant S α := by
      by_cases hα : ∃ i : Fin (S.left.count + S.right.count), α (Fin.castAdd 1 i) ≠ 0
      · have hy2 := hy_sub hy
        have hprof := (hroom upper q R y hq hR hy2).trans_le (min_le_left _ _)
        have hu : ‖y.2 - (S.stateCenter : ℂ)‖ < S.stateRadius / 2 := hy2.2.2.2
        have hη : ‖(fun i => y.1.2.2 (Fin.natAdd (S.slow.count + 1) i)) -
            complexify S.parameterCenter‖ < S.parameterRadius :=
          hy.2.2.1.2.trans_le hρηS
        exact norm_additiveBFieldTaylor_le G S upper q R y hprof hu hη α hα
      · push_neg at hα
        have hzero : residualFieldMajorant S α = 0 := by
          dsimp [residualFieldMajorant]
          rw [if_pos hα]
        rw [hzero]
        have hpure := additiveBFieldTaylor_pure_increment S G ρP ρη (S.stateRadius / 2) upper q R hq hR
          hroom hρηS (by linarith [S.stateRadius_positive]) y (hy_sub hy) α hα
        rw [hpure, norm_zero]
    let β : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then (b ν).1 else 0
    let βc : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then (b ν).2 else 0
    have hcomp (y : AdditiveBPoint S)
        (hy : y ∈ additiveBParameterDomain G S ρP ρη (radius (deg μ)) upper q R) :
        ‖additiveBCompositionCoefficient G S upper q R (C.transformCoefficient upper q R) μ y‖ ≤
          residualIndexWeight G S upper q R μ y.1.2.1 * residualCompositionMajorant S β μ := by
      have hs : ∀ j, 1 ≤ residualFastScale G S upper q R y.1.2.1 j :=
        fun j => one_le_residualFastScale G S upper q R y.1.2.1 j
      have hβ_nonneg : ∀ ν, 0 ≤ β ν := by
        intro ν
        dsimp [β]
        split_ifs with hν
        · have hyν : y ∈ additiveBParameterDomain G S ρP ρη (radius (deg ν)) upper q R := by
            have hdeg_le : deg ν ≤ deg μ := deg_le_of_le side hν.le
            have hrad_mono := radius_antitone hrad hdeg_le
            exact additiveBParameterDomain_mono G S ρP ρη (radius (deg μ)) (radius (deg ν)) hrad_mono upper q R hy
          have hih := (ih ν hν upper q R y hq hR hyν).1
          have hwpos : 0 < residualIndexWeight G S upper q R ν y.1.2.1 := by
            dsimp [residualIndexWeight, residualWeight]; positivity
          nlinarith [norm_nonneg (C.transformCoefficient upper q R ν y)]
        · rfl
      have ht0 : C.transformCoefficient upper q R 0 y = 0 := by
        apply C.transform_balanced upper q R 0 y
        dsimp [additiveImbalance, additiveRightCharge, additiveLeftCharge]
        simp
      have ht : ∀ ν, ν < μ → ‖C.transformCoefficient upper q R ν y‖ ≤ β ν * ∏ j, residualFastScale G S upper q R y.1.2.1 j ^ ν j := by
        intro ν hν
        dsimp [β]
        rw [if_pos hν, residualFastScale_prod_pow]
        have hdeg_le : deg ν ≤ deg μ := deg_le_of_le side hν.le
        have hrad_mono := radius_antitone hrad hdeg_le
        have hyν := additiveBParameterDomain_mono G S ρP ρη (radius (deg μ)) (radius (deg ν)) hrad_mono upper q R hy
        exact (ih ν hν upper q R y hq hR hyν).1
      have hbound := norm_additiveBCompositionCoefficient_le G S upper q R
        (C.transformCoefficient upper q R) μ y (residualFastScale G S upper q R y.1.2.1)
        hs β hβ_nonneg (hfield y hy) ht0 ht
      rw [residualFastScale_prod_pow] at hbound
      have hβ_eq : (fun ν => if ν < μ then β ν else 0) = β := by
        ext ν
        dsimp [β]
        split_ifs <;> rfl
      rw [hβ_eq] at hbound
      linarith
    let cauchy := 2 * (radius (deg μ - 1) - radius (deg μ))⁻¹
    have hdrift (y : AdditiveBPoint S)
        (hy : y ∈ additiveBParameterDomain G S ρP ρη (radius (deg μ)) upper q R) :
        ‖additiveBDriftProduct S (C.transformCoefficient upper q R) (C.driftCoefficient upper q R) μ y‖ ≤
          residualIndexWeight G S upper q R μ y.1.2.1 * (cauchy * residualDriftMajorant S β βc μ) := by
      have hβ_nonneg : ∀ ν, 0 ≤ β ν := by
        intro ν
        dsimp [β]
        split_ifs with hν
        · have hyν : y ∈ additiveBParameterDomain G S ρP ρη (radius (deg ν)) upper q R := by
            have hdeg_le : deg ν ≤ deg μ := deg_le_of_le side hν.le
            have hrad_mono := radius_antitone hrad hdeg_le
            exact additiveBParameterDomain_mono G S ρP ρη (radius (deg μ)) (radius (deg ν)) hrad_mono upper q R hy
          have hih := (ih ν hν upper q R y hq hR hyν).1
          have hwpos : 0 < residualIndexWeight G S upper q R ν y.1.2.1 := by
            dsimp [residualIndexWeight, residualWeight]; positivity
          nlinarith [norm_nonneg (C.transformCoefficient upper q R ν y)]
        · rfl
      have hβc_nonneg : ∀ ν, 0 ≤ βc ν := by
        intro ν
        dsimp [βc]
        split_ifs with hν
        · have hyν : y ∈ additiveBParameterDomain G S ρP ρη (radius (deg ν)) upper q R := by
            have hdeg_le : deg ν ≤ deg μ := deg_le_of_le side hν.le
            have hrad_mono := radius_antitone hrad hdeg_le
            exact additiveBParameterDomain_mono G S ρP ρη (radius (deg μ)) (radius (deg ν)) hrad_mono upper q R hy
          have hih := (ih ν hν upper q R y hq hR hyν).2
          have hwpos : 0 < residualIndexWeight G S upper q R ν y.1.2.1 := by
            dsimp [residualIndexWeight, residualWeight]; positivity
          nlinarith [norm_nonneg (C.driftCoefficient upper q R ν y)]
        · rfl
      have hs : ∀ j, 0 ≤ residualFastScale G S upper q R y.1.2.1 j :=
        fun j => (one_le_residualFastScale G S upper q R y.1.2.1 j).trans' zero_le_one
      have hL_nonneg : 0 ≤ cauchy := by
        dsimp [cauchy]
        refine mul_nonneg (by norm_num) ?_
        by_cases hdeg : 1 ≤ deg μ
        · have hlt := (hrad (deg μ - 1)).2
          have : deg μ - 1 + 1 = deg μ := Nat.sub_add_cancel hdeg
          rw [this] at hlt
          exact inv_nonneg.mpr (by linarith)
        · interval_cases deg μ
          simp
      have hprod : ∀ ν ν', ν + ν' = μ →
          ‖deriv (fun u => C.transformCoefficient upper q R ν (y.1, u)) y.2‖ * ‖C.driftCoefficient upper q R ν' y‖ ≤
            cauchy * (β ν * βc ν') * ∏ j, residualFastScale G S upper q R y.1.2.1 j ^ μ j := by
        intro ν ν' hsum
        by_cases hc0 : C.driftCoefficient upper q R ν' y = 0
        · rw [hc0, norm_zero, mul_zero]
          refine mul_nonneg (mul_nonneg hL_nonneg (mul_nonneg (hβ_nonneg ν) (hβc_nonneg ν'))) ?_
          refine Finset.prod_nonneg fun j _ => pow_nonneg (hs j) _
        · have hbal_supp : ¬ (additiveLeftCharge S ν' = 0 ∨ additiveImbalance S ν' ≠ 0) := by
            intro hsup
            exact hc0 (C.drift_support upper q R ν' y hsup)
          push_neg at hbal_supp
          rcases hbal_supp with ⟨hLpos, hbal0⟩
          have hL_pos' : 0 < additiveLeftCharge S ν' := Nat.pos_of_ne_zero hLpos
          have hdeg_ν' : 1 ≤ deg ν' := one_le_deg_of_balanced_charge side S ν' hL_pos' hbal0
          have hdeg_sum : deg μ = deg ν + deg ν' := by
            have hd := deg_add side ν ν'
            change deg (ν + ν') = deg ν + deg ν' at hd
            rw [hsum] at hd
            exact hd
          have hdeg_μ : 1 ≤ deg μ := by omega
          have hdeg_ν : deg ν ≤ deg μ - 1 := by omega
          by_cases hν0 : ν = 0
          · have ht0 : (fun u => C.transformCoefficient upper q R ν (y.1, u)) = fun _ => 0 := by
              ext u
              rw [hν0]
              apply C.transform_balanced upper q R 0
              dsimp [additiveImbalance, additiveRightCharge, additiveLeftCharge]; simp
            have hderiv0 : deriv (fun u => C.transformCoefficient upper q R ν (y.1, u)) y.2 = 0 := by
              rw [ht0, deriv_const]
            rw [hderiv0, norm_zero, zero_mul]
            refine mul_nonneg (mul_nonneg hL_nonneg (mul_nonneg (hβ_nonneg ν) (hβc_nonneg ν'))) ?_
            refine Finset.prod_nonneg fun j _ => pow_nonneg (hs j) _
          · have hle_ν' : ν' ≤ μ := fun i => by rw [← hsum, Pi.add_apply]; exact Nat.le_add_left _ _
            have hne_ν' : ν' ≠ μ := by
              intro heq
              apply hν0
              ext i
              have h1 : (ν + ν') i = μ i := by rw [hsum]
              rw [Pi.add_apply, heq] at h1
              have : ν i + μ i = 0 + μ i := by rw [h1, zero_add]
              exact Nat.add_right_cancel this
            have hν'_lt : ν' < μ := lt_of_le_of_ne hle_ν' hne_ν'
            have hβc_ν' : βc ν' = (b ν').2 := by
              dsimp [βc]; rw [if_pos hν'_lt]
            have hdeg_ν'_le : deg ν' ≤ deg μ := by omega
            have hyν' : y ∈ additiveBParameterDomain G S ρP ρη (radius (deg ν')) upper q R :=
              additiveBParameterDomain_mono G S ρP ρη (radius (deg μ)) (radius (deg ν'))
                (radius_antitone hrad hdeg_ν'_le) upper q R hy
            have hc_bound := (ih ν' hν'_lt upper q R y hq hR hyν').2
            have hle_ν : ν ≤ μ := fun i => by rw [← hsum, Pi.add_apply]; exact Nat.le_add_right _ _
            have hne_ν : ν ≠ μ := by
              intro heq
              have hzero : ν' = 0 := by
                ext i
                have h1 : (ν + ν') i = μ i := by rw [hsum]
                rw [Pi.add_apply, heq] at h1
                have : μ i + ν' i = μ i + 0 := by rw [h1, add_zero]
                exact Nat.add_left_cancel this
              have : deg ν' = 0 := by
                dsimp [deg]
                split_ifs <;> simp [hzero, residualLeftPart, residualRightPart]
              omega
            have hν_lt : ν < μ := lt_of_le_of_ne hle_ν hne_ν
            have hβ_ν : β ν = (b ν).1 := by
              dsimp [β]; rw [if_pos hν_lt]
            have hrad_step : radius (deg μ) < radius (deg μ - 1) := by
              have hlt := (hrad (deg μ - 1)).2
              have : deg μ - 1 + 1 = deg μ := Nat.sub_add_cancel hdeg_μ
              rwa [this] at hlt
            let rball := (radius (deg μ - 1) - radius (deg μ)) / 2
            have hrball_pos : 0 < rball := by dsimp [rball]; linarith
            have h2rball : 2 * rball = radius (deg μ - 1) - radius (deg μ) := by
              dsimp [rball]; ring
            have hball_sub : ∀ u ∈ Metric.ball y.2 (2 * rball),
                ((y.1, u) : AdditiveBPoint S) ∈ additiveBParameterDomain G S ρP ρη (radius (deg ν)) upper q R := by
              intro u hu
              rw [Metric.mem_ball] at hu
              have hu_dist : ‖u - (S.stateCenter : ℂ)‖ < radius (deg ν) := by
                have hdist : ‖u - y.2‖ < 2 * rball := by
                  rw [← dist_eq_norm]
                  exact hu
                calc ‖u - (S.stateCenter : ℂ)‖ ≤ ‖u - y.2‖ + ‖y.2 - (S.stateCenter : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
                  _ < 2 * rball + radius (deg μ) := add_lt_add_of_lt_of_le hdist hy.2.2.2.le
                  _ = radius (deg μ - 1) := by rw [h2rball]; ring
                  _ ≤ radius (deg ν) := radius_antitone hrad hdeg_ν
              exact ⟨hy.1, hy.2.1, hy.2.2.1, hu_dist⟩
            have hB_bound : ∀ u ∈ Metric.ball y.2 (2 * rball),
                ‖C.transformCoefficient upper q R ν (y.1, u)‖ ≤ (b ν).1 * residualIndexWeight G S upper q R ν y.1.2.1 := by
              intro u hu
              have := (ih ν hν_lt upper q R (y.1, u) hq hR (hball_sub u hu)).1
              exact this
            have hdiff : DifferentiableOn ℂ (fun u => C.transformCoefficient upper q R ν (y.1, u)) (Metric.ball y.2 (2 * rball)) := by
              intro u hu
              have hrad_ν_le : radius (deg ν) ≤ S.stateRadius / 2 :=
                (radius_antitone hrad (Nat.zero_le _)).trans hrad0
              have hmem_half := additiveBParameterDomain_mono G S ρP ρη (radius (deg ν))
                (S.stateRadius / 2) hrad_ν_le upper q R (hball_sub u hu)
              have han := C.transform_analytic upper q R ν hq hR (y.1, u) hmem_half
              have hslice : AnalyticAt ℂ (fun u' : ℂ => ((y.1, u') : AdditiveBPoint S)) u := by
                refine (analyticAt_const.prod analyticAt_id)
              exact (han.comp hslice).differentiableAt.differentiableWithinAt
            have hcenter : y.2 ∈ Metric.ball y.2 rball := by
              rw [Metric.mem_ball, dist_self]
              exact hrball_pos
            have hderiv_ball := norm_deriv_le_of_doubled_ball hrball_pos hdiff hB_bound hcenter
            have hrball_inv : rball⁻¹ = cauchy := by
              dsimp [cauchy, rball]
              rw [inv_div, div_eq_mul_inv]
            have hinv_rball : ((b ν).1 * residualIndexWeight G S upper q R ν y.1.2.1) / rball =
                cauchy * (b ν).1 * residualIndexWeight G S upper q R ν y.1.2.1 := by
              rw [div_eq_mul_inv, hrball_inv]
              ring
            rw [hinv_rball] at hderiv_ball
            have hmul_bounds := mul_le_mul hderiv_ball hc_bound (norm_nonneg _) ?_
            · calc ‖deriv (fun u => C.transformCoefficient upper q R ν (y.1, u)) y.2‖ * ‖C.driftCoefficient upper q R ν' y‖
                _ ≤ (cauchy * (b ν).1 * residualIndexWeight G S upper q R ν y.1.2.1) *
                    ((b ν').2 * residualIndexWeight G S upper q R ν' y.1.2.1) := hmul_bounds
                _ = cauchy * ((b ν).1 * (b ν').2) * (residualIndexWeight G S upper q R ν y.1.2.1 * residualIndexWeight G S upper q R ν' y.1.2.1) := by ring
                _ = cauchy * (β ν * βc ν') * ∏ j, residualFastScale G S upper q R y.1.2.1 j ^ μ j := by
                  rw [hβ_ν, hβc_ν', ← residualFastScale_prod_pow, ← residualFastScale_prod_pow, ← Finset.prod_mul_distrib]
                  have hpow : (fun j => residualFastScale G S upper q R y.1.2.1 j ^ ν j * residualFastScale G S upper q R y.1.2.1 j ^ ν' j) =
                      (fun j => residualFastScale G S upper q R y.1.2.1 j ^ μ j) := by
                    ext j
                    rw [← pow_add]
                    congr 1
                    have : (ν + ν') j = μ j := by rw [hsum]
                    exact this
                  rw [hpow]
            · refine mul_nonneg (mul_nonneg hL_nonneg ?_) ?_
              · rw [← hβ_ν]; exact hβ_nonneg ν
              · dsimp [residualIndexWeight, residualWeight]
                exact (Real.exp_pos _).le
      have hdrift_res := norm_additiveBDriftProduct_le S (C.transformCoefficient upper q R)
        (C.driftCoefficient upper q R) μ y (residualFastScale G S upper q R y.1.2.1) hs β βc cauchy hL_nonneg hprod
      rw [residualFastScale_prod_pow] at hdrift_res
      calc ‖additiveBDriftProduct S (C.transformCoefficient upper q R) (C.driftCoefficient upper q R) μ y‖
        _ ≤ residualIndexWeight G S upper q R μ y.1.2.1 * (cauchy * residualDriftMajorant S β βc μ) := hdrift_res
    by_cases hbal : additiveImbalance S μ = 0
    · have ht_zero : C.transformCoefficient upper q R μ x = 0 :=
        C.transform_balanced upper q R μ x hbal
      have hb1 : (b μ).1 = 0 := by
        rw [hb]
        dsimp
        exact if_neg (fun h => h hbal)
      have ht_bound : ‖C.transformCoefficient upper q R μ x‖ ≤
          (b μ).1 * residualIndexWeight G S upper q R μ x.1.2.1 := by
        rw [ht_zero, hb1, norm_zero, zero_mul]
      have hd_bound : ‖C.driftCoefficient upper q R μ x‖ ≤
          (b μ).2 * residualIndexWeight G S upper q R μ x.1.2.1 := by
        by_cases hL : 0 < additiveLeftCharge S μ
        · have hb2 : (b μ).2 = residualCompositionMajorant S β μ := by
            rw [hb]
            dsimp
            exact if_pos ⟨hbal, hL⟩
          have hdeq := C.drift_equation upper q R μ x hq hR (hy_sub hx)
          rw [if_pos hbal] at hdeq
          rw [hdeq, hb2, mul_comm]
          exact hcomp x hx
        · have hL0 : additiveLeftCharge S μ = 0 := by omega
          have hd_zero : C.driftCoefficient upper q R μ x = 0 :=
            C.drift_support upper q R μ x (Or.inl hL0)
          have hb2 : (b μ).2 = 0 := by
            rw [hb]
            dsimp
            exact if_neg (fun h => hL h.2)
          rw [hd_zero, hb2, norm_zero, zero_mul]
      exact ⟨ht_bound, hd_bound⟩
    · have hμ : additiveImbalance S μ ≠ 0 := hbal
      let Δ := additiveImbalance S μ
      let κ : ℝ := (additiveFastPower S μ : ℝ)
      let lamL : ℝ := 2 * (additiveRightCharge S μ : ℝ)
      let lamR : ℝ := 2 * (additiveLeftCharge S μ : ℝ)
      let γ := x.1.2.2 (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) * x.1.1
      let t : ℂ → ℂ := fun w => C.transformCoefficient upper q R μ ((x.1.1, w, x.1.2.2), x.2)
      let f : ℂ → ℂ := fun w =>
        additiveBCompositionCoefficient G S upper q R (C.transformCoefficient upper q R) μ
          ((x.1.1, w, x.1.2.2), x.2) -
        additiveBDriftProduct S (C.transformCoefficient upper q R) (C.driftCoefficient upper q R) μ
          ((x.1.1, w, x.1.2.2), x.2)
      let M := residualCompositionMajorant S β μ + cauchy * residualDriftMajorant S β βc μ
      have ha_norm : ‖x.1.2.2 (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))‖ ≤ ρP := by
        let F := fun i : Fin (S.slow.count + 1) => x.1.2.2 (Fin.castAdd S.ordinaryDimension i) *
          (if 0 < additiveSlowWeight S.slow i then (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)
        have hle := norm_le_pi_norm F (Fin.last S.slow.count)
        dsimp [F] at hle
        have hnot : ¬ (0 < additiveSlowWeight S.slow (Fin.last S.slow.count)) := by
          rw [additiveSlowWeight_last]; norm_num
        rw [if_neg hnot, mul_one] at hle
        exact hle.trans hx.2.2.1.1.le
      have hq_nonneg : 0 ≤ q := by linarith [G.threshold_large, hq]
      have hγ_le : ‖γ‖ ≤ 2 * ρP * q := by
        dsimp [γ]
        rw [norm_mul]
        calc ‖x.1.2.2 (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))‖ * ‖x.1.1‖
          _ ≤ ρP * (2 * q) := mul_le_mul ha_norm hx.1.2.2.le (norm_nonneg _) hρP.le
          _ = 2 * ρP * q := by ring
      have hθγ : θ₀ * ‖γ‖ ≤ q := by
        by_cases hθ : 0 ≤ θ₀
        · calc θ₀ * ‖γ‖ ≤ θ₀ * (2 * ρP * q) := mul_le_mul_of_nonneg_left hγ_le hθ
            _ = (2 * θ₀ * ρP) * q := by ring
            _ ≤ 1 * q := mul_le_mul_of_nonneg_right hγ hq_nonneg
            _ = q := one_mul q
        · have hθ_neg : θ₀ < 0 := not_le.mp hθ
          calc θ₀ * ‖γ‖ ≤ 0 := by nlinarith [norm_nonneg γ]
            _ ≤ q := hq_nonneg
      have hderiv : ∀ w ∈ G.domain upper q R,
          HasDerivAt t (f w - ((Δ : ℂ) * (1 + γ / w) + (κ : ℂ) / w) * t w) w := by
        intro w hw
        let y : AdditiveBPoint S := ((x.1.1, w, x.1.2.2), x.2)
        have hy : y ∈ additiveBParameterDomain G S ρP ρη (radius (deg μ)) upper q R :=
          ⟨hx.1, hw, hx.2.2.1, hx.2.2.2⟩
        have hy_half := hy_sub hy
        have hde := C.transform_equation upper q R μ y hq hR hμ hy_half
        have hprof := lateralSlowProfiles_last G S upper q R hq hR x.1.1 w x.1.2.2 hx.1 hw
        change HasDerivAt (fun w' => C.transformCoefficient upper q R μ ((y.1.1, w', y.1.2.2), y.2)) _ w at hde
        change HasDerivAt t _ w
        have hy11 : y.1.1 = x.1.1 := rfl
        have hy122 : y.1.2.2 = x.1.2.2 := rfl
        have hy2 : y.2 = x.2 := rfl
        have hy121 : y.1.2.1 = w := rfl
        rw [hy11, hy122, hy2] at hde
        have hval : additiveBCompositionCoefficient G S upper q R (C.transformCoefficient upper q R) μ y -
            additiveBDriftProduct S (C.transformCoefficient upper q R) (C.driftCoefficient upper q R) μ y -
            (((additiveImbalance S μ : ℂ) *
              (1 + lateralSlowProfiles G S.slow upper q R y.1 (Fin.last S.slow.count)) +
              (additiveFastPower S μ : ℂ) / y.1.2.1) * C.transformCoefficient upper q R μ y) =
            f w - ((Δ : ℂ) * (1 + γ / w) + (κ : ℂ) / w) * t w := by
          dsimp [f, t, Δ, κ, γ, y]
          rw [hprof]
        rw [hval] at hde
        exact hde
      have hf : ContinuousOn f (G.domain upper q R) :=
        residual_forcing_continuousOn S G ρP ρη C upper q R hq hR μ Δ κ γ
          x.1.1 x.1.2.2 x.2 hx.1 hx.2.2.1 (hy_sub hx).2.2.2 t f rfl hderiv
      have hM : ∀ w ∈ G.domain upper q R,
          ‖f w‖ ≤ M * residualWeight G upper q R lamL lamR w := by
        intro w hw
        let y : AdditiveBPoint S := ((x.1.1, w, x.1.2.2), x.2)
        have hy : y ∈ additiveBParameterDomain G S ρP ρη (radius (deg μ)) upper q R :=
          ⟨hx.1, hw, hx.2.2.1, hx.2.2.2⟩
        have hcomp_y := hcomp y hy
        have hdrift_y := hdrift y hy
        dsimp [f]
        have hweight_eq : residualIndexWeight G S upper q R μ y.1.2.1 =
            residualWeight G upper q R lamL lamR w := rfl
        rw [hweight_eq] at hcomp_y hdrift_y
        calc ‖additiveBCompositionCoefficient G S upper q R (C.transformCoefficient upper q R) μ y -
              additiveBDriftProduct S (C.transformCoefficient upper q R) (C.driftCoefficient upper q R) μ y‖
          _ ≤ ‖additiveBCompositionCoefficient G S upper q R (C.transformCoefficient upper q R) μ y‖ +
              ‖additiveBDriftProduct S (C.transformCoefficient upper q R) (C.driftCoefficient upper q R) μ y‖ := norm_sub_le _ _
          _ ≤ residualWeight G upper q R lamL lamR w * residualCompositionMajorant S β μ +
              residualWeight G upper q R lamL lamR w * (cauchy * residualDriftMajorant S β βc μ) := add_le_add hcomp_y hdrift_y
          _ = M * residualWeight G upper q R lamL lamR w := by dsimp [M]; ring
      have hstart_eq : residualStartVertex G R Δ =
          ((if 0 < additiveImbalance S μ then -(G.factor * R) else G.factor * R : ℝ) : ℂ) := by
        dsimp [residualStartVertex, residualLeftVertex, residualRightVertex, Δ]
        split_ifs <;> rfl
      have hstart : t (residualStartVertex G R Δ) = 0 := by
        dsimp [t]
        rw [hstart_eq]
        exact C.boundary upper q R μ x.1.1 x.1.2.2 x.2 hq hR hμ hx.1 hx.2.2.1 (hy_sub hx).2.2.2
      have hinv := hJ μ hμ upper q R hq hR γ hθγ t f M hf hM hderiv hstart x.1.2.1 hx.2.1 hx.2.1
      have hb1 : (b μ).1 = J μ * M := by
        rw [hb]
        dsimp
        exact if_pos hμ
      have ht_bound : ‖C.transformCoefficient upper q R μ x‖ ≤
          (b μ).1 * residualIndexWeight G S upper q R μ x.1.2.1 := by
        have ht_eval : t x.1.2.1 = C.transformCoefficient upper q R μ x := rfl
        have hweight_eval : residualWeight G upper q R lamL lamR x.1.2.1 =
            residualIndexWeight G S upper q R μ x.1.2.1 := rfl
        rw [ht_eval, hweight_eval, ← hb1] at hinv
        exact hinv
      have hdrift_zero : C.driftCoefficient upper q R μ x = 0 :=
        C.drift_support upper q R μ x (Or.inr hμ)
      have hb2 : (b μ).2 = 0 := by
        rw [hb]
        dsimp
        exact if_neg (fun h => hμ h.1)
      have hdrift_bound : ‖C.driftCoefficient upper q R μ x‖ ≤
          (b μ).2 * residualIndexWeight G S upper q R μ x.1.2.1 := by
        rw [hdrift_zero, hb2, norm_zero, zero_mul]
      exact ⟨ht_bound, hdrift_bound⟩
  exact fun upper q R μ x hq hR hx => hrec μ upper q R x hq hR hx

end Hilbert16.AdditiveB
