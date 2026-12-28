import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastCentralPassage.Polygon
import Hilbert16.MixedLayers.FastCentralPassage.Room
import Hilbert16.MixedLayers.Weighted.Pending.FastFieldEstimates
import Hilbert16.MixedLayers.Weighted.Pending.FastProfileBound
import Hilbert16.MixedLayers.Weighted.Pending.FastPropagatedVolterra
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

private lemma mixedSide_analyticAt_finAppend {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {m n : ℕ} {f : V → ComplexSpace m} {g : V → ComplexSpace n} {x : V}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => Fin.append (f y) (g y)) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp hf) j
  · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp hg) j

private lemma mixedSide_continuousOn_finAppend {V : Type*} [TopologicalSpace V]
    {m n : ℕ} {s : Set V} {f : V → ComplexSpace m} {g : V → ComplexSpace n}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun y => Fin.append (f y) (g y)) s := by
  apply continuousOn_pi.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using (continuousOn_pi.mp hf) j
  · simpa only [Fin.append_right] using (continuousOn_pi.mp hg) j

private lemma mixedSide_propagator_factor (lam : ℂ) (t : ℝ) (f : ℝ → ℂ) :
    Complex.exp (-(lam * t)) * ∫ s in (0 : ℝ)..t, Complex.exp (lam * s) * f s =
      ∫ s in (0 : ℝ)..t, Complex.exp (-(lam * (t - s))) * f s := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have hlin : lam * (t - s) = lam * t - lam * s := by ring
  rw [hlin]
  have hsum : -(lam * t - lam * s) = -(lam * t) + lam * s := by abel
  rw [hsum, Complex.exp_add]
  ring

private lemma mixedSide_integral_hasDerivWithinAt {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t => ∫ s in (0 : ℝ)..t, f s) (f τ) (Icc 0 1) τ := by
  let clamp : ℝ → ℝ := fun t => max 0 (min t 1)
  let fext : ℝ → ℂ := fun t => f (clamp t)
  have hclamp : Continuous clamp := by
    dsimp [clamp]
    exact continuous_const.max (continuous_id.min continuous_const)
  have hclamp_mem : ∀ t, clamp t ∈ Icc (0 : ℝ) 1 := by
    intro t
    constructor
    · exact le_max_left _ _
    · exact max_le (by norm_num) (min_le_right _ _)
  have hclamp_eq : ∀ t ∈ Icc (0 : ℝ) 1, clamp t = t := by
    intro t ht
    dsimp [clamp]
    rw [min_eq_left ht.2, max_eq_right ht.1]
  have hfextOn : ContinuousOn fext Set.univ := by
    apply hf.comp hclamp.continuousOn
    intro t ht
    exact hclamp_mem t
  have hfext : Continuous fext := continuousOn_univ.mp hfextOn
  let I : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, f s
  let Iext : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, fext s
  have hIeq : ∀ t ∈ Icc (0 : ℝ) 1, I t = Iext t := by
    intro t ht
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ uIcc (0 : ℝ) t := hs
    rw [uIcc_of_le ht.1] at hs'
    have hs'' : s ∈ Icc (0 : ℝ) 1 := ⟨hs'.1, hs'.2.trans ht.2⟩
    simp [fext, hclamp_eq s hs'']
  have hevent : I =ᶠ[𝓝[Icc (0 : ℝ) 1] τ] Iext := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hIeq t ht
  have hderiv : HasDerivAt Iext (fext τ) τ := by
    exact intervalIntegral.integral_hasDerivAt_right
      (hfext.intervalIntegrable 0 τ)
      hfext.aestronglyMeasurable.stronglyMeasurableAtFilter
      hfext.continuousAt
  have hderivWithin : HasDerivWithinAt Iext (fext τ) (Icc 0 1) τ := hderiv.hasDerivWithinAt
  have hderiv' := hderivWithin.congr_of_eventuallyEq_of_mem hevent hτ
  simpa [I, Iext, fext, hclamp_eq τ hτ] using hderiv'

private lemma mixedSide_solution_hasDerivWithinAt {lam y : ℂ} {g u : ℝ → ℂ}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hEq : ∀ t ∈ Icc (0 : ℝ) 1,
      u t = Complex.exp (-(lam * t)) * y +
        ∫ s in (0 : ℝ)..t, Complex.exp (-(lam * (t - s))) * g s)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt u ((-lam) * u τ + g τ) (Icc 0 1) τ := by
  let f : ℝ → ℂ := fun s => Complex.exp (lam * s) * g s
  have hfexp : ContinuousOn (fun s : ℝ => Complex.exp (lam * s)) (Icc 0 1) := by
    fun_prop
  have hf : ContinuousOn f (Icc (0 : ℝ) 1) := by
    dsimp [f]
    exact hfexp.mul hg
  have hIderiv := mixedSide_integral_hasDerivWithinAt hf hτ
  have hcast : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 τ := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := τ))
  have hmul : HasDerivAt (fun t : ℝ => lam * (t : ℂ)) lam τ := by
    simpa [Complex.ofRealCLM_apply] using hcast.const_mul lam
  have harg : HasDerivAt (fun t : ℝ => -(lam * (t : ℂ))) (-lam) τ := by
    have heq : (fun t : ℝ => -(lam * (t : ℂ))) =ᶠ[𝓝 τ]
        -(fun t : ℝ => lam * (t : ℂ)) := by
      filter_upwards [] with t
      rfl
    exact hmul.neg.congr_of_eventuallyEq heq
  have hdecay : HasDerivAt (fun t : ℝ => Complex.exp (-(lam * (t : ℂ))))
      (Complex.exp (-(lam * (τ : ℂ))) * (-lam)) τ := by
    simpa [Function.comp_def] using
      (Complex.hasDerivAt_exp (-(lam * (τ : ℂ)))).comp τ harg
  have hformula : ∀ t ∈ Icc (0 : ℝ) 1,
      u t = Complex.exp (-(lam * t)) *
        (y + ∫ s in (0 : ℝ)..t, f s) := by
    intro t ht
    calc
      u t = Complex.exp (-(lam * t)) * y +
          ∫ s in (0 : ℝ)..t, Complex.exp (-(lam * (t - s))) * g s := hEq t ht
      _ = Complex.exp (-(lam * t)) * y +
          Complex.exp (-(lam * t)) * ∫ s in (0 : ℝ)..t, f s := by
            rw [← mixedSide_propagator_factor lam t g]
      _ = _ := by ring
  have hEqEvent : u =ᶠ[𝓝[Icc (0 : ℝ) 1] τ]
      (fun t : ℝ => Complex.exp (-(lam * t)) *
        (y + ∫ s in (0 : ℝ)..t, f s)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hformula t ht
  have hprimitive : HasDerivWithinAt
      (fun t : ℝ => y + ∫ s in (0 : ℝ)..t, f s) (f τ) (Icc 0 1) τ :=
    hIderiv.const_add y
  have hproduct : HasDerivWithinAt (fun t : ℝ => Complex.exp (-(lam * (t : ℂ))) *
      (y + ∫ s in (0 : ℝ)..t, f s))
      ((Complex.exp (-(lam * (τ : ℂ))) * (-lam)) *
        (y + ∫ s in (0 : ℝ)..τ, f s) +
        Complex.exp (-(lam * (τ : ℂ))) * f τ) (Icc 0 1) τ :=
    hdecay.hasDerivWithinAt.mul hprimitive
  have hderiv := hproduct.congr_of_eventuallyEq_of_mem hEqEvent hτ
  have hcancel : Complex.exp (-(lam * (τ : ℂ))) * Complex.exp (lam * (τ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hcancelG : Complex.exp (-(lam * (τ : ℂ))) *
      (Complex.exp (lam * (τ : ℂ)) * g τ) = g τ := by
    calc
      _ = (Complex.exp (-(lam * (τ : ℂ))) * Complex.exp (lam * (τ : ℂ))) * g τ := by
        rw [mul_assoc]
      _ = g τ := by rw [hcancel]; simp
  have hvalue := hformula τ hτ
  convert hderiv using 1
  · dsimp [f]
    rw [hvalue, hcancelG]
    simp [f] <;> ring

/- Proof sketch. As `mixedFast_straight_solution` (`FastStraightSolution.lean`, the side `0 → 1`), now along `γ_p(σ) = ta p + σ w p`,
`w = tb - ta`. Apply `exists_analytic_propagated_volterra` on `U` with `Ω = ball 0 (S.stateRadius / 2)`, `lam p = W p * w p`
(`Re ≥ 0`: first clause of `hside`), `y₀`, and `G p σ y = w p * L p * g(E(γ_p σ), H(1 - γ_p σ), y, η)` with the profiles of
`mixedComplexProfiles` at `x p` (holomorphic in `(p, y)`: `S.field.analytic` on the room of `S.larger_room`, entered because
`‖profiles‖ ≤ ‖amplitudes‖ < S.profileRadius` by `mixedComplexProfiles_norm_le` with the second clause of `hside`; the slope terms
vanish in the damped case). Bounds: `mixedFast_field_estimates` with `r σ = 2a (e^{-f Re (L γ)} + e^{-f Re (L (1 - γ))})`,
`a = mixedFastPassageAmplitude (mixedRoomData S)`, so `M p σ = 2 B ‖w L‖ r σ / ρ_p`, `L p σ = 4 B ‖w L‖ r σ / (ρ_p ρ_s)`; the mass clause
of `hside` and the definition of `a` give `∫ M ≤ ρ_s / 256` and `∫ L ≤ 1/2`; `hball` from `‖e^{-lam τ} y₀‖ ≤ ‖y₀‖ ≤ 3ρ_s/8`. Then
`‖u - e^{-lam τ} y₀‖ ≤ ρ_s/256` gives the norm clause, and the integral equation gives the derivative (factor `e^{-lam τ}`, FTC,
product rule). -/
set_option maxHeartbeats 40000000 in
/-- A side of the polygon in complex time: the propagated Volterra solution is holomorphic in the parameters, stays
within `ρ_s / 64` of the size of its initial state, and solves the damped equation along the side.
Source: `08-mixed.tex:261–297`. -/
theorem mixedFast_side_solution {S : MixedSpec} (h : S.damped = true) {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℂ P] [FiniteDimensional ℂ P] {U : Set P} (hU : IsOpen U) {L W ta tb y₀ : P → ℂ}
    {x : P → MixedCoefficientPoint S} (hL : AnalyticOnNhd ℂ L U) (hW : AnalyticOnNhd ℂ W U)
    (hta : AnalyticOnNhd ℂ ta U) (htb : AnalyticOnNhd ℂ tb U) (hy₀ : AnalyticOnNhd ℂ y₀ U)
    (hx : AnalyticOnNhd ℂ x U) (hL0 : ∀ p ∈ U, L p ≠ 0) (hxb : ∀ p ∈ U, x p ∈ mixedFastOuterBox S)
    (hyb : ∀ p ∈ U, ‖y₀ p‖ ≤ 3 * S.stateRadius / 8)
    (hside : ∀ p ∈ U, MixedFastSideOK S (L p) (W p) (ta p) (tb p)) :
    ∃ u : P → ℝ → ℂ,
      (∀ τ ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun p => u p τ) U) ∧
      ContinuousOn (fun q : P × ℝ => u q.1 q.2) (U ×ˢ Icc 0 1) ∧
      ∀ p ∈ U, u p 0 = y₀ p ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ‖u p τ‖ ≤ ‖y₀ p‖ + S.stateRadius / 64 ∧
        HasDerivWithinAt (u p) ((tb p - ta p) *
          mixedFastFieldC S (L p) (W p) (ta p + (τ : ℂ) * (tb p - ta p)) (u p τ) (x p)) (Icc 0 1) τ := by
  classical
  let w : P → ℂ := fun p => tb p - ta p
  let lam : P → ℂ := fun p => W p * w p
  let gamma : P → ℝ → ℂ := fun p τ => ta p + (τ : ℂ) * w p
  let Ω : Set ℂ := Metric.ball 0 (S.stateRadius / 2)
  let ρ : ℝ := S.stateRadius / 256
  let a : ℝ := mixedFastPassageAmplitude (mixedRoomData S)
  let R : P → ℝ → ℝ := fun p τ => 2 * a * (
    Real.exp (-(S.fastLower * (L p * gamma p τ).re)) +
    Real.exp (-(S.fastLower * (L p * (1 - gamma p τ)).re)))
  let G : P → ℝ → ℂ → ℂ := fun p τ y =>
    (w p * L p) * S.field.value (Fin.append
      (Fin.append (Fin.append (mixedComplexProfiles S.left (L p) (W p) (gamma p τ) (x p).1)
        (mixedComplexProfiles S.right (L p) (W p) (1 - gamma p τ) (x p).2.1))
        (fun _ : Fin 1 => y)) (x p).2.2.2)
  let M : P → ℝ → ℝ := fun p τ =>
    2 * S.field.bound * ‖w p * L p‖ * R p τ / S.profileRadius
  let K : P → ℝ → ℝ := fun p τ =>
    4 * S.field.bound * ‖w p * L p‖ * R p τ /
      (S.profileRadius * S.stateRadius)
  let J : P → ℝ → ℝ := fun p τ => ‖L p * w p‖ * (
    Real.exp (-(S.fastLower * (L p * gamma p τ).re)) +
    Real.exp (-(S.fastLower * (L p * (1 - gamma p τ)).re)))
  let cM : ℝ := 4 * a * S.field.bound / S.profileRadius
  let cK : ℝ := 8 * a * S.field.bound / (S.profileRadius * S.stateRadius)
  have hw : AnalyticOnNhd ℂ w U := htb.sub hta
  have hlam : AnalyticOnNhd ℂ lam U := hW.mul hw
  have hρ : 0 < ρ := by dsimp [ρ]; exact div_pos S.stateRadius_positive (by norm_num)
  have hΩ : IsOpen Ω := by dsimp [Ω]; exact Metric.isOpen_ball
  have haPos : 0 < a := mixedFastPassageAmplitude_pos S
  have h2aNonneg : 0 ≤ 2 * a := by
    exact mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) haPos.le
  have hlamre : ∀ p ∈ U, 0 ≤ (lam p).re := by
    intro p hp
    exact (hside p hp).1
  have hprofiles : ∀ p ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖mixedComplexProfiles S.left (L p) (W p) (gamma p τ) (x p).1‖ ≤ R p τ ∧
      ‖mixedComplexProfiles S.right (L p) (W p) (1 - gamma p τ) (x p).2.1‖ ≤ R p τ := by
    intro p hp τ hτ
    have hxbox := hxb p hp
    simp only [mixedFastOuterBox, mixedCoefficientBox, Set.mem_setOf_eq] at hxbox
    rcases hxbox with ⟨hxe, hxd, -, -⟩
    have htimes := (hside p hp).2.1 τ hτ
    let e₁ := Real.exp (-(S.fastLower * (L p * gamma p τ).re))
    let e₂ := Real.exp (-(S.fastLower * (L p * (1 - gamma p τ)).re))
    have hprod₁ : 0 ≤ S.fastLower * (L p * gamma p τ).re :=
      mul_nonneg S.fastLower_positive.le htimes.1
    have hprod₂ : 0 ≤ S.fastLower * (L p * (1 - gamma p τ)).re :=
      mul_nonneg S.fastLower_positive.le htimes.2
    have he₁ : e₁ ≤ 1 := by
      dsimp [e₁]
      calc
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (neg_nonpos.mpr hprod₁)
        _ = 1 := Real.exp_zero
    have he₂ : e₂ ≤ 1 := by
      dsimp [e₂]
      calc
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (neg_nonpos.mpr hprod₂)
        _ = 1 := Real.exp_zero
    have hExp1 : 0 ≤ e₁ := Real.exp_nonneg _
    have hExp2 : 0 ≤ e₂ := Real.exp_nonneg _
    have hleft := (mixedComplexProfiles_norm_le h (L p) (W p) (gamma p τ) htimes.1).1 (x p).1
    have hright := (mixedComplexProfiles_norm_le h (L p) (W p) (1 - gamma p τ) htimes.2).2 (x p).2.1
    constructor
    · calc
        _ ≤ ‖(x p).1‖ * e₁ := by simpa [e₁] using hleft
        _ ≤ (2 * a) * e₁ := mul_le_mul_of_nonneg_right hxe.le hExp1
        _ ≤ 2 * a * (e₁ + e₂) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hExp2) h2aNonneg
        _ = R p τ := by simp [R, e₁, e₂]
    · calc
        _ ≤ ‖(x p).2.1‖ * e₂ := by simpa [e₂] using hright
        _ ≤ (2 * a) * e₂ := mul_le_mul_of_nonneg_right hxd.le hExp2
        _ ≤ 2 * a * (e₁ + e₂) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hExp1) h2aNonneg
        _ = R p τ := by simp [R, e₁, e₂]
  have hRsmall : ∀ p ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, R p τ ≤ S.profileRadius / 2 := by
    intro p hp τ hτ
    have htimes := (hside p hp).2.1 τ hτ
    have hprod₁ : 0 ≤ S.fastLower * (L p * gamma p τ).re :=
      mul_nonneg S.fastLower_positive.le htimes.1
    have hprod₂ : 0 ≤ S.fastLower * (L p * (1 - gamma p τ)).re :=
      mul_nonneg S.fastLower_positive.le htimes.2
    have he₁ : Real.exp (-(S.fastLower * (L p * gamma p τ).re)) ≤ 1 := by
      calc
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (neg_nonpos.mpr hprod₁)
        _ = 1 := Real.exp_zero
    have he₂ : Real.exp (-(S.fastLower * (L p * (1 - gamma p τ)).re)) ≤ 1 := by
      calc
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (neg_nonpos.mpr hprod₂)
        _ = 1 := Real.exp_zero
    have ha0 : 0 ≤ a := (mixedFastPassageAmplitude_pos S).le
    have h₁ := mul_le_mul_of_nonneg_left he₁ h2aNonneg
    have h₂ := mul_le_mul_of_nonneg_left he₂ h2aNonneg
    dsimp [R]
    nlinarith [mixedFastPassageAmplitude_le S]
  have hfieldDomain : ∀ p ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ω,
      Fin.append (Fin.append (Fin.append
        (mixedComplexProfiles S.left (L p) (W p) (gamma p τ) (x p).1)
        (mixedComplexProfiles S.right (L p) (W p) (1 - gamma p τ) (x p).2.1))
        (fun _ : Fin 1 => y)) (x p).2.2.2 ∈ S.field.domain := by
    intro p hp τ hτ y hy
    have hxbox := hxb p hp
    simp only [mixedFastOuterBox, mixedCoefficientBox, Set.mem_setOf_eq] at hxbox
    rcases hxbox with ⟨_, _, hyx, hηx⟩
    have hprof := hprofiles p hp τ hτ
    have hroom := hRsmall p hp τ hτ
    have hprofileRadius : S.profileRadius / 2 < S.profileRadius := half_lt_self S.profileRadius_positive
    have hleft : ‖mixedComplexProfiles S.left (L p) (W p) (gamma p τ) (x p).1‖ < S.profileRadius :=
      lt_of_le_of_lt hprof.1 (hroom.trans_lt hprofileRadius)
    have hright : ‖mixedComplexProfiles S.right (L p) (W p) (1 - gamma p τ) (x p).2.1‖ <
        S.profileRadius := lt_of_le_of_lt hprof.2 (hroom.trans_lt hprofileRadius)
    have hcenter : (S.stateCenter : ℂ) = 0 := by rw [S.damped_center h]; simp
    have hyNorm : ‖y‖ < S.stateRadius / 2 := by
      simpa [Ω, Metric.mem_ball, dist_eq_norm] using hy
    have hyRoom : ‖y - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      rw [hcenter, sub_zero]
      exact hyNorm.trans (half_lt_self S.stateRadius_positive)
    have hηRoom : ‖(x p).2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
      hηx.trans (half_lt_self S.parameterRadius_positive)
    exact S.larger_room _ _ _ _ hleft hright hyRoom hηRoom
  have hGa : ∀ τ ∈ Icc (0 : ℝ) 1,
      AnalyticOnNhd ℂ (fun q : P × ℂ => G q.1 τ q.2) (U ×ˢ Ω) := by
    intro τ hτ
    intro q hq
    rcases hq with ⟨hp, hy⟩
    have hfst : AnalyticAt ℂ (fun z : P × ℂ => z.1) q :=
      (ContinuousLinearMap.fst ℂ P ℂ).analyticAt q
    have hsnd : AnalyticAt ℂ (fun z : P × ℂ => z.2) q :=
      (ContinuousLinearMap.snd ℂ P ℂ).analyticAt q
    have hLq : AnalyticAt ℂ (fun z : P × ℂ => L z.1) q :=
      AnalyticAt.comp (g := L) (f := fun z : P × ℂ => z.1) (hL q.1 hp) hfst
    have hWq : AnalyticAt ℂ (fun z : P × ℂ => W z.1) q :=
      AnalyticAt.comp (g := W) (f := fun z : P × ℂ => z.1) (hW q.1 hp) hfst
    have htaq : AnalyticAt ℂ (fun z : P × ℂ => ta z.1) q :=
      AnalyticAt.comp (g := ta) (f := fun z : P × ℂ => z.1) (hta q.1 hp) hfst
    have hwq : AnalyticAt ℂ (fun z : P × ℂ => w z.1) q := by
      simpa [Function.comp_def, w] using (AnalyticAt.comp (g := w) (f := fun z : P × ℂ => z.1)
        (hw q.1 hp) hfst)
    have hγq : AnalyticAt ℂ (fun z : P × ℂ => gamma z.1 τ) q := by
      dsimp [gamma]
      exact htaq.add (analyticAt_const.mul hwq)
    have hγrq : AnalyticAt ℂ (fun z : P × ℂ => 1 - gamma z.1 τ) q :=
      analyticAt_const.sub hγq
    have hxAt : AnalyticAt ℂ (fun z : P × ℂ => x z.1) q :=
      AnalyticAt.comp (g := x) (f := fun z : P × ℂ => z.1) (hx q.1 hp) hfst
    have hleft : AnalyticAt ℂ
        (fun z : P × ℂ => mixedComplexProfiles S.left (L z.1) (W z.1)
          (gamma z.1 τ) (x z.1).1) q := by
      apply analyticAt_pi_iff.mpr
      intro j
      let proj : MixedCoefficientPoint S →L[ℂ] ℂ :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin S.left.count => ℂ) j).comp
          (ContinuousLinearMap.fst ℂ _ _)
      have hxj : AnalyticAt ℂ (fun z : P × ℂ => proj (x z.1)) q := by
        have hxjP : AnalyticAt ℂ (fun p : P => proj (x p)) q.1 :=
          AnalyticAt.comp (g := proj) (f := x) (proj.analyticAt (x q.1)) (hx q.1 hp)
        exact AnalyticAt.comp (g := fun p : P => proj (x p))
          (f := fun z : P × ℂ => z.1) hxjP hfst
      have hexpArg : AnalyticAt ℂ (fun z : P × ℂ =>
          -((S.left.intercept j : ℂ) * L z.1) * gamma z.1 τ) q := by
        exact (analyticAt_const.mul hLq).neg.mul hγq
      have hexp : AnalyticAt ℂ (fun z : P × ℂ =>
          Complex.exp (-((S.left.intercept j : ℂ) * L z.1) * gamma z.1 τ)) q :=
        hexpArg.cexp
      convert hxj.mul hexp using 1
      funext z
      simp [proj, mixedComplexProfiles, (S.damped_rates h).1 j |>.1]
    have hright : AnalyticAt ℂ
        (fun z : P × ℂ => mixedComplexProfiles S.right (L z.1) (W z.1)
          (1 - gamma z.1 τ) (x z.1).2.1) q := by
      apply analyticAt_pi_iff.mpr
      intro j
      let proj : MixedCoefficientPoint S →L[ℂ] ℂ :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin S.right.count => ℂ) j).comp
          ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))
      have hxj : AnalyticAt ℂ (fun z : P × ℂ => proj (x z.1)) q := by
        have hxjP : AnalyticAt ℂ (fun p : P => proj (x p)) q.1 :=
          AnalyticAt.comp (g := proj) (f := x) (proj.analyticAt (x q.1)) (hx q.1 hp)
        exact AnalyticAt.comp (g := fun p : P => proj (x p))
          (f := fun z : P × ℂ => z.1) hxjP hfst
      have hexpArg : AnalyticAt ℂ (fun z : P × ℂ =>
          -((S.right.intercept j : ℂ) * L z.1) * (1 - gamma z.1 τ)) q := by
        exact (analyticAt_const.mul hLq).neg.mul hγrq
      have hexp : AnalyticAt ℂ (fun z : P × ℂ =>
          Complex.exp (-((S.right.intercept j : ℂ) * L z.1) * (1 - gamma z.1 τ))) q :=
        hexpArg.cexp
      convert hxj.mul hexp using 1
      funext z
      simp [proj, mixedComplexProfiles, (S.damped_rates h).2 j |>.1]
    have hstate : AnalyticAt ℂ (fun z : P × ℂ => fun _ : Fin 1 => z.2) q := by
      apply analyticAt_pi_iff.mpr
      intro j
      fin_cases j
      simpa using hsnd
    let projEta : MixedCoefficientPoint S →L[ℂ] ComplexSpace S.ordinaryDimension :=
      (ContinuousLinearMap.snd ℂ _ _).comp
        ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))
    have heta : AnalyticAt ℂ (fun z : P × ℂ => projEta (x z.1)) q := by
      have hetaP : AnalyticAt ℂ (fun p : P => projEta (x p)) q.1 :=
        AnalyticAt.comp (g := projEta) (f := x) (projEta.analyticAt (x q.1)) (hx q.1 hp)
      exact AnalyticAt.comp (g := fun p : P => projEta (x p))
        (f := fun z : P × ℂ => z.1) hetaP hfst
    have hEH := mixedSide_analyticAt_finAppend hleft hright
    have hEHS := mixedSide_analyticAt_finAppend hEH hstate
    have harg : AnalyticAt ℂ (fun z : P × ℂ => Fin.append
        (Fin.append (Fin.append
          (mixedComplexProfiles S.left (L z.1) (W z.1) (gamma z.1 τ) (x z.1).1)
          (mixedComplexProfiles S.right (L z.1) (W z.1) (1 - gamma z.1 τ) (x z.1).2.1))
          (fun _ : Fin 1 => z.2)) (x z.1).2.2.2) q := by
      convert mixedSide_analyticAt_finAppend hEHS heta using 1
      funext z
      rfl
    have hdom := hfieldDomain q.1 hp τ hτ q.2 hy
    have hfieldAt : AnalyticAt ℂ (fun z : P × ℂ => S.field.value
        (Fin.append (Fin.append (Fin.append
          (mixedComplexProfiles S.left (L z.1) (W z.1) (gamma z.1 τ) (x z.1).1)
          (mixedComplexProfiles S.right (L z.1) (W z.1) (1 - gamma z.1 τ) (x z.1).2.1))
          (fun _ : Fin 1 => z.2)) (x z.1).2.2.2)) q :=
      AnalyticAt.comp (g := S.field.value) (f := fun z : P × ℂ => Fin.append
        (Fin.append (Fin.append
          (mixedComplexProfiles S.left (L z.1) (W z.1) (gamma z.1 τ) (x z.1).1)
          (mixedComplexProfiles S.right (L z.1) (W z.1) (1 - gamma z.1 τ) (x z.1).2.1))
          (fun _ : Fin 1 => z.2)) (x z.1).2.2.2)
        (S.field.analytic _ hdom) harg
    have hGAt : AnalyticAt ℂ (fun z : P × ℂ => G z.1 τ z.2) q := by
      dsimp [G]
      exact (hwq.mul hLq).mul hfieldAt
    simpa using hGAt
  have hGc : ContinuousOn (fun q : P × ℝ × ℂ => G q.1 q.2.1 q.2.2)
      (U ×ˢ (Icc 0 1 ×ˢ Ω)) := by
    let D : Set (P × (ℝ × ℂ)) := U ×ˢ (Icc 0 1 ×ˢ Ω)
    have hLjoint : ContinuousOn (fun q : P × (ℝ × ℂ) => L q.1) D :=
      hL.continuousOn.comp continuousOn_fst fun q hq => hq.1
    have hwjoint : ContinuousOn (fun q : P × (ℝ × ℂ) => w q.1) D :=
      hw.continuousOn.comp continuousOn_fst fun q hq => hq.1
    have htajoint : ContinuousOn (fun q : P × (ℝ × ℂ) => ta q.1) D :=
      hta.continuousOn.comp continuousOn_fst fun q hq => hq.1
    have hτreal : ContinuousOn (fun q : P × (ℝ × ℂ) => q.2.1) D := by
      fun_prop
    have hτcomplex : ContinuousOn (fun q : P × (ℝ × ℂ) => (q.2.1 : ℂ)) D :=
      Complex.continuous_ofReal.comp_continuousOn hτreal
    have hγjoint : ContinuousOn (fun q : P × (ℝ × ℂ) => gamma q.1 q.2.1) D := by
      dsimp [gamma]
      exact htajoint.add (hτcomplex.mul hwjoint)
    have hγrjoint : ContinuousOn (fun q : P × (ℝ × ℂ) => 1 - gamma q.1 q.2.1) D :=
      continuousOn_const.sub hγjoint
    have hxjoint : ContinuousOn (fun q : P × (ℝ × ℂ) => x q.1) D :=
      hx.continuousOn.comp continuousOn_fst fun q hq => hq.1
    have hxleft : ContinuousOn (fun q : P × (ℝ × ℂ) => (x q.1).1) D :=
      continuous_fst.comp_continuousOn hxjoint
    have hxright1 : ContinuousOn (fun q : P × (ℝ × ℂ) => (x q.1).2) D :=
      continuous_snd.comp_continuousOn hxjoint
    have hxright : ContinuousOn (fun q : P × (ℝ × ℂ) => (x q.1).2.1) D :=
      continuous_fst.comp_continuousOn hxright1
    have heta1 : ContinuousOn (fun q : P × (ℝ × ℂ) => (x q.1).2.2) D :=
      continuous_snd.comp_continuousOn hxright1
    have heta2 : ContinuousOn (fun q : P × (ℝ × ℂ) => (x q.1).2.2.2) D :=
      continuous_snd.comp_continuousOn heta1
    have hleftProfile : ContinuousOn (fun q : P × (ℝ × ℂ) =>
        mixedComplexProfiles S.left (L q.1) (W q.1) (gamma q.1 q.2.1) (x q.1).1) D := by
      apply continuousOn_pi.mpr
      intro j
      have hcoord : ContinuousOn (fun q : P × (ℝ × ℂ) => ((x q.1).1) j) D := by
        exact (continuous_apply j).comp_continuousOn hxleft
      have hexpArg : ContinuousOn (fun q : P × (ℝ × ℂ) =>
          -((S.left.intercept j : ℂ) * L q.1) * gamma q.1 q.2.1) D := by
        exact (continuousOn_const.mul hLjoint).neg.mul hγjoint
      have hexp : ContinuousOn (fun q : P × (ℝ × ℂ) =>
          Complex.exp (-((S.left.intercept j : ℂ) * L q.1) * gamma q.1 q.2.1)) D :=
        Complex.continuous_exp.comp_continuousOn hexpArg
      exact (hcoord.mul hexp).congr fun q hq => by
        simpa [mixedComplexProfiles, (S.damped_rates h).1 j |>.1]
    have hrightProfile : ContinuousOn (fun q : P × (ℝ × ℂ) =>
        mixedComplexProfiles S.right (L q.1) (W q.1) (1 - gamma q.1 q.2.1) (x q.1).2.1) D := by
      apply continuousOn_pi.mpr
      intro j
      have hcoord : ContinuousOn (fun q : P × (ℝ × ℂ) => ((x q.1).2.1) j) D := by
        exact (continuous_apply j).comp_continuousOn hxright
      have hexpArg : ContinuousOn (fun q : P × (ℝ × ℂ) =>
          -((S.right.intercept j : ℂ) * L q.1) * (1 - gamma q.1 q.2.1)) D := by
        exact (continuousOn_const.mul hLjoint).neg.mul hγrjoint
      have hexp : ContinuousOn (fun q : P × (ℝ × ℂ) =>
          Complex.exp (-((S.right.intercept j : ℂ) * L q.1) * (1 - gamma q.1 q.2.1))) D :=
        Complex.continuous_exp.comp_continuousOn hexpArg
      exact (hcoord.mul hexp).congr fun q hq => by
        simpa [mixedComplexProfiles, (S.damped_rates h).2 j |>.1]
    have hyjoint : ContinuousOn (fun q : P × (ℝ × ℂ) => fun _ : Fin 1 => q.2.2) D := by
      apply continuousOn_pi.mpr
      intro j
      fin_cases j
      fun_prop
    have hEH := mixedSide_continuousOn_finAppend hleftProfile hrightProfile
    have hEHS := mixedSide_continuousOn_finAppend hEH hyjoint
    have harg : ContinuousOn (fun q : P × (ℝ × ℂ) => Fin.append
        (Fin.append (Fin.append
          (mixedComplexProfiles S.left (L q.1) (W q.1) (gamma q.1 q.2.1) (x q.1).1)
          (mixedComplexProfiles S.right (L q.1) (W q.1) (1 - gamma q.1 q.2.1) (x q.1).2.1))
          (fun _ : Fin 1 => q.2.2)) (x q.1).2.2.2) D := by
      exact mixedSide_continuousOn_finAppend hEHS heta2
    have hdomain : ∀ q ∈ D, Fin.append (Fin.append (Fin.append
        (mixedComplexProfiles S.left (L q.1) (W q.1) (gamma q.1 q.2.1) (x q.1).1)
        (mixedComplexProfiles S.right (L q.1) (W q.1) (1 - gamma q.1 q.2.1) (x q.1).2.1))
        (fun _ : Fin 1 => q.2.2)) (x q.1).2.2.2 ∈ S.field.domain := by
      rintro ⟨p, τ, y⟩ ⟨hp, hτ, hy⟩
      exact hfieldDomain p hp τ hτ y hy
    have hfield : ContinuousOn (fun q : P × (ℝ × ℂ) => S.field.value
        (Fin.append (Fin.append (Fin.append
          (mixedComplexProfiles S.left (L q.1) (W q.1) (gamma q.1 q.2.1) (x q.1).1)
          (mixedComplexProfiles S.right (L q.1) (W q.1) (1 - gamma q.1 q.2.1) (x q.1).2.1))
          (fun _ : Fin 1 => q.2.2)) (x q.1).2.2.2)) D :=
      S.field.analytic.continuousOn.comp harg hdomain
    have hmult : ContinuousOn (fun q : P × (ℝ × ℂ) => w q.1 * L q.1) D :=
      hwjoint.mul hLjoint
    have hG : ContinuousOn (fun q : P × (ℝ × ℂ) => (w q.1 * L q.1) *
        S.field.value (Fin.append (Fin.append (Fin.append
          (mixedComplexProfiles S.left (L q.1) (W q.1) (gamma q.1 q.2.1) (x q.1).1)
          (mixedComplexProfiles S.right (L q.1) (W q.1) (1 - gamma q.1 q.2.1) (x q.1).2.1))
          (fun _ : Fin 1 => q.2.2)) (x q.1).2.2.2)) D := hmult.mul hfield
    change ContinuousOn (fun q : P × (ℝ × ℂ) => G q.1 q.2.1 q.2.2) D
    exact hG.congr fun q hq => by rfl
  have hball : ∀ p ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1,
      Metric.closedBall (Complex.exp (-(lam p * τ)) * y₀ p) ρ ⊆ Ω := by
    intro p hp τ hτ z hz
    have hexp : ‖Complex.exp (-(lam p * τ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal, ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      exact neg_nonpos.mpr (mul_nonneg (hlamre p hp) hτ.1)
    have hfree : ‖Complex.exp (-(lam p * τ)) * y₀ p‖ ≤ ‖y₀ p‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hexp
    have hdist : ‖z - Complex.exp (-(lam p * τ)) * y₀ p‖ ≤ ρ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hzNorm : ‖z‖ ≤ ‖z - Complex.exp (-(lam p * τ)) * y₀ p‖ +
        ‖Complex.exp (-(lam p * τ)) * y₀ p‖ := by
      calc
        ‖z‖ = ‖(z - Complex.exp (-(lam p * τ)) * y₀ p) +
            Complex.exp (-(lam p * τ)) * y₀ p‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    have hzSmall : ‖z‖ < S.stateRadius / 2 := by
      calc
        ‖z‖ ≤ ρ + ‖y₀ p‖ := by linarith
        _ ≤ S.stateRadius / 256 + 3 * S.stateRadius / 8 := by
          dsimp [ρ]
          exact add_le_add_right (hyb p hp) _
        _ < S.stateRadius / 2 := by nlinarith [S.stateRadius_positive]
    simpa [Ω, Metric.mem_ball, dist_zero_right] using hzSmall
  have hM : ∀ p ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ω, ‖G p τ y‖ ≤ M p τ := by
    intro p hp τ hτ y hy
    have hxbox := hxb p hp
    simp only [mixedFastOuterBox, mixedCoefficientBox, Set.mem_setOf_eq] at hxbox
    rcases hxbox with ⟨_, _, _, hη⟩
    have hη' : ‖(x p).2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius / 2 := hη
    have hstate : ‖y‖ < S.stateRadius / 2 := by
      simpa [Ω, Metric.mem_ball, dist_zero_right] using hy
    have hprof := hprofiles p hp τ hτ
    have hroom := hRsmall p hp τ hτ
    have hr : 0 < R p τ := by
      dsimp [R]
      exact mul_pos (mul_pos (by norm_num) haPos)
        (add_pos (Real.exp_pos _) (Real.exp_pos _))
    have hest := mixedFastField_estimates h hr hroom _ _ hprof.1 hprof.2 (x p).2.2.2
      hη' y y hstate hstate
    change ‖(w p * L p) * S.field.value _‖ ≤ M p τ
    rw [norm_mul]
    calc
      ‖w p * L p‖ * ‖S.field.value _‖ ≤
          ‖w p * L p‖ * (2 * S.field.bound * R p τ / S.profileRadius) :=
            mul_le_mul_of_nonneg_left hest.1 (norm_nonneg _)
      _ = M p τ := by simp [M]; ring
  have hK : ∀ p ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ω, ∀ y' ∈ Ω,
      ‖G p τ y - G p τ y'‖ ≤ K p τ * ‖y - y'‖ := by
    intro p hp τ hτ y hy y' hy'
    have hxbox := hxb p hp
    simp only [mixedFastOuterBox, mixedCoefficientBox, Set.mem_setOf_eq] at hxbox
    rcases hxbox with ⟨_, _, _, hη⟩
    have hη' : ‖(x p).2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius / 2 := hη
    have hstate : ‖y‖ < S.stateRadius / 2 := by
      simpa [Ω, Metric.mem_ball, dist_zero_right] using hy
    have hstate' : ‖y'‖ < S.stateRadius / 2 := by
      simpa [Ω, Metric.mem_ball, dist_zero_right] using hy'
    have hprof := hprofiles p hp τ hτ
    have hroom := hRsmall p hp τ hτ
    have hr : 0 < R p τ := by
      dsimp [R]
      exact mul_pos (mul_pos (by norm_num) haPos)
        (add_pos (Real.exp_pos _) (Real.exp_pos _))
    have hest := mixedFastField_estimates h hr hroom _ _ hprof.1 hprof.2 (x p).2.2.2
      hη' y y' hstate hstate'
    dsimp [G]
    rw [← mul_sub]
    rw [norm_mul]
    calc
      ‖w p * L p‖ * ‖S.field.value _ - S.field.value _‖ ≤
          ‖w p * L p‖ *
            (4 * S.field.bound * R p τ / (S.profileRadius * S.stateRadius) * ‖y - y'‖) :=
              mul_le_mul_of_nonneg_left hest.2 (norm_nonneg _)
      _ = K p τ * ‖y - y'‖ := by simp [K]; ring
  have hMi : ∀ p ∈ U, IntervalIntegrable (M p) volume 0 1 ∧
      ∫ τ in (0 : ℝ)..1, M p τ ≤ ρ := by
    intro p hp
    have hJcont : Continuous (fun τ => J p τ) := by
      dsimp [J, gamma]
      fun_prop
    have hJint : IntervalIntegrable (fun τ => J p τ) volume 0 1 := hJcont.intervalIntegrable 0 1
    have hnorm : ‖w p * L p‖ = ‖L p * w p‖ := by
      rw [norm_mul, norm_mul, mul_comm (‖w p‖) (‖L p‖)]
    have hMeq : M p = fun τ => cM * J p τ := by
      funext τ
      dsimp [M, R, J, cM]
      rw [hnorm]
      ring
    have hJeq : (∫ τ in (0 : ℝ)..1, J p τ) ≤ 64 / S.fastLower := by
      have hm := (hside p hp).2.2
      simpa [J, w, gamma] using hm
    have hcM : 0 ≤ cM := by
      dsimp [cM]
      exact div_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) haPos.le) S.field.bound_positive.le)
        S.profileRadius_positive.le
    refine ⟨?_, ?_⟩
    · rw [hMeq]
      exact hJint.const_mul cM
    · rw [hMeq, intervalIntegral.integral_const_mul]
      have haBound : a ≤ (S.stateRadius * S.profileRadius * S.fastLower /
          ((|S.field.bound| + 1) * ((S.left.count + S.right.count : ℕ) + 1))) / 65536 := by
        unfold a mixedFastPassageAmplitude
        simp only [mixedRoomData]
        exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      have hfrac : S.field.bound / (|S.field.bound| + 1) ≤ 1 := by
        apply (div_le_iff₀ (by positivity : 0 < |S.field.bound| + 1)).2
        have := abs_nonneg S.field.bound
        have := le_abs_self S.field.bound
        linarith
      have hn : 1 ≤ ((S.left.count + S.right.count : ℕ) + 1 : ℝ) := by
        exact_mod_cast (show 1 ≤ S.left.count + S.right.count + 1 by omega)
      let amax := (S.stateRadius * S.profileRadius * S.fastLower /
          ((|S.field.bound| + 1) * ((S.left.count + S.right.count : ℕ) + 1))) / 65536
      have haBound' : a ≤ amax := by simpa [amax] using haBound
      have hscale : 4 * a * S.field.bound ≤ 4 * amax * S.field.bound := by
        calc
          4 * a * S.field.bound = (4 * S.field.bound) * a := by ring
          _ ≤ (4 * S.field.bound) * amax :=
            mul_le_mul_of_nonneg_left haBound'
              (mul_nonneg (by norm_num) S.field.bound_positive.le)
          _ = 4 * amax * S.field.bound := by ring
      have hcMle : (4 * a * S.field.bound) / S.profileRadius ≤
          (4 * amax * S.field.bound) / S.profileRadius :=
        div_le_div_of_nonneg_right hscale S.profileRadius_positive.le
      have hMassConst : 0 ≤ 64 / S.fastLower :=
        div_nonneg (by norm_num) S.fastLower_positive.le
      have hNpos : 0 < ((S.left.count + S.right.count : ℕ) + 1 : ℝ) := by positivity
      have hBpos : 0 < |S.field.bound| + 1 := by positivity
      have hEq : (4 * amax * S.field.bound / S.profileRadius) *
          (64 / S.fastLower) = S.stateRadius / 256 *
            (S.field.bound / (|S.field.bound| + 1)) *
              (((S.left.count + S.right.count : ℕ) + 1 : ℝ)⁻¹) := by
        dsimp [amax]
        field_simp [S.profileRadius_positive.ne', S.fastLower_positive.ne', hBpos.ne', hNpos.ne']
        <;> ring
      have hNinv : (((S.left.count + S.right.count : ℕ) + 1 : ℝ)⁻¹) ≤ 1 :=
        inv_le_one_of_one_le₀ hn
      have hNinv_nonneg : 0 ≤ (((S.left.count + S.right.count : ℕ) + 1 : ℝ)⁻¹) :=
        inv_nonneg.mpr (by positivity)
      have hprod : S.field.bound / (|S.field.bound| + 1) *
          (((S.left.count + S.right.count : ℕ) + 1 : ℝ)⁻¹) ≤ 1 := by
        calc
          _ ≤ 1 * (((S.left.count + S.right.count : ℕ) + 1 : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right hfrac hNinv_nonneg
          _ ≤ 1 := by simpa using hNinv
      calc
        cM * (∫ τ in (0 : ℝ)..1, J p τ) ≤ cM * (64 / S.fastLower) :=
          mul_le_mul_of_nonneg_left hJeq hcM
        _ = (4 * a * S.field.bound / S.profileRadius) * (64 / S.fastLower) := by
          dsimp [cM]
        _ ≤ (4 * amax * S.field.bound / S.profileRadius) * (64 / S.fastLower) :=
          mul_le_mul_of_nonneg_right hcMle hMassConst
        _ = S.stateRadius / 256 *
            (S.field.bound / (|S.field.bound| + 1)) *
              (((S.left.count + S.right.count : ℕ) + 1 : ℝ)⁻¹) := hEq
        _ = (S.stateRadius / 256) *
            (S.field.bound / (|S.field.bound| + 1) *
              (((S.left.count + S.right.count : ℕ) + 1 : ℝ)⁻¹)) := by ring
        _ ≤ (S.stateRadius / 256) * 1 :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = S.stateRadius / 256 := by ring
        _ = ρ := by simp [ρ]
  have hKi : ∀ p ∈ U, IntervalIntegrable (K p) volume 0 1 ∧
      ∫ τ in (0 : ℝ)..1, K p τ ≤ 1 / 2 := by
    intro p hp
    have hJcont : Continuous (fun τ => J p τ) := by
      dsimp [J, gamma]
      fun_prop
    have hJint : IntervalIntegrable (fun τ => J p τ) volume 0 1 := hJcont.intervalIntegrable 0 1
    have hnorm : ‖w p * L p‖ = ‖L p * w p‖ := by
      rw [norm_mul, norm_mul, mul_comm (‖w p‖) (‖L p‖)]
    have hKeq : K p = fun τ => cK * J p τ := by
      funext τ
      dsimp [K, R, J, cK]
      rw [hnorm]
      ring
    have hJeq : (∫ τ in (0 : ℝ)..1, J p τ) ≤ 64 / S.fastLower := by
      have hm := (hside p hp).2.2
      simpa [J, w, gamma] using hm
    have hcK : 0 ≤ cK := by
      dsimp [cK]
      exact div_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) haPos.le) S.field.bound_positive.le)
        (mul_nonneg S.profileRadius_positive.le S.stateRadius_positive.le)
    refine ⟨?_, ?_⟩
    · rw [hKeq]
      exact hJint.const_mul cK
    · rw [hKeq, intervalIntegral.integral_const_mul]
      have haBound : a ≤ (S.stateRadius * S.profileRadius * S.fastLower /
          ((|S.field.bound| + 1) * ((S.left.count + S.right.count : ℕ) + 1))) / 65536 := by
        unfold a mixedFastPassageAmplitude
        simp only [mixedRoomData]
        exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      have hfrac : S.field.bound / (|S.field.bound| + 1) ≤ 1 := by
        apply (div_le_iff₀ (by positivity : 0 < |S.field.bound| + 1)).2
        have := abs_nonneg S.field.bound
        have := le_abs_self S.field.bound
        linarith
      have hn : 1 ≤ ((S.left.count + S.right.count : ℕ) + 1 : ℝ) := by
        exact_mod_cast (show 1 ≤ S.left.count + S.right.count + 1 by omega)
      let amax := (S.stateRadius * S.profileRadius * S.fastLower /
          ((|S.field.bound| + 1) * ((S.left.count + S.right.count : ℕ) + 1))) / 65536
      have haBound' : a ≤ amax := by simpa [amax] using haBound
      have hscale : 8 * a * S.field.bound ≤ 8 * amax * S.field.bound := by
        calc
          8 * a * S.field.bound = (8 * S.field.bound) * a := by ring
          _ ≤ (8 * S.field.bound) * amax :=
            mul_le_mul_of_nonneg_left haBound'
              (mul_nonneg (by norm_num) S.field.bound_positive.le)
          _ = 8 * amax * S.field.bound := by ring
      have hcKle : (8 * a * S.field.bound) / (S.profileRadius * S.stateRadius) ≤
          (8 * amax * S.field.bound) / (S.profileRadius * S.stateRadius) :=
        div_le_div_of_nonneg_right hscale
          (mul_nonneg S.profileRadius_positive.le S.stateRadius_positive.le)
      have hMassConst : 0 ≤ 64 / S.fastLower :=
        div_nonneg (by norm_num) S.fastLower_positive.le
      have hNpos : 0 < ((S.left.count + S.right.count : ℕ) + 1 : ℝ) := by positivity
      have hBpos : 0 < |S.field.bound| + 1 := by positivity
      have hEq : (8 * amax * S.field.bound / (S.profileRadius * S.stateRadius)) *
          (64 / S.fastLower) = (1 / 128) *
            (S.field.bound / (|S.field.bound| + 1)) *
              (((S.left.count + S.right.count : ℕ) + 1 : ℝ)⁻¹) := by
        dsimp [amax]
        field_simp [S.profileRadius_positive.ne', S.stateRadius_positive.ne',
          S.fastLower_positive.ne', hBpos.ne', hNpos.ne']
        <;> ring
      have hNinv : (((S.left.count + S.right.count : ℕ) + 1 : ℝ)⁻¹) ≤ 1 :=
        inv_le_one_of_one_le₀ hn
      have hNinv_nonneg : 0 ≤ (((S.left.count + S.right.count : ℕ) + 1 : ℝ)⁻¹) :=
        inv_nonneg.mpr (by positivity)
      have hprod : S.field.bound / (|S.field.bound| + 1) *
          (((S.left.count + S.right.count : ℕ) + 1 : ℝ)⁻¹) ≤ 1 := by
        calc
          _ ≤ 1 * (((S.left.count + S.right.count : ℕ) + 1 : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right hfrac hNinv_nonneg
          _ ≤ 1 := by simpa using hNinv
      calc
        cK * (∫ τ in (0 : ℝ)..1, J p τ) ≤ cK * (64 / S.fastLower) :=
          mul_le_mul_of_nonneg_left hJeq hcK
        _ = (8 * a * S.field.bound / (S.profileRadius * S.stateRadius)) *
              (64 / S.fastLower) := by dsimp [cK]
        _ ≤ (8 * amax * S.field.bound / (S.profileRadius * S.stateRadius)) *
              (64 / S.fastLower) := mul_le_mul_of_nonneg_right hcKle hMassConst
        _ = (1 / 128) *
            (S.field.bound / (|S.field.bound| + 1)) *
              (((S.left.count + S.right.count : ℕ) + 1 : ℝ)⁻¹) := hEq
        _ = (1 / 128) *
            (S.field.bound / (|S.field.bound| + 1) *
              (((S.left.count + S.right.count : ℕ) + 1 : ℝ)⁻¹)) := by ring
        _ ≤ (1 / 128) * 1 := mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ = 1 / 128 := by ring
        _ ≤ 1 / 2 := by norm_num
  obtain ⟨u, hua, huc, huvolterra, -⟩ :=
    exists_analytic_propagated_volterra hU hΩ hy₀ hlam hlamre hGa hGc hρ hball hM hK hMi hKi
  refine ⟨u, hua, huc, ?_⟩
  intro p hp
  have hstart := (huvolterra p hp 0 ⟨le_rfl, zero_le_one⟩).2
  refine ⟨?_, ?_⟩
  · simpa using hstart
  · intro τ hτ
    have hvol := huvolterra p hp τ hτ
    have hexp : ‖Complex.exp (-(lam p * τ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal, ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      exact neg_nonpos.mpr (mul_nonneg (hlamre p hp) hτ.1)
    have hfree : ‖Complex.exp (-(lam p * τ)) * y₀ p‖ ≤ ‖y₀ p‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hexp
    have huNorm : ‖u p τ‖ ≤ ‖y₀ p‖ + ρ := by
      calc
        ‖u p τ‖ = ‖(u p τ - Complex.exp (-(lam p * τ)) * y₀ p) +
            Complex.exp (-(lam p * τ)) * y₀ p‖ := by congr 1; ring
        _ ≤ ‖u p τ - Complex.exp (-(lam p * τ)) * y₀ p‖ +
            ‖Complex.exp (-(lam p * τ)) * y₀ p‖ := norm_add_le _ _
        _ ≤ ρ + ‖y₀ p‖ := add_le_add hvol.1 hfree
        _ = ‖y₀ p‖ + ρ := by ring
    have huΩ : ∀ t ∈ Icc (0 : ℝ) 1, u p t ∈ Ω := by
      intro t ht
      apply hball p hp t ht
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (huvolterra p hp t ht).1
    have huPath : ContinuousOn (fun t : ℝ => u p t) (Icc 0 1) := by
      have hmap : ContinuousOn (fun t : ℝ => (p, t)) (Icc 0 1) :=
        continuousOn_const.prodMk continuousOn_id
      have hmaps : MapsTo (fun t : ℝ => (p, t)) (Icc 0 1) (U ×ˢ Icc 0 1) := by
        intro t ht
        exact ⟨hp, ht⟩
      exact huc.comp hmap hmaps
    have hgPath : ContinuousOn (fun t : ℝ => G p t (u p t)) (Icc 0 1) := by
      have hmap : ContinuousOn (fun t : ℝ => (p, (t, u p t))) (Icc 0 1) :=
        continuousOn_const.prodMk (continuousOn_id.prodMk huPath)
      have hmaps : MapsTo (fun t : ℝ => (p, (t, u p t))) (Icc 0 1)
          (U ×ˢ (Icc 0 1 ×ˢ Ω)) := by
        intro t ht
        exact ⟨hp, ht, huΩ t ht⟩
      exact hGc.comp hmap hmaps
    have huEq : ∀ t ∈ Icc (0 : ℝ) 1,
        u p t = Complex.exp (-(lam p * t)) * y₀ p +
          ∫ s in (0 : ℝ)..t, Complex.exp (-(lam p * (t - s))) * G p s (u p s) := by
      intro t ht
      exact (huvolterra p hp t ht).2
    have hderiv := mixedSide_solution_hasDerivWithinAt (lam := lam p) (y := y₀ p)
      (g := fun t => G p t (u p t)) (u := fun t => u p t) hgPath huEq hτ
    refine ⟨?_, ?_⟩
    · calc
        ‖u p τ‖ ≤ ‖y₀ p‖ + ρ := huNorm
        _ ≤ ‖y₀ p‖ + S.stateRadius / 64 := by
          dsimp [ρ]
          nlinarith [S.stateRadius_positive]
    · convert hderiv using 1 <;> simp [lam, G, w, gamma, mixedFastFieldC] <;> ring

end Hilbert16.MixedLayers
