import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditivePrimitives.ParametricJets
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
/-! # Primitives on star-shaped domains with analytic parameters -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set MeasureTheory

/- Proof sketch. Put `F p w := ∫ τ in (0:ℝ)..1, f p (s + τ * (w - s)) * (w - s)`;
`F p s = 0` since the integrand vanishes. Analyticity: transport `E × ℂ` to
`Fin n → ℂ` by a continuous ℂ-linear equivalence (`Module.finBasis ℂ (E × ℂ)).equivFunL`,
as in `exists_analytic_volterra`), and apply `ParamAnalytic.analyticOnNhd_integral`
on `[0, 1]`: for each `τ` the integrand is analytic on `V ×ˢ W` (composition with the
affine map `(p, w) ↦ (p, s + τ (w - s))`, which maps `V ×ˢ W` into itself by `hstar`),
and it is jointly continuous on `Icc 0 1 ×ˢ (V ×ˢ W)`. Derivative: for fixed `p ∈ V`,
differentiate under the integral sign (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`
on a small closed ball about `w` whose star hull stays in a compact subset of `W`, or
via `ParamAnalytic.coordDeriv_integral_jet`); the derivative of the integrand in `w` is
`τ * (w - s) * f' + f = d/dτ (τ * f p (s + τ (w - s)))`, so by
`intervalIntegral.integral_eq_sub_of_hasDerivAt` the derivative is `f p w`. -/
/-- On a domain star-shaped about `s`, a function analytic jointly with
parameters has a primitive in the last variable vanishing at `s`, analytic
jointly with the parameters. -/
theorem exists_star_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {V : Set E} (hV : IsOpen V) {W : Set ℂ} (hW : IsOpen W)
    {s : ℂ} (hs : s ∈ W) (hstar : ∀ w ∈ W, ∀ τ ∈ Icc (0 : ℝ) 1, s + (τ : ℂ) * (w - s) ∈ W)
    {f : E → ℂ → ℂ} (hf : AnalyticOnNhd ℂ (fun y : E × ℂ => f y.1 y.2) (V ×ˢ W)) :
    ∃ F : E → ℂ → ℂ, AnalyticOnNhd ℂ (fun y : E × ℂ => F y.1 y.2) (V ×ˢ W) ∧
      (∀ p ∈ V, ∀ w ∈ W, HasDerivAt (F p) (f p w) w) ∧ ∀ p ∈ V, F p s = 0 := by
  classical
  let n : ℕ := Module.finrank ℂ (E × ℂ)
  let e : (E × ℂ) ≃L[ℂ] (Fin n → ℂ) := (Module.finBasis ℂ (E × ℂ)).equivFunL
  let T : Set (E × ℂ) := V ×ˢ W
  let U : Set (Fin n → ℂ) := e.symm ⁻¹' T
  have hTopen : IsOpen T := hV.prod hW
  have hUopen : IsOpen U := hTopen.preimage e.symm.continuous
  let Φ (τ : ℝ) (x : E × ℂ) : E × ℂ := (x.1, s + (τ : ℂ) * (x.2 - s))
  let G : ℝ → (Fin n → ℂ) → ℂ := fun τ z =>
    f (e.symm z).1 (Φ τ (e.symm z)).2 * ((e.symm z).2 - s)
  let A : (Fin n → ℂ) → ℂ := fun z => intervalIntegral (fun τ => G τ z) 0 1 volume
  let F : E → ℂ → ℂ := fun p w => A (e (p, w))
  have hΦ_affine (τ : ℝ) :
      Φ τ = fun x =>
        ((ContinuousLinearMap.id ℂ E).prodMap
          ((τ : ℂ) • ContinuousLinearMap.id ℂ ℂ)) x + (0, (1 - (τ : ℂ)) * s) := by
    funext x
    rcases x with ⟨p, w⟩
    simp [Φ]
    ring
  have hProj : AnalyticOnNhd ℂ (fun x : E × ℂ => x.2 - s) T := by
    exact ((ContinuousLinearMap.snd ℂ E ℂ).analyticOnNhd T).sub analyticOnNhd_const
  have hG : Hilbert16.AdditivePrimitives.ParamAnalytic U G 0 1 := by
    constructor
    · intro τ hτ
      let L : (E × ℂ) →L[ℂ] (E × ℂ) :=
        (ContinuousLinearMap.id ℂ E).prodMap ((τ : ℂ) • ContinuousLinearMap.id ℂ ℂ)
      have hL : AnalyticOnNhd ℂ (fun x : E × ℂ => L x) T := L.analyticOnNhd T
      have hΦa : AnalyticOnNhd ℂ (Φ τ) T := by
        rw [hΦ_affine τ]
        exact hL.add analyticOnNhd_const
      have hmaps : ∀ x ∈ T, Φ τ x ∈ T := by
        rintro ⟨p, w⟩ ⟨hp, hw⟩
        exact ⟨hp, hstar w hw τ hτ⟩
      have hcomp := hf.comp hΦa hmaps
      have hwhole : AnalyticOnNhd ℂ
          (fun x : E × ℂ => f (Φ τ x).1 (Φ τ x).2 * (x.2 - s)) T := by
        simpa using hcomp.mul hProj
      have hcoord := hwhole.compContinuousLinearMap
        (u := e.symm.toContinuousLinearMap)
      have hset : (e.symm.toContinuousLinearMap) ⁻¹' T = U := rfl
      rw [hset] at hcoord
      simpa [G, Φ, Function.comp_def] using hcoord
    · have hxs : Continuous fun q : ℝ × (Fin n → ℂ) => e.symm q.2 :=
        e.symm.continuous.comp continuous_snd
      have hτc : Continuous fun q : ℝ × (Fin n → ℂ) => (q.1 : ℂ) :=
        Complex.continuous_ofReal.comp continuous_fst
      have hwc : Continuous fun q : ℝ × (Fin n → ℂ) => (e.symm q.2).2 :=
        continuous_snd.comp hxs
      let arg : ℝ × (Fin n → ℂ) → E × ℂ := fun q =>
        ((e.symm q.2).1, s + (q.1 : ℂ) * ((e.symm q.2).2 - s))
      have hArg : Continuous arg := by
        exact (continuous_fst.comp hxs).prodMk
          (continuous_const.add (hτc.mul (hwc.sub continuous_const)))
      have hfac : Continuous fun q : ℝ × (Fin n → ℂ) => (e.symm q.2).2 - s :=
        hwc.sub continuous_const
      have hmaps : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ U,
          arg q ∈ T := by
        rintro ⟨τ, z⟩ ⟨hτ, hz⟩
        have hx : e.symm z ∈ T := hz
        exact ⟨hx.1, hstar _ hx.2 τ hτ⟩
      have hbase : ContinuousOn (fun q : ℝ × (Fin n → ℂ) =>
          f (arg q).1 (arg q).2) (Icc (0 : ℝ) 1 ×ˢ U) :=
        hf.continuousOn.comp hArg.continuousOn hmaps
      change ContinuousOn (fun q : ℝ × (Fin n → ℂ) => G q.1 q.2)
        (Icc (0 : ℝ) 1 ×ˢ U)
      apply (hbase.mul hfac.continuousOn).congr
      intro q hq
      simp [G, arg, Φ]
  have hAanalytic : AnalyticOnNhd ℂ A U := by
    simpa [A] using hG.analyticOnNhd_integral hUopen (by norm_num)
  have hAanalyticT : AnalyticOnNhd ℂ (fun x : E × ℂ => A (e x)) T := by
    intro x hx
    have hxU : e x ∈ U := by
      change e.symm (e x) ∈ T
      simpa using hx
    have hcomp := (hAanalytic (e x) hxU).comp
      ((e.toContinuousLinearMap).analyticOnNhd T x hx)
    simpa [A, Function.comp_def] using hcomp
  refine ⟨F, ?_, ?_, ?_⟩
  · simpa [F] using hAanalyticT
  · intro p hp w hw
    let z : Fin n → ℂ := e (p, w)
    have hzU : z ∈ U := by
      change e.symm (e (p, w)) ∈ T
      simpa [T] using And.intro hp hw
    obtain ⟨hD0, hintD0⟩ := hG.hasFDerivAt_integral_jet hUopen (by norm_num)
      (word := []) (z₀ := z) hzU
    have hD : HasFDerivAt A
        (intervalIntegral (fun τ => fderiv ℂ (G τ) z) 0 1 volume) z := by
      simpa [A, Hilbert16.Blueprint.Elimination.complexProfileJet] using hD0
    have hintD : IntervalIntegrable (fun τ => fderiv ℂ (G τ) z) volume 0 1 := by
      simpa [Hilbert16.Blueprint.Elimination.complexProfileJet] using hintD0
    have hpair : HasDerivAt (fun v : ℂ => (p, v)) (0, (1 : ℂ)) w := by
      simpa using (hasDerivAt_const w p).prodMk (hasDerivAt_id w)
    have hline : HasDerivAt (fun v : ℂ => e (p, v)) (e (0, (1 : ℂ))) w := by
      have h := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt w hpair
      simpa [Function.comp_def] using h
    have htotal := hD.comp_hasDerivAt w hline
    have hslice : AnalyticOnNhd ℂ (fun v : ℂ => f p v) W := by
      intro v hv
      have hmap : AnalyticAt ℂ (fun u : ℂ => (p, u)) v :=
        (analyticAt_const (v := p) (x := v)).prod analyticAt_id
      have hpairmem : (p, v) ∈ T := by simpa [T] using And.intro hp hv
      simpa [Function.comp_def] using (hf (p, v) hpairmem).comp hmap
    let D : ℝ → ℂ := fun τ =>
      f p (s + (τ : ℂ) * (w - s)) +
        (τ : ℂ) * deriv (fun u : ℂ => f p u) (s + (τ : ℂ) * (w - s)) * (w - s)
    have hpathCont : ContinuousOn
        (fun τ : ℝ => s + (τ : ℂ) * (w - s)) (Icc (0 : ℝ) 1) := by
      exact continuous_const.continuousOn.add
        (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
    have hpathMem : ∀ τ ∈ Icc (0 : ℝ) 1, s + (τ : ℂ) * (w - s) ∈ W :=
      fun τ hτ => hstar w hw τ hτ
    have hfcont : ContinuousOn (fun τ : ℝ => f p (s + (τ : ℂ) * (w - s)))
        (Icc (0 : ℝ) 1) := hslice.continuousOn.comp hpathCont hpathMem
    have hderivSlice : ContinuousOn (fun u : ℂ => deriv (fun v : ℂ => f p v) u) W := by
      have hfd : ContinuousOn (fun u : ℂ => fderiv ℂ (fun v : ℂ => f p v) u) W :=
        hslice.fderiv.continuousOn
      change ContinuousOn (fun u : ℂ => fderiv ℂ (fun v : ℂ => f p v) u (1 : ℂ)) W
      exact hfd.clm_apply
        (continuousOn_const : ContinuousOn (fun _ : ℂ => (1 : ℂ)) W)
    have hderivcont : ContinuousOn
        (fun τ : ℝ => deriv (fun u : ℂ => f p u) (s + (τ : ℂ) * (w - s)))
        (Icc (0 : ℝ) 1) := hderivSlice.comp hpathCont hpathMem
    have hDcont : ContinuousOn D (Icc (0 : ℝ) 1) := by
      dsimp [D]
      exact hfcont.add
        ((Complex.continuous_ofReal.continuousOn.mul hderivcont).mul continuousOn_const)
    have hDint : IntervalIntegrable D volume 0 1 :=
      hDcont.intervalIntegrable_of_Icc (by norm_num)
    have hHderiv : ∀ τ ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t : ℂ) * f p (s + (t : ℂ) * (w - s))) (D τ) τ := by
      intro τ hτ
      let xτ : ℂ := s + (τ : ℂ) * (w - s)
      have hxτ : xτ ∈ W := hpathMem τ hτ
      have hfp : HasDerivAt (fun u : ℂ => f p u)
          (deriv (fun u : ℂ => f p u) xτ) xτ :=
        (hslice xτ hxτ).differentiableAt.hasDerivAt
      have hlineC : HasDerivAt (fun u : ℂ => s + u * (w - s)) (w - s) (τ : ℂ) := by
        simpa using ((hasDerivAt_id (τ : ℂ)).mul_const (w - s)).const_add s
      have hcomp := hfp.comp (τ : ℂ) hlineC
      have houter := (hasDerivAt_id (τ : ℂ)).mul hcomp
      have hreal := houter.comp_ofReal
      have hDτ : D τ = f p xτ +
          (τ : ℂ) * deriv (fun u : ℂ => f p u) xτ * (w - s) := by
        simp [D, xτ]
      rw [hDτ]
      simpa [Function.comp_def, xτ, mul_assoc, mul_comm, mul_left_comm, add_comm] using hreal
    have hHderiv' : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t : ℂ) * f p (s + (t : ℂ) * (w - s))) (D τ) τ := by
      intro τ hτ
      apply hHderiv τ
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hτ
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hHderiv' hDint
    have hcoord : ∀ τ ∈ Icc (0 : ℝ) 1,
        (fderiv ℂ (G τ) z) (e (0, (1 : ℂ))) = D τ := by
      intro τ hτ
      have hcomplex : HasDerivAt (fun v : ℂ => G τ (e (p, v)))
          ((fderiv ℂ (G τ) z) (e (0, (1 : ℂ))) ) w := by
        have h := (hG.analytic τ hτ z hzU).differentiableAt.hasFDerivAt
          |>.comp_hasDerivAt w hline
        simpa [z, Function.comp_def] using h
      let xτ : ℂ := s + (τ : ℂ) * (w - s)
      have hxτ : xτ ∈ W := hpathMem τ hτ
      have hfp : HasDerivAt (fun u : ℂ => f p u)
          (deriv (fun u : ℂ => f p u) xτ) xτ :=
        (hslice xτ hxτ).differentiableAt.hasDerivAt
      have harg : HasDerivAt (fun v : ℂ => s + (τ : ℂ) * (v - s))
          (τ : ℂ) w := by
        simpa [mul_comm] using
          (((hasDerivAt_id w).sub_const s).const_mul (τ : ℂ)).const_add s
      have hcomp := hfp.comp w harg
      have hmul := hcomp.mul ((hasDerivAt_id w).sub_const s)
      have hscalar : HasDerivAt
          ((fun v : ℂ => v - s) * (fun v : ℂ => f p (s + (τ : ℂ) * (v - s))))
          (D τ) w := by
        simpa [D, xτ, Function.comp_def, mul_assoc, mul_comm, mul_left_comm, add_comm] using hmul
      have hGform : (fun v : ℂ => G τ (e (p, v))) =
          ((fun v : ℂ => v - s) * (fun v : ℂ => f p (s + (τ : ℂ) * (v - s)))) := by
        funext v
        simp [G, Φ]
        ring
      exact (hcomplex.congr_of_eventuallyEq
        (Filter.Eventually.of_forall (fun v => (congrFun hGform v).symm))).unique hscalar
    have hintegrand : intervalIntegral (fun τ => (fderiv ℂ (G τ) z) (e (0, (1 : ℂ))))
        0 1 volume = intervalIntegral D 0 1 volume := by
      apply intervalIntegral.integral_congr
      intro τ hτ
      apply hcoord τ
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hτ
    have hDvalue : intervalIntegral D 0 1 volume = f p w := by
      rw [hFTC]
      simp
    have hfinal :
        (intervalIntegral (fun τ => fderiv ℂ (G τ) z) 0 1 volume) (e (0, (1 : ℂ))) =
          f p w := by
      rw [ContinuousLinearMap.intervalIntegral_apply hintD (e (0, (1 : ℂ)))]
      rw [hintegrand, hDvalue]
    rw [hfinal] at htotal
    simpa [F, A, Function.comp_def] using htotal
  · intro p hp
    simp [F, A, G, Φ]

end Hilbert16.AdditiveA
