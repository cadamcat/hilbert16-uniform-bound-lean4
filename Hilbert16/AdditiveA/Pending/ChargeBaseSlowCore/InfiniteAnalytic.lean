import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Factors
import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Analyticity of the infinite-anchor coefficients built from the factors -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers (smallTaylorCoeff)
open scoped BigOperators

namespace SlowChargeFactors

variable {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
  {F : ℂ → ℂ → ComplexSpace a → ℂ}

/-- The iterated derivative in the second argument of a function of two arguments equals the
restriction of the full iterated derivative to directions that do not move the first argument,
at a point where the function is analytic on an open set. -/
private theorem iteratedFDeriv_slice_eq {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {H : P × E → ℂ} {U : Set (P × E)}
    (hU : IsOpen U) (hH : AnalyticOnNhd ℂ H U) (m : ℕ) {X : P} {y : E} (hXy : (X, y) ∈ U) :
    iteratedFDeriv ℂ m (fun p : E => H (X, p)) y =
      (iteratedFDeriv ℂ m H (X, y)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℂ P E) := by
  set c : P × E := (X, 0) with hc
  set g : E →L[ℂ] P × E := ContinuousLinearMap.inr ℂ P E with hg
  set S : Set (P × E) := (fun z => c + z) ⁻¹' U with hS
  have hSo : IsOpen S := hU.preimage (continuous_const.add continuous_id)
  have hgS : IsOpen (g ⁻¹' S) := hSo.preimage g.continuous
  have hy : g y ∈ S := by
    show c + g y ∈ U
    simpa [hc, hg] using hXy
  have hyg : y ∈ g ⁻¹' S := hy
  have hf : ContDiffOn ℂ m (fun z => H (c + z)) S :=
    (hH.contDiffOn hU.uniqueDiffOn).comp (contDiff_const.add contDiff_id).contDiffOn
      (fun z hz => hz)
  have hmain := ContinuousLinearMap.iteratedFDerivWithin_comp_right g hf hSo.uniqueDiffOn
    hgS.uniqueDiffOn hy le_rfl
  have hfun : (fun p : E => H (X, p)) = (fun z => H (c + z)) ∘ g := by
    funext p
    simp [hc, hg]
  have hcy : c + g y = (X, y) := by simp [hc, hg]
  rw [hfun, ← iteratedFDerivWithin_of_isOpen m hgS hyg, hmain,
    iteratedFDerivWithin_of_isOpen m hSo hy, iteratedFDeriv_comp_add_left, hcy]

/-- The infinite-anchor profile coefficients are analytic in the inner clock, the other small
arguments and the bounded arguments.
Proof sketch: `innerInfinite` is analytic on `inner ×ˢ room` (`Φ.innerInfinite_analytic`). For the Taylor
coefficient `smallTaylorCoeff (outerSlice jQ q ζ') (0, w) β`: it is `iteratedFDeriv ℂ m H (q, ζ', 0, w)` applied
to directions `(0, 0, e_t, 0)` divided by `β!`, where `H (q, ζ', u, w) := outer jQ q ![u 0, u 1, ζ' 0, ζ' 1, ζ' 2] w`
is analytic near every such point (`Φ.outer_analytic`; `![0, 0, ζ']` lies in `ball 0 (2 r)` for `ζ' ∈ ball 0 (2 r)`,
`0 < r`); the partial iterated derivative is the full one restricted to the slice (`iteratedFDeriv` of the
composition with the affine map `u ↦ (q, ζ', u, w)`), and `AnalyticAt.iteratedFDeriv` gives analyticity in all
arguments. Source: `06-additive.tex:783–787,1018–1020`. -/
theorem infiniteCoeff_analytic (hr : 0 < r) (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F)
    (jQ : ℕ) (α : Fin 2 → ℕ) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => Φ.infiniteCoeff jQ α p.1 p.2.1 p.2.2)
      (additiveInnerRoom θ₀ α₀ upper ×ˢ Metric.ball 0 (2 * r) ×ˢ room) := by
  -- joint function of the parameters `X = (q, ζ', w)` and of the slice variables `p = (u, w')`
  set H : (ℂ × (Fin 3 → ℂ) × ComplexSpace a) × ((Fin 2 → ℂ) × ComplexSpace a) → ℂ :=
    fun z => Φ.outer jQ z.1.1 ![z.2.1 0, z.2.1 1, z.1.2.1 0, z.1.2.1 1, z.1.2.1 2] z.2.2
    with hH_def
  set U : Set ((ℂ × (Fin 3 → ℂ) × ComplexSpace a) × ((Fin 2 → ℂ) × ComplexSpace a)) :=
    {z | AnalyticAt ℂ H z} with hU_def
  have hU : IsOpen U := isOpen_analyticAt ℂ H
  have hHU : AnalyticOnNhd ℂ H U := fun z hz => hz
  set Λ : (ℂ × (Fin 3 → ℂ) × ComplexSpace a) →
      (ℂ × (Fin 3 → ℂ) × ComplexSpace a) × ((Fin 2 → ℂ) × ComplexSpace a) :=
    fun X => (X, (0, X.2.2)) with hΛ_def
  have hΛa : ∀ X : ℂ × (Fin 3 → ℂ) × ComplexSpace a, AnalyticAt ℂ Λ X := by
    intro X
    exact AnalyticAt.prod analyticAt_id
      (AnalyticAt.prod analyticAt_const (analyticAt_snd.comp analyticAt_snd))
  set L : (ℂ × (Fin 3 → ℂ) × ComplexSpace a) × ((Fin 2 → ℂ) × ComplexSpace a) →
      ℂ × (Fin 5 → ℂ) × ComplexSpace a :=
    fun z => (z.1.1, ![z.2.1 0, z.2.1 1, z.1.2.1 0, z.1.2.1 1, z.1.2.1 2], z.2.2) with hL_def
  have hLa : ∀ z0, AnalyticAt ℂ L z0 := by
    intro z0
    have hc2 : ∀ j : Fin 2, AnalyticAt ℂ (fun z : (ℂ × (Fin 3 → ℂ) × ComplexSpace a) ×
        ((Fin 2 → ℂ) × ComplexSpace a) => z.2.1 j) z0 := fun j =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j).analyticAt _).comp
        (analyticAt_fst.comp analyticAt_snd)
    have hc3 : ∀ j : Fin 3, AnalyticAt ℂ (fun z : (ℂ × (Fin 3 → ℂ) × ComplexSpace a) ×
        ((Fin 2 → ℂ) × ComplexSpace a) => z.1.2.1 j) z0 := fun j =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).analyticAt _).comp
        (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst))
    have hvec : AnalyticAt ℂ (fun z : (ℂ × (Fin 3 → ℂ) × ComplexSpace a) ×
        ((Fin 2 → ℂ) × ComplexSpace a) =>
        (![z.2.1 0, z.2.1 1, z.1.2.1 0, z.1.2.1 1, z.1.2.1 2] : Fin 5 → ℂ)) z0 := by
      have hpi := AnalyticAt.pi (𝕜 := ℂ) (e := z0)
        (f := ![fun z : (ℂ × (Fin 3 → ℂ) × ComplexSpace a) × ((Fin 2 → ℂ) × ComplexSpace a) =>
            z.2.1 0, fun z => z.2.1 1, fun z => z.1.2.1 0, fun z => z.1.2.1 1, fun z => z.1.2.1 2])
        (by
          intro i
          fin_cases i
          · exact hc2 0
          · exact hc2 1
          · exact hc3 0
          · exact hc3 1
          · exact hc3 2)
      convert hpi using 1
      funext z
      ext i
      fin_cases i <;> rfl
    exact AnalyticAt.prod (analyticAt_fst.comp analyticAt_fst)
      (AnalyticAt.prod hvec (analyticAt_snd.comp analyticAt_snd))
  have hΛU : ∀ X : ℂ × (Fin 3 → ℂ) × ComplexSpace a,
      X ∈ additiveInnerRoom θ₀ α₀ upper ×ˢ Metric.ball 0 (2 * r) ×ˢ room → Λ X ∈ U := by
    rintro X ⟨hq, hζ, hw⟩
    have hζ' : ∀ j : Fin 3, ‖X.2.1 j‖ < 2 * r := fun j =>
      (norm_le_pi_norm X.2.1 j).trans_lt (mem_ball_zero_iff.mp hζ)
    have h5 : (![(0 : ℂ), 0, X.2.1 0, X.2.1 1, X.2.1 2] : Fin 5 → ℂ) ∈
        Metric.ball (0 : Fin 5 → ℂ) (2 * r) := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff (by linarith)]
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, norm_zero]; linarith
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, norm_zero]; linarith
      · simpa using hζ' 0
      · simpa using hζ' 1
      · simpa using hζ' 2
    have hG := Φ.outer_analytic jQ (X.1, ![(0 : ℂ), 0, X.2.1 0, X.2.1 1, X.2.1 2], X.2.2)
      (show (X.1, ![(0 : ℂ), 0, X.2.1 0, X.2.1 1, X.2.1 2], X.2.2) ∈
        additiveInnerRoom θ₀ α₀ upper ×ˢ Metric.ball 0 (2 * r) ×ˢ room from ⟨hq, h5, hw⟩)
    exact hG.comp (f := L) (x := Λ X) (hLa (Λ X))
  -- the Taylor coefficient is a restricted iterated derivative of `H`
  have hterm : ∀ (β : Fin 2 → ℕ) (X0 : ℂ × (Fin 3 → ℂ) × ComplexSpace a), Λ X0 ∈ U →
      AnalyticAt ℂ (fun X : ℂ × (Fin 3 → ℂ) × ComplexSpace a =>
        smallTaylorCoeff (Φ.outerSlice jQ X.1 X.2.1) (0, X.2.2) β) X0 := by
    intro β X0 hX0
    have hEq : ∀ X : ℂ × (Fin 3 → ℂ) × ComplexSpace a, Λ X ∈ U →
        smallTaylorCoeff (Φ.outerSlice jQ X.1 X.2.1) (0, X.2.2) β =
          (ContinuousMultilinearMap.apply ℂ
              (fun _ : Fin (Hilbert16.OneRateLayers.multiIndexList β).length =>
                (ℂ × (Fin 3 → ℂ) × ComplexSpace a) × ((Fin 2 → ℂ) × ComplexSpace a)) ℂ
              (fun r => ((0 : ℂ × (Fin 3 → ℂ) × ComplexSpace a),
                ((Pi.single ((Hilbert16.OneRateLayers.multiIndexList β).get r) 1 : Fin 2 → ℂ),
                  (0 : ComplexSpace a)))))
            (iteratedFDeriv ℂ (Hilbert16.OneRateLayers.multiIndexList β).length H (Λ X)) *
            (∏ t, ((β t).factorial : ℂ))⁻¹ := by
      intro X hX
      have hfun : Φ.outerSlice jQ X.1 X.2.1 = fun p => H (X, p) := rfl
      unfold smallTaylorCoeff
      rw [hfun, iteratedFDeriv_slice_eq hU hHU _ (X := X) (y := (0, X.2.2)) hX, div_eq_mul_inv]
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousLinearMap.inr_apply, ContinuousMultilinearMap.apply_apply, hΛ_def]
    have hA1 : AnalyticAt ℂ (fun X : ℂ × (Fin 3 → ℂ) × ComplexSpace a =>
        iteratedFDeriv ℂ (Hilbert16.OneRateLayers.multiIndexList β).length H (Λ X)) X0 :=
      AnalyticAt.comp (hHU.iteratedFDeriv _ (Λ X0) hX0) (hΛa X0)
    have hA2 := ((ContinuousLinearMap.analyticAt (ContinuousMultilinearMap.apply ℂ
        (fun _ : Fin (Hilbert16.OneRateLayers.multiIndexList β).length =>
          (ℂ × (Fin 3 → ℂ) × ComplexSpace a) × ((Fin 2 → ℂ) × ComplexSpace a)) ℂ
        (fun r => ((0 : ℂ × (Fin 3 → ℂ) × ComplexSpace a),
          ((Pi.single ((Hilbert16.OneRateLayers.multiIndexList β).get r) 1 : Fin 2 → ℂ),
            (0 : ComplexSpace a))))) _)).comp hA1
    have hA3 := hA2.mul (analyticAt_const (v := (∏ t, ((β t).factorial : ℂ))⁻¹))
    refine hA3.congr ?_
    filter_upwards [(hΛa X0).continuousAt.preimage_mem_nhds (hU.mem_nhds hX0)] with X hX
    exact (hEq X hX).symm
  intro X0 hX0
  have hΛ0 := hΛU X0 hX0
  unfold SlowChargeFactors.infiniteCoeff
  refine Finset.analyticAt_fun_sum _ (fun i _ => ?_)
  refine AnalyticAt.mul (hterm ![i, α 1] X0 hΛ0) ?_
  have hI := Φ.innerInfinite_analytic (α 0 - i) (X0.1, X0.2.2) ⟨hX0.1, hX0.2.2⟩
  exact hI.comp (f := fun X : ℂ × (Fin 3 → ℂ) × ComplexSpace a => (X.1, X.2.2)) (x := X0)
    (AnalyticAt.prod analyticAt_fst (analyticAt_snd.comp analyticAt_snd))

end SlowChargeFactors

end Hilbert16.AdditiveA
