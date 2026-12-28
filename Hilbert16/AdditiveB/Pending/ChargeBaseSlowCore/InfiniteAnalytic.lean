import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Terms
import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Analyticity of the infinite-anchor coefficients of a slow expansion -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom SlowChargeInner chargeArguments chargeSeries
  chargeProfileSum)
open Hilbert16.OneRateLayers (smallTaylorCoeff)
open scoped BigOperators

namespace SlowChargeExpansion

variable {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}

/-- A finite sum of the form `∑_{l < N} c l * 0 ^ l` with `N > 0` is the constant term `c 0`. -/
private theorem sum_range_mul_zero_pow_eq (N : ℕ) (hN : 0 < N) (c : ℕ → ℂ) :
    ∑ l ∈ Finset.range N, c l * (0 : ℂ) ^ l = c 0 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp

/-- The iterated derivative in the second argument of a function of two arguments equals the
restriction of the full iterated derivative to directions that do not move the first argument,
at a point where the function is analytic on an open set. -/
private theorem iteratedFDeriv_slice_joint {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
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

/-- One term of the infinite-anchor coefficients is analytic in the inner clock, the other small
arguments and the bounded arguments.
Proof sketch: `H(z) := outer jQ q ![u 0, u 1, ζ' 0, ζ' 1, ζ' 2] w' (fun i => ∑_{l < α 0 + 1} innerInfinite_i l q w' (u 0)^l)`
for `z = ((q, ζ', w), (u, w'))` is analytic at every `Λ X = (X, (0, w))` with `X` in the set: its inner
arguments are analytic there (`innerInfinite_analytic`), and at `u = 0` the slot vector is `innerInfinite_i 0 q w`,
in the ball of `outer` by `infinite_mem`. The Taylor coefficient is an iterated derivative of `H` restricted to the
slice, analytic in `X` by `AnalyticAt.iteratedFDeriv`, exactly as for the factor coefficients. -/
private theorem term_infiniteCoeff_analytic (hr : 0 < r) (t : SlowChargeTerm d r θ₀ α₀ room upper)
    (jQ : ℕ) (α : Fin 2 → ℕ) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => t.infiniteCoeff jQ α p.1 p.2.1 p.2.2)
      (additiveInnerRoom θ₀ α₀ upper ×ˢ Metric.ball 0 (2 * r) ×ˢ room) := by
  -- joint function of the parameters `X = (q, ζ', w)` and of the slice variables `p = (u, w')`
  set H : (ℂ × (Fin 3 → ℂ) × ComplexSpace a) × ((Fin 2 → ℂ) × ComplexSpace a) → ℂ :=
    fun z => t.outer.outer jQ z.1.1 ![z.2.1 0, z.2.1 1, z.1.2.1 0, z.1.2.1 1, z.1.2.1 2] z.2.2
      (fun i : Fin t.slots => ∑ l ∈ Finset.range (α 0 + 1),
        (t.inner i).innerInfinite l z.1.1 z.2.2 * z.2.1 0 ^ l)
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
  -- the inner infinite-anchor profiles, in the clock and the bounded arguments
  have hI : ∀ (i : Fin t.slots) (l : ℕ) (z0 : (ℂ × (Fin 3 → ℂ) × ComplexSpace a) ×
      ((Fin 2 → ℂ) × ComplexSpace a)),
      z0.1.1 ∈ additiveInnerRoom θ₀ α₀ upper → z0.2.2 ∈ room →
      AnalyticAt ℂ (fun z : (ℂ × (Fin 3 → ℂ) × ComplexSpace a) × ((Fin 2 → ℂ) × ComplexSpace a) =>
        (t.inner i).innerInfinite l z.1.1 z.2.2) z0 := by
    intro i l z0 hq hw
    have h := (t.inner i).innerInfinite_analytic l (z0.1.1, z0.2.2) ⟨hq, hw⟩
    exact h.comp (f := fun z : (ℂ × (Fin 3 → ℂ) × ComplexSpace a) × ((Fin 2 → ℂ) × ComplexSpace a) =>
      (z.1.1, z.2.2)) (x := z0)
      (AnalyticAt.prod (analyticAt_fst.comp analyticAt_fst) (analyticAt_snd.comp analyticAt_snd))
  set L : (ℂ × (Fin 3 → ℂ) × ComplexSpace a) × ((Fin 2 → ℂ) × ComplexSpace a) →
      ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace t.slots :=
    fun z => (z.1.1, ![z.2.1 0, z.2.1 1, z.1.2.1 0, z.1.2.1 1, z.1.2.1 2], z.2.2,
      fun i : Fin t.slots => ∑ l ∈ Finset.range (α 0 + 1),
        (t.inner i).innerInfinite l z.1.1 z.2.2 * z.2.1 0 ^ l) with hL_def
  have hLa : ∀ z0 : (ℂ × (Fin 3 → ℂ) × ComplexSpace a) × ((Fin 2 → ℂ) × ComplexSpace a),
      z0.1.1 ∈ additiveInnerRoom θ₀ α₀ upper → z0.2.2 ∈ room → AnalyticAt ℂ L z0 := by
    intro z0 hq hw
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
    have hslot : AnalyticAt ℂ (fun z : (ℂ × (Fin 3 → ℂ) × ComplexSpace a) ×
        ((Fin 2 → ℂ) × ComplexSpace a) =>
        (fun i : Fin t.slots => ∑ l ∈ Finset.range (α 0 + 1),
          (t.inner i).innerInfinite l z.1.1 z.2.2 * z.2.1 0 ^ l)) z0 := by
      refine AnalyticAt.pi (fun i => ?_)
      refine Finset.analyticAt_fun_sum _ (fun l _ => ?_)
      exact (hI i l z0 hq hw).mul ((hc2 0).pow l)
    exact AnalyticAt.prod (analyticAt_fst.comp analyticAt_fst)
      (AnalyticAt.prod hvec (AnalyticAt.prod (analyticAt_snd.comp analyticAt_snd) hslot))
  -- at `u = 0` the slot vector is the constant term `innerInfinite 0`, which lies in the ball of `outer`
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
    have hsl : (fun i : Fin t.slots => ∑ l ∈ Finset.range (α 0 + 1),
        (t.inner i).innerInfinite l X.1 X.2.2 * (0 : ℂ) ^ l) ∈
        Metric.ball t.outer.center t.outer.radius := by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff t.outer.radius_pos]
      intro i
      have hi := t.infinite_mem i X.1 X.2.2 hq hw
      have hs : (∑ l ∈ Finset.range (α 0 + 1), (t.inner i).innerInfinite l X.1 X.2.2 * (0 : ℂ) ^ l) =
          (t.inner i).innerInfinite 0 X.1 X.2.2 :=
        sum_range_mul_zero_pow_eq _ (Nat.succ_pos _) _
      simp only [Pi.sub_apply]
      rw [hs]
      linarith [t.outer.radius_pos]
    have hG := t.outer.outer_analytic jQ (X.1, ![(0 : ℂ), 0, X.2.1 0, X.2.1 1, X.2.1 2], X.2.2,
      fun i : Fin t.slots => ∑ l ∈ Finset.range (α 0 + 1),
        (t.inner i).innerInfinite l X.1 X.2.2 * (0 : ℂ) ^ l)
      ⟨hq, h5, hw, hsl⟩
    exact hG.comp (f := L) (x := Λ X) (hLa (Λ X) hq hw)
  -- the Taylor coefficient is a restricted iterated derivative of `H`
  have hterm : ∀ (β : Fin 2 → ℕ) (X0 : ℂ × (Fin 3 → ℂ) × ComplexSpace a), Λ X0 ∈ U →
      AnalyticAt ℂ (fun X : ℂ × (Fin 3 → ℂ) × ComplexSpace a =>
        smallTaylorCoeff (t.infiniteSlice jQ (α 0 + 1) X.1 X.2.1) (0, X.2.2) β) X0 := by
    intro β X0 hX0
    have hEq : ∀ X : ℂ × (Fin 3 → ℂ) × ComplexSpace a, Λ X ∈ U →
        smallTaylorCoeff (t.infiniteSlice jQ (α 0 + 1) X.1 X.2.1) (0, X.2.2) β =
          (ContinuousMultilinearMap.apply ℂ
              (fun _ : Fin (Hilbert16.OneRateLayers.multiIndexList β).length =>
                (ℂ × (Fin 3 → ℂ) × ComplexSpace a) × ((Fin 2 → ℂ) × ComplexSpace a)) ℂ
              (fun s => ((0 : ℂ × (Fin 3 → ℂ) × ComplexSpace a),
                ((Pi.single ((Hilbert16.OneRateLayers.multiIndexList β).get s) 1 : Fin 2 → ℂ),
                  (0 : ComplexSpace a)))))
            (iteratedFDeriv ℂ (Hilbert16.OneRateLayers.multiIndexList β).length H (Λ X)) *
            (∏ k, ((β k).factorial : ℂ))⁻¹ := by
      intro X hX
      have hfun : t.infiniteSlice jQ (α 0 + 1) X.1 X.2.1 = fun p => H (X, p) := rfl
      unfold smallTaylorCoeff
      rw [hfun, iteratedFDeriv_slice_joint hU hHU _ (X := X) (y := (0, X.2.2)) hX, div_eq_mul_inv]
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousLinearMap.inr_apply, ContinuousMultilinearMap.apply_apply, hΛ_def]
    have hA1 : AnalyticAt ℂ (fun X : ℂ × (Fin 3 → ℂ) × ComplexSpace a =>
        iteratedFDeriv ℂ (Hilbert16.OneRateLayers.multiIndexList β).length H (Λ X)) X0 :=
      AnalyticAt.comp (hHU.iteratedFDeriv _ (Λ X0) hX0) (hΛa X0)
    have hA2 := ((ContinuousLinearMap.analyticAt (ContinuousMultilinearMap.apply ℂ
        (fun _ : Fin (Hilbert16.OneRateLayers.multiIndexList β).length =>
          (ℂ × (Fin 3 → ℂ) × ComplexSpace a) × ((Fin 2 → ℂ) × ComplexSpace a)) ℂ
        (fun s => ((0 : ℂ × (Fin 3 → ℂ) × ComplexSpace a),
          ((Pi.single ((Hilbert16.OneRateLayers.multiIndexList β).get s) 1 : Fin 2 → ℂ),
            (0 : ComplexSpace a))))) _)).comp hA1
    have hA3 := hA2.mul (analyticAt_const (v := (∏ k, ((β k).factorial : ℂ))⁻¹))
    refine hA3.congr ?_
    filter_upwards [(hΛa X0).continuousAt.preimage_mem_nhds (hU.mem_nhds hX0)] with X hX
    exact (hEq X hX).symm
  intro X0 hX0
  have hΛ0 := hΛU X0 hX0
  exact hterm α X0 hΛ0

/-- The infinite-anchor profile coefficients of an expansion are analytic in the inner clock, the other small
arguments and the bounded arguments.
Proof sketch: per term, `H(q, ζ', u, w) := outer jQ q ![u 0, u 1, ζ'] w (fun i => ∑_{l ≤ α 0} innerInfinite_i l q w (u 0)^l)` is
analytic near every point `(q, ζ', 0, w)` with `q` in the inner room, `ζ' ∈ ball 0 (2 r)`, `w ∈ room`: the inner argument at
`u = 0` is `innerInfinite_i 0 q w`, in the half polydisc (`infinite_mem`), and `![0, 0, ζ'] ∈ ball 0 (2 r)`; analyticity by
`outer_analytic`, `innerInfinite_analytic` and composition. The Taylor coefficient `smallTaylorCoeff (infiniteSlice …) (0, w) α`
is an iterated derivative of `H` in the `u` directions at `u = 0`, analytic in `(q, ζ', w)` (`AnalyticAt.iteratedFDeriv`),
exactly as in `AdditiveA.SlowChargeFactors.infiniteCoeff_analytic` (proved, `AdditiveA/Pending/ChargeBaseSlowCore/
InfiniteAnalytic.lean`). Finite sums. Source: `06-additive.tex:783–787,1018–1020`. -/
theorem infinite_analytic (hr : 0 < r) (E : SlowChargeExpansion d r θ₀ α₀ room upper)
    (π : ℤ × ℤ × ℕ × ℕ) (jQ : ℕ) (α : Fin 2 → ℕ) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => E.infinite π jQ α p.1 p.2.1 p.2.2)
      (additiveInnerRoom θ₀ α₀ upper ×ˢ Metric.ball 0 (2 * r) ×ˢ room) := by
  intro X0 hX0
  unfold SlowChargeExpansion.infinite
  refine Finset.analyticAt_fun_sum _ (fun s _ => ?_)
  exact term_infiniteCoeff_analytic hr (E.term s) jQ α X0 hX0

end SlowChargeExpansion

end Hilbert16.AdditiveB
