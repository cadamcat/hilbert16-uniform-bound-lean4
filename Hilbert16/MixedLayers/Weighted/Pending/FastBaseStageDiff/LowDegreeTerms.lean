import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputCoordinate
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.Pending.ChargeMonotone
import Hilbert16.MixedLayers.Pending.CompositionCongr
import Hilbert16.MixedLayers.Pending.FastFiberEquation
import Hilbert16.MixedLayers.Pending.FastFiberFactor
import Hilbert16.MixedLayers.Pending.FiberCompositionCongr
import Hilbert16.MixedLayers.Pending.ProductCongr
import Hilbert16.MixedLayers.Weighted.Pending.FastChargeCutoffTail.UnitCongr
import Hilbert16.MixedLayers.Weighted.Pending.FastChartUniversalConstant
import Hilbert16.MixedLayers.Weighted.Pending.FastChartUniversalFiberOne
import Hilbert16.MixedLayers.Weighted.Pending.FastChartUniversalGraph
import Hilbert16.MixedLayers.Weighted.Pending.FastChartUniversalInput
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
/-!
# Endpoint terms of a cutoff chart at low charges

The endpoint terms of the cutoff chart of `N` at an endpoint pair whose lower indices all have left and right charges
below `N` are those of the endpoint recipe: the chart coefficients are the truncations of the universal ones on the
chart domain, and every finite coefficient operation at an index reads only the indices below it.
Source: `08-mixed.tex:1046–1062` (partial charts are compatible projections of the full charts).
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/- Proof sketch. Let `χ := Φ.chart N M hN hM`, `x := (c, 0, η)`. Unfold `fastEndpointFactor` (`r ≠ 0`, so the `else`
branch, with `x`). It suffices (by `mixedCoefficientProduct_congr`, ProductCongr.lean, and the congruence of
`fastCoefficientPower` below an index: `fastCoefficientPower_eq_cf`/`coeff_pow` read only `κ ≤ μ`, or unfold to
`finiteFastPolynomial` powers as in `coeff_pow_eq_of_le`, UnitCongr.lean) to show, for `κ ≤ μout` resp. `κ ≤ μin`:
(i) `χ.beta κ x = fastBeta S κ x` for `κ` of left charge `< N`: `mixedFastChart_input_eq_trunc` (FastChartUniversalInput.lean,
second conjunct) and `leftTrunc`;
(ii) `mixedDetuningSubstitution S (χ.fiber r) χ.beta x κ = mixedDetuningSubstitution S (fastFiber S r) (fastBeta S) x κ` for
`κ ≤ μout`: `mixedStateComposition` at `κ` reads the state Taylor coefficients `iteratedDeriv j (fun z => A ν (c, z, η)) 0`
only for `ν ≤ κ` and the inner array only at indices `≤ κ` (prove this congruence from the definition: the coefficient
at `κ` of `eval₂ … (finiteFastPolynomial …)` only involves monomials `≤ κ`; compare `mixedCoefficientAnalytic_congr_le`).
For `ν ≤ κ`, prove `χ.fiber r ν = leftTrunc N (fastFiber S r) ν` by induction on the fiber order: the linear case is
`mixedFastChart_fiberOne_eq_leftTrunc`; each higher case compares `fiber_equation` with `fastFiber_equation`, cancels
the pole-free divisor, and uses `mixedFiberComposition_congr` and the chart's `fiber_factorization`. Then `leftTrunc`
is the identity by `hlow`, so the fibers agree for `z ∈ ball 0 ρ`; the iterated derivatives at `0` agree
(`Filter.EventuallyEq.iteratedDeriv_eq`, `Metric.ball_mem_nhds`);
(iii) the same for `mixedInputDetuningSubstitution` at `κ ≤ μin`: `mixedInputCoordinate H f (c, z, η) v ν` with
`f = χ.inputConstant = rightTrunc N (fastConstant S)` (`mixedFastChart_constant_eq_rightTrunc`) and the input unit
`mixedCoefficientAnalytic exp (H · ((c, z, η), v s))` with `H = χ.inputLog = rightTruncState N (fastInputLog S)` at
`‖v s‖ ≤ ‖v‖ < 4 Φ.stateRadius` (`mixedFastChart_input_eq_trunc`, first conjunct), equal below `ν` by
`mixedCoefficientAnalytic_congr_le` and `hlow` (right charges); `intervalIntegral.integral_congr`. All points `(c, z, η)`,
`z ∈ ball 0 ρ`, lie in the chart domain by `hdisk`. -/

private theorem coeff_pow_eq_of_le {n : ℕ} {P Q : MvPolynomial (Fin n) ℂ} {α₀ : Fin n →₀ ℕ}
    (hPQ : ∀ α ≤ α₀, P.coeff α = Q.coeff α) (j : ℕ) :
    ∀ α ≤ α₀, (P ^ j).coeff α = (Q ^ j).coeff α := by
  induction j with
  | zero =>
      intro α _
      simp
  | succ j ih =>
      intro α hα
      rw [pow_succ, MvPolynomial.coeff_mul, pow_succ, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hx' : x.1 + x.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have h1 : x.1 ≤ α := by rw [← hx']; exact le_add_right le_rfl
      have h2 : x.2 ≤ α := by rw [← hx']; exact le_add_left le_rfl
      rw [ih x.1 (h1.trans hα), hPQ x.2 (h2.trans hα)]

private theorem fastCoefficientPower_congr_low {S : MixedSpec}
    {a b : MixedFastIndex S → ℂ} (ell : ℕ) {μ : MixedFastIndex S}
    (hab : ∀ κ, κ ≤ μ → a κ = b κ) :
    fastCoefficientPower a ell μ = fastCoefficientPower b ell μ := by
  let P := finiteFastPolynomial (additiveFastDegree μ) a
  let Q := finiteFastPolynomial (additiveFastDegree μ) b
  have hPQ : ∀ α ≤ Finsupp.equivFunOnFinite.symm μ, P.coeff α = Q.coeff α := by
    intro α hα
    have hαμ : ∀ i, α i ≤ μ i := by
      intro i
      simpa using hα i
    have hsum : (∑ i : Fin (S.left.count + S.right.count), α i) ≤ additiveFastDegree μ := by
      calc
        (∑ i : Fin (S.left.count + S.right.count), α i) ≤
            ∑ i : Fin (S.left.count + S.right.count), μ i :=
          Finset.sum_le_sum fun i _ => hαμ i
        _ = additiveFastDegree μ := rfl
    change (finiteFastPolynomial (additiveFastDegree μ) a).coeff α =
      (finiteFastPolynomial (additiveFastDegree μ) b).coeff α
    rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff,
      Hilbert16.OneRateLayers.finiteFastPolynomial_coeff,
      if_pos hsum, if_pos hsum]
    exact hab (fun i => α i) hαμ
  unfold fastCoefficientPower
  change (P ^ ell).coeff (Finsupp.equivFunOnFinite.symm μ) =
    (Q ^ ell).coeff (Finsupp.equivFunOnFinite.symm μ)
  exact coeff_pow_eq_of_le hPQ ell _ le_rfl

private theorem mixedFastChart_fiber_eq_leftTrunc_local {S : MixedSpec}
    (h : S.damped = true) (Φ : MixedFastChartLibrary S) {N M : ℕ}
    (hN : 1 ≤ N) (hM : 1 ≤ M) (m : ℕ) (hm : 1 ≤ m) (hmM : m ≤ M)
    (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) (μ : MixedFastIndex S) :
    (Φ.chart N M hN hM).fiber m μ x = leftTrunc S N (fastFiber S m) μ x := by
  classical
  let χ := Φ.chart N M hN hM
  have hclaim : ∀ m, 1 ≤ m → m ≤ M → ∀ x,
      x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius) → ∀ μ,
      χ.fiber m μ x = leftTrunc S N (fastFiber S m) μ x := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro hm hmM x hx μ
        by_cases hA : mixedChartLeftCharge S μ < N
        · by_cases hm1 : m = 1
          · subst m
            exact mixedFastChart_fiberOne_eq_leftTrunc h Φ hN hM x hx μ
          · have hm2 : 2 ≤ m := by omega
            have hred : ∀ ν, ν ≤ μ →
                χ.reducedFiber m ν x = leftTrunc S N (fastReducedFiber S m) ν x := by
              intro ν hν
              have hνA : mixedChartLeftCharge S ν < N :=
                lt_of_le_of_lt (mixedChartCharge_mono S h hν).1 hA
              have hd : (mixedChartImbalance S ν : ℂ) - ((m : ℂ) - 1) *
                  (x.1 - x.2.1) ≠ 0 := by
                let l : ℤ := -(m - 1 : ℕ)
                have hl : l ≠ 0 := by dsimp [l]; omega
                have hlbound : l.natAbs ≤ M := by
                  dsimp [l]
                  simpa using (le_trans (Nat.sub_le m 1) hmM)
                have hpole := hx.2.2.2.2.1 ν l hl hlbound
                have hcast : (l : ℂ) = -((m : ℂ) - 1) := by
                  dsimp [l]
                  push_cast
                  rw [Nat.cast_sub (by omega : 1 ≤ m)]
                  norm_num
                intro hz
                apply hpole
                calc
                  (mixedChartImbalance S ν : ℂ) + (l : ℂ) * (x.1 - x.2.1) =
                      (mixedChartImbalance S ν : ℂ) - ((m : ℂ) - 1) * (x.1 - x.2.1) := by
                    rw [hcast]
                    ring
                  _ = 0 := hz
              have hfirst : ∀ α, α ≤ ν →
                  mixedCoefficientAnalytic (fun z => z⁻¹) (fun κ => χ.fiber 1 κ x) α =
                    mixedCoefficientAnalytic (fun z => z⁻¹)
                      (fun κ => leftTrunc S N (fastFiber S 1) κ x) α := by
                intro α hαν
                apply mixedCoefficientAnalytic_congr_le
                intro κ _
                exact mixedFastChart_fiberOne_eq_leftTrunc h Φ hN hM x hx κ
              have hproducts :
                  mixedCoefficientProduct
                    (fun α => mixedCoefficientAnalytic (fun z => z⁻¹)
                      (fun κ => χ.fiber 1 κ x) α)
                    (fun α => mixedFiberComposition S (mixedChartField S x.2.2)
                      (fun κ => χ.graph κ x)
                      (fun k κ => if k < m then χ.fiber k κ x else 0) m α) ν =
                  mixedCoefficientProduct
                    (fun α => mixedCoefficientAnalytic (fun z => z⁻¹)
                      (fun κ => leftTrunc S N (fastFiber S 1) κ x) α)
                    (fun α => mixedFiberComposition S (mixedChartField S x.2.2)
                      (fun κ => leftTrunc S N (fastGraph S) κ x)
                      (fun k κ => if k < m then leftTrunc S N (fastFiber S k) κ x else 0)
                      m α) ν := by
                apply mixedCoefficientProduct_congr
                · exact hfirst
                · intro α hαν
                  apply mixedFiberComposition_congr S
                  · intro κ _ _
                    rfl
                  · intro κ _
                    exact mixedFastChart_graph_eq_leftTrunc h Φ hN hM x hx κ
                  · intro k hk1 hkm κ hκαν
                    by_cases hkm' : k < m
                    · by_cases hkone : k = 1
                      · subst k
                        simpa [hkm'] using mixedFastChart_fiberOne_eq_leftTrunc h Φ hN hM x hx κ
                      · simpa [hkm'] using ih k hkm' (by omega) (by omega) x hx κ
                    · simp [hkm']
              have hchart := χ.fiber_equation m ν x hm2 hmM hx hνA
              have hfast := fastFiber_equation S h hm2 hmM ν x hx hνA
              apply mul_left_cancel₀ hd
              calc
                ((mixedChartImbalance S ν : ℂ) - ((m : ℂ) - 1) *
                    (x.1 - x.2.1)) * χ.reducedFiber m ν x = _ := hchart
                _ = _ := hproducts
                _ = ((mixedChartImbalance S ν : ℂ) - ((m : ℂ) - 1) *
                    (x.1 - x.2.1)) * leftTrunc S N (fastReducedFiber S m) ν x := hfast.symm
            have hproduct :
                mixedCoefficientProduct (fun ν => χ.fiber 1 ν x)
                    (fun ν => χ.reducedFiber m ν x) μ =
                  mixedCoefficientProduct (fun ν => leftTrunc S N (fastFiber S 1) ν x)
                    (fun ν => leftTrunc S N (fastReducedFiber S m) ν x) μ := by
              apply mixedCoefficientProduct_congr
              · intro ν _
                exact mixedFastChart_fiberOne_eq_leftTrunc h Φ hN hM x hx ν
              · exact hred
            calc
              χ.fiber m μ x = mixedCoefficientProduct (fun ν => χ.fiber 1 ν x)
                  (fun ν => χ.reducedFiber m ν x) μ :=
                χ.fiber_factorization m μ x hm2 hmM hx hA
              _ = mixedCoefficientProduct (fun ν => leftTrunc S N (fastFiber S 1) ν x)
                  (fun ν => leftTrunc S N (fastReducedFiber S m) ν x) μ := hproduct
              _ = leftTrunc S N (fastFiber S m) μ x :=
                (fastFiber_factorization S h hm2 μ x hA).symm
        · rw [χ.fiber_support m μ x hA]
          simp [leftTrunc, hA]
  exact hclaim m hm hmM x hx μ

/-- At an endpoint pair whose lower indices have charges below the cutoff, the endpoint term of the cutoff chart is the
endpoint factor of the recipe. -/
theorem fastChart_endpointTerm_eq_of_low {S : MixedSpec} (h : S.damped = true) (Φ : MixedFastChartLibrary S) {N M : ℕ}
    (hN : 1 ≤ N) (hM : 1 ≤ M) (r : ℕ) (hr1 : 1 ≤ r) (hrM : r ≤ M) (c : ℂ)
    (η : ComplexSpace S.ordinaryDimension) (v : ℂ) (hv : ‖v‖ < 4 * Φ.stateRadius) {ρ : ℝ} (hρ : 0 < ρ)
    (hdisk : ∀ z ∈ Metric.ball (0 : ℂ) ρ,
      ((c, z, η) : MixedChartParameter S) ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius))
    (ell : ℕ) (μout μin : MixedFastIndex S)
    (hlow : ∀ κ : MixedFastIndex S, (κ ≤ μout ∨ κ ≤ μin) →
      mixedChartLeftCharge S κ < N ∧ mixedChartRightCharge S κ < N) :
    (r : ℂ) ^ ell / (ell.factorial : ℂ) *
        mixedCoefficientProduct (fastCoefficientPower (fun κ => (Φ.chart N M hN hM).beta κ (c, 0, η)) ell)
          (fun κ => mixedDetuningSubstitution S ((Φ.chart N M hN hM).fiber r) (Φ.chart N M hN hM).beta
            (c, 0, η) κ) μout *
        fastCoefficientPower (fun κ => mixedInputDetuningSubstitution S (Φ.chart N M hN hM).inputLog
          (Φ.chart N M hN hM).inputConstant (Φ.chart N M hN hM).beta (c, 0, η) v κ) r μin =
      fastEndpointFactor S r ell μout μin η v c := by
  classical
  let χ := Φ.chart N M hN hM
  let x : MixedChartParameter S := (c, 0, η)
  have hr0 : r ≠ 0 := by omega
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
    simpa using hρ
  have hx0 : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius) := hdisk 0 h0ball

  have hβout : ∀ κ, κ ≤ μout → χ.beta κ x = fastBeta S κ x := by
    intro κ hκ
    have hchart := mixedFastChart_input_eq_trunc h Φ hN hM x hx0 κ
    rw [hchart.2, leftTrunc_of_lt (hlow κ (Or.inl hκ)).1]

  have hβin : ∀ κ, κ ≤ μin → χ.beta κ x = fastBeta S κ x := by
    intro κ hκ
    have hchart := mixedFastChart_input_eq_trunc h Φ hN hM x hx0 κ
    rw [hchart.2, leftTrunc_of_lt (hlow κ (Or.inr hκ)).1]

  have hfiber : ∀ z ∈ Metric.ball (0 : ℂ) ρ, ∀ κ, κ ≤ μout →
      χ.fiber r κ (c, z, η) = fastFiber S r κ (c, z, η) := by
    intro z hz κ hκ
    have hxz := hdisk z hz
    rw [mixedFastChart_fiber_eq_leftTrunc_local h Φ hN hM r hr1 hrM (c, z, η) hxz κ,
      leftTrunc_of_lt (hlow κ (Or.inl hκ)).1]

  have hdet : ∀ κ, κ ≤ μout →
      mixedDetuningSubstitution S (χ.fiber r) χ.beta x κ =
        mixedDetuningSubstitution S (fastFiber S r) (fastBeta S) x κ := by
    intro κ hκ
    unfold mixedDetuningSubstitution
    apply mixedStateComposition_congr S
    · intro ν hν j
      have hnear : (fun z : ℂ => χ.fiber r ν (c, z, η)) =ᶠ[𝓝 (0 : ℂ)]
          (fun z => fastFiber S r ν (c, z, η)) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with z hz
        exact hfiber z hz ν (hν.trans hκ)
      exact hnear.iteratedDeriv_eq j
    · intro ν hν
      exact hβout ν (hν.trans hκ)

  have hprod :
      mixedCoefficientProduct (fastCoefficientPower (fun κ => χ.beta κ x) ell)
        (fun κ => mixedDetuningSubstitution S (χ.fiber r) χ.beta x κ) μout =
      mixedCoefficientProduct (fastCoefficientPower (fun κ => fastBeta S κ x) ell)
        (fun κ => mixedDetuningSubstitution S (fastFiber S r) (fastBeta S) x κ) μout := by
    apply mixedCoefficientProduct_congr
    · intro κ hκ
      exact fastCoefficientPower_congr_low ell (fun ν hν => hβout ν (hν.trans hκ))
    · exact hdet

  have hinputCoordinate : ∀ z ∈ Metric.ball (0 : ℂ) ρ, ∀ κ, κ ≤ μin →
      mixedInputCoordinate χ.inputLog χ.inputConstant (c, z, η) v κ =
        mixedInputCoordinate (fastInputLog S) (fastConstant S) (c, z, η) v κ := by
    intro z hz κ hκ
    have hxz := hdisk z hz
    have hlowκ := hlow κ (Or.inr hκ)
    have hconstant : χ.inputConstant κ (c, z, η) = fastConstant S κ (c, z, η) := by
      have hchart := mixedFastChart_constant_eq_rightTrunc h Φ hN hM (c, z, η) hxz κ
      rw [hchart, rightTrunc_of_lt hlowκ.2]
    have hunit : ∀ s : ℝ, s ∈ Set.uIcc (0 : ℝ) 1 →
        mixedInputUnit χ.inputLog (c, z, η) (v * (s : ℂ)) κ =
          mixedInputUnit (fastInputLog S) (c, z, η) (v * (s : ℂ)) κ := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      simp only [Set.mem_Icc] at hs
      have hsabs : |s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hv' : ‖v * (s : ℂ)‖ < 4 * Φ.stateRadius := by
        calc
          ‖v * (s : ℂ)‖ = ‖v‖ * |s| := by simp [norm_mul]
          _ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left hsabs (norm_nonneg v)
          _ < 4 * Φ.stateRadius := by simpa using hv
      unfold mixedInputUnit
      apply mixedCoefficientAnalytic_congr_le
      intro ν hν
      have hcharge := mixedChartCharge_mono S h hν
      have hlog := (mixedFastChart_input_eq_trunc h Φ hN hM (c, z, η) hxz ν).1
        (v * (s : ℂ)) hv'
      rw [hlog, rightTruncState_of_lt (lt_of_le_of_lt hcharge.2 hlowκ.2)]
    have hintegral :
        (∫ s in (0 : ℝ)..1, mixedInputUnit χ.inputLog (c, z, η) (v * (s : ℂ)) κ) =
          ∫ s in (0 : ℝ)..1, mixedInputUnit (fastInputLog S) (c, z, η)
            (v * (s : ℂ)) κ := by
      apply intervalIntegral.integral_congr
      intro s hs
      exact hunit s hs
    unfold mixedInputCoordinate
    rw [hconstant, hintegral]

  have hinputDet : ∀ κ, κ ≤ μin →
      mixedInputDetuningSubstitution S χ.inputLog χ.inputConstant χ.beta x v κ =
        mixedInputDetuningSubstitution S (fastInputLog S) (fastConstant S) (fastBeta S) x v κ := by
    intro κ hκ
    unfold mixedInputDetuningSubstitution
    apply mixedStateComposition_congr S
    · intro ν hν j
      have hnear :
          (fun z : ℂ => mixedInputCoordinate χ.inputLog χ.inputConstant (c, z, η) v ν) =ᶠ[𝓝 (0 : ℂ)]
          (fun z => mixedInputCoordinate (fastInputLog S) (fastConstant S) (c, z, η) v ν) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with z hz
        exact hinputCoordinate z hz ν (hν.trans hκ)
      exact hnear.iteratedDeriv_eq j
    · intro ν hν
      exact hβin ν (hν.trans hκ)

  unfold fastEndpointFactor
  simp only [if_neg hr0]
  calc
    (r : ℂ) ^ ell / (ell.factorial : ℂ) *
        mixedCoefficientProduct (fastCoefficientPower (fun κ => χ.beta κ x) ell)
          (fun κ => mixedDetuningSubstitution S (χ.fiber r) χ.beta x κ) μout *
        fastCoefficientPower (fun κ => mixedInputDetuningSubstitution S χ.inputLog χ.inputConstant
          χ.beta x v κ) r μin =
      (r : ℂ) ^ ell / (ell.factorial : ℂ) *
        mixedCoefficientProduct (fastCoefficientPower (fun κ => fastBeta S κ x) ell)
          (fun κ => mixedDetuningSubstitution S (fastFiber S r) (fastBeta S) x κ) μout *
        fastCoefficientPower (fun κ => mixedInputDetuningSubstitution S χ.inputLog χ.inputConstant
          χ.beta x v κ) r μin := by rw [hprod]
    _ = (r : ℂ) ^ ell / (ell.factorial : ℂ) *
        mixedCoefficientProduct (fastCoefficientPower (fun κ => fastBeta S κ x) ell)
          (fun κ => mixedDetuningSubstitution S (fastFiber S r) (fastBeta S) x κ) μout *
        fastCoefficientPower (fun κ => mixedInputDetuningSubstitution S (fastInputLog S)
          (fastConstant S) (fastBeta S) x v κ) r μin := by
        rw [fastCoefficientPower_congr_low r hinputDet]

end Hilbert16.MixedLayers
