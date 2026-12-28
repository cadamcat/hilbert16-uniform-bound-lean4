import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.AnchorTaylor
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerEntryAnalytic
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerEntryAnchor
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerEntryBound
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerJetDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerPointMem
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The profile Taylor expansion of the inner entries uniformly in the anchor -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The inner entries are their profile Taylor polynomials of degree `< N` up to `C_N ‖z‖^N`, uniformly in the anchor.
Proof (no weighted jets are needed): `taylor_remainder_of_anchor_family`
(telescoping of anchors down to an anchor comparable to `‖q‖`) with `innerEntry_analytic`, `innerEntry_bound`, `innerEntry_anchor`.
Another route: `x₀ := innerAmplitudes S q 0 y` (positive slots `0`, since `d e ≥ 1`), `τ := innerAmplitudes S q z y - x₀`
(supported on the positive slots, `‖τ_j‖ = ‖χ_j‖ ‖z‖^{d e_j} ‖q‖^{-e_j}`). `F := x ↦ lateralInnerValue … (q/2, q, x) v` at the fixed moduli
`innerModulus L q R`, `innerOuterModulus L R`, analytic on the parameter domain (open). `norm_sub_jetPolynomial_le` with
`N' := ⌈N / (d e_min)⌉ + N` and `M := Kj n^{N'}`-type bound from `innerEntry_tauJets` (`‖τ_word‖ ‖q‖^{weight} ≤ (‖χ‖ ‖z‖^{d e_min} …)^{N'}`,
`‖z‖ < r`): `‖F(x₀ + τ) - jetPolynomial F x₀ τ N'‖ ≤ C ‖z‖^N`. The jet polynomial is a polynomial in `z` (monomials `z^{d e·word}` with
coefficients `(∏ χ q^{-e}) jet_word F x₀`, bounded by `C` uniformly: `‖q‖^{-weight} ‖q‖^{weight}`); its coefficients of `z^α`, `α < N`, are
the `innerTaylor R α` (the entry minus the polynomial is `O(‖z‖^N)` and analytic in `z`, so its Taylor coefficients below `N` vanish:
Cauchy on circles of radius `→ 0`), and its part of degree `≥ N` is `≤ C ‖z‖^N` on `‖z‖ < r`. With weighted jets (`06-additive.tex:778–779,925–926,944–945,1005–1013`). Write the entry as `F(τ)` with the unscaled
positive amplitudes `τ_j = χ_j z^{d e_j} q^{-e_j}` (the other slots fixed). The weighted jet bounds `‖∂_τ^β F(τ')‖ ≤ K_β ‖q‖^{e·β}` for
`τ'` on the segment `[0, τ]` (inside the box), uniformly in `R`: fiber coefficients and graph by `A.formal.lateral_bound` (empty
ordinary part of the word; `radialJetWeight` of positive slots is `e·β`) at the working inner point; the inverse fiber change from
those of the fiber change (`A.formal.fiber_remainder` with `J = 1`: the slow partial of order `1` vanishes by `leading_fiber`,
so the jets of the fiber coefficients have summable majorants `M 1 m`) by implicit differentiation of `T(τ, V(τ)) = v` with
`|∂_u T - 1| ≤ 1/4`. With `φ(t) := F(t τ)`, `φ^{(k)}(t) = ∑_{|word| = k} τ_word · jet_word F(t τ)` and `|τ_word| ‖q‖^{e·word} ≤ (c ‖z‖^{d e_min})^k`,
so the Taylor remainder of order `N'` (`N' d e_min ≥ N`) of `φ` at `1` is `≤ C ‖z‖^N`; the Taylor polynomial `∑_{k<N'} φ^{(k)}(0)/k!` is a
polynomial in `z` whose part of degree `< N` is `∑_{α<N} innerTaylor R α q y z^α` and whose part of degree `≥ N` is `≤ C ‖z‖^N` on
`‖z‖ < r`. Source: `06-additive.tex:1005–1020`. -/
theorem innerEntry_weightedTaylor {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) (inv : Bool) (m : ℕ) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    ∀ N : ℕ, ∃ CN : ℝ, 0 < CN ∧ ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < r → w ∈ room → ‖z‖ ^ d * R < 128 * ‖q‖ →
        ‖innerEntry L inv m upper R q z (additiveAComplexBoundedCLM C w) -
            ∑ α ∈ Finset.range N, innerTaylor L inv m upper R α q (additiveAComplexBoundedCLM C w) * z ^ α‖ ≤ CN * ‖z‖ ^ N := by
  intro d r room N
  have hd : 0 < d := additiveASlowDenominator_pos S
  have hr : 0 < r := by
    show 0 < additiveAChargeRadius (additiveASlowDenominator S)
    unfold additiveAChargeRadius; positivity
  have han := innerEntry_analytic P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper inv m
  obtain ⟨G, hG, hbd⟩ := innerEntry_bound P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper inv m
  obtain ⟨c, A0, P0, hc, hA0, hP0, hanc⟩ :=
    innerEntry_anchor P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper inv m
  obtain ⟨CN, hCN, hT⟩ := taylor_remainder_of_anchor_family hd hr (by linarith : (0 : ℝ) ≤ G)
    hA0.le hc hP0.le N
  refine ⟨CN, hCN, fun R q z w hq hqR hz hw hcap => ?_⟩
  have hθ3 : (3 : ℝ) ≤ θ₀ := by linarith [le_max_left 1 L.geometry.threshold]
  have hs2 : 2 ≤ ‖q‖ := by linarith [hq.1, Complex.re_le_norm q]
  refine hT (fun R' z' => innerEntry L inv m upper R' q z' (additiveAComplexBoundedCLM C w)) ‖q‖ R hs2 hqR
    (fun R' hR' _ z' hz' hcap' => ?_)
    (fun R' hR' _ z' hz' hcap' => hbd R' q z' w ⟨hq, hR', hz', hcap'⟩ hw)
    (fun R' R'' h1 h2 h3 h4 _ z' hz' hcap' => hanc R' R'' q z' w h1 h2 h3 hq h4 hz' hw hcap')
    z hz hcap
  have h := han R' (q, z', w) ⟨hq, hR', hz', hw, hcap'⟩
  have hg : AnalyticAt ℂ (fun x : ℂ => ((q, x, w) : ℂ × ℂ × ComplexSpace a)) z' :=
    analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
  exact AnalyticAt.comp (f := fun x : ℂ => ((q, x, w) : ℂ × ℂ × ComplexSpace a)) h hg

end Hilbert16.AdditiveA
