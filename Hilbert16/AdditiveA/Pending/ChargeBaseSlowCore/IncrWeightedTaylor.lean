import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.AnchorTaylor
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrAnalytic
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrComparison
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrJetDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrTail
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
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
/-! # The profile Taylor expansion of the slow increment uniformly in the anchor -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- For small normalization proportions the slow increment at the inner point is its profile Taylor polynomial of degree `< N`
up to `C_N ‖z‖^N`, uniformly in the anchor.
Proof: `taylor_remainder_of_anchor_family` with `incrEntry_analytic` and the anchor and bound hypotheses
(no weighted jets needed). Another route (as `innerEntry_weightedTaylor` with `norm_sub_jetPolynomial_le`). The weighted τ-jets of the increment are
`≤ K ‖q‖^{e·β}` uniformly in `R` only through the formal comparison (a naive path integral gives `R^{e·β}`): with a fixed order
`J₀ > 1 + D e_max`, `incr = P^{J₀}_q(q) + (N_R - P^{J₀}(R)) + E_path`; the τ-jets of `P^{J₀}_q(q)` (formal coefficients at
`innerFormalArguments`: Cauchy on the formal room) are `≤ C ‖q‖^{e·β}` after the `z ↦ τ` change; those of `N_R - P^{J₀}(R)` (orders `≥ J₀` at
`R`) are `≤ C R^{e·β - J₀} ≤ C ‖q‖^{e·β}`; those of `E_path = ∫ (b - b^{<J₀})/ζ` are `≤ ∫ K s^{e·β - J₀ - 1} ≤ C ‖q‖^{e·β - J₀}`
(`A.formal.lateral_remainder .slope D` with words, at the working points of `incrPath_geometry`). Then the τ-Taylor remainder
(`norm_sub_jetPolynomial_le`) and the `z`-polynomial argument of `innerEntry_weightedTaylor`. Source: `06-additive.tex:813–948,1005–1013`. -/
theorem incrEntry_weightedTaylor {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) (ε : ℝ) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    (∃ c A P' : ℝ, 0 < c ∧ 0 < A ∧ 0 < P' ∧
      ∀ (R R' : ℝ) (q z : ℂ) (w : ComplexSpace a), 1 ≤ R → R ≤ R' → R' ≤ 2 * R →
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r → w ∈ room →
        ‖z‖ ^ d * R' < 128 * ‖q‖ →
          ‖incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w) - incrEntry P upper ε R' q z (additiveAComplexBoundedCLM C w)‖ ≤ A * (1 + R) ^ P' * Real.exp (-c * R)) →
    (∃ G : ℝ, 1 ≤ G ∧ ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a), InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      ‖incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w)‖ ≤ G) →
    ∀ N : ℕ, ∃ CN : ℝ, 0 < CN ∧ ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < r → w ∈ room → ‖z‖ ^ d * R < 128 * ‖q‖ →
        ‖incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w) -
            ∑ α ∈ Finset.range N, incrTaylor P upper ε R α q (additiveAComplexBoundedCLM C w) * z ^ α‖ ≤ CN * ‖z‖ ^ N := by
  intro d r room hanch hbound N
  have hd : 0 < d := additiveASlowDenominator_pos S
  have hr : 0 < r := by
    show 0 < additiveAChargeRadius (additiveASlowDenominator S)
    unfold additiveAChargeRadius; positivity
  have han := incrEntry_analytic P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper ε
  obtain ⟨G, hG, hbd⟩ := hbound
  obtain ⟨c, A0, P0, hc, hA0, hP0, hanc⟩ := hanch
  obtain ⟨CN, hCN, hT⟩ := taylor_remainder_of_anchor_family hd hr (by linarith : (0 : ℝ) ≤ G)
    hA0.le hc hP0.le N
  refine ⟨CN, hCN, fun R q z w hq hqR hz hw hcap => ?_⟩
  have hθ3 : (3 : ℝ) ≤ θ₀ := by linarith [le_max_left 1 L.geometry.threshold]
  have hs2 : 2 ≤ ‖q‖ := by linarith [hq.1, Complex.re_le_norm q]
  refine hT (fun R' z' => incrEntry P upper ε R' q z' (additiveAComplexBoundedCLM C w)) ‖q‖ R hs2 hqR
    (fun R' hR' _ z' hz' hcap' => ?_)
    (fun R' hR' _ z' hz' hcap' => hbd R' q z' w ⟨hq, hR', hz', hcap'⟩ hw)
    (fun R' R'' h1 h2 h3 h4 _ z' hz' hcap' => hanc R' R'' q z' w h1 h2 h3 hq h4 hz' hw hcap')
    z hz hcap
  have h := han R' (q, z', w) ⟨hq, hR', hz', hw, hcap'⟩
  have hg : AnalyticAt ℂ (fun x : ℂ => ((q, x, w) : ℂ × ℂ × ComplexSpace a)) z' :=
    analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
  exact AnalyticAt.comp (f := fun x : ℂ => ((q, x, w) : ℂ × ℂ × ComplexSpace a)) h hg

end Hilbert16.AdditiveA
