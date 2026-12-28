import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# Charge data of the damped additive passage

Exact conjugacy writes the terminal value as
`T (w_out, P e^{I(w_out) - I(w_in)} T⁻¹ (w_in, v_in))` with one fixed lateral
construction at both endpoints. Expanding the final evaluation of `T` at `u = 0`
to a fixed degree in `P` leaves `C_K |P|^{K+1}`; the bounded inner kernels at `q`
are kept at a finite outer anchor, the outer kernels at the endpoint are replaced
by their optimal formal values in `Q⁻¹` with exponential error in `|Q|`; the
order-zero resonant logarithm enters through `(q/Q)^ρ L(p)` as a small analytic
argument and every higher slow order factors one `Q⁻¹ L(p)`. The inner kernels
have their optimal `q⁻¹` series and their infinite-anchor jets as the two
retirements.

Source: `06-additive.tex:1065–1089,1173–1208` (charge expansion),
`:1279–1434` (retirements), `:729–960` (slow primitives and their anchors).
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveB (additiveWordJet AdditiveChargeDescription additiveChargeDataOfParts
  additiveChargeDescription_wordJets)

/-- From the continued damped passage: for fractions up to a fixed one (depending only on the
room data) and thresholds beyond the passage's, every fitting certificate has charge data whose
threshold is below the certificate's and whose room contains the complexified closed bounded
box. Source: `06-additive.tex:1065–1089,1173–1208,1279–1434`. -/
theorem exists_additiveA_chargeData : ∃ c : AdditiveARoomData → ℝ, (∀ D, 0 < c D) ∧
    ∀ {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
      {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) {c' θ : ℝ},
      0 < c' → c' ≤ c (additiveARoomData S) → AdditiveAComplexPassage P c' θ →
      ∃ θ' : ℝ, θ ≤ θ' ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveACertificate K S), θ' ≤ C.threshold →
          C.amplitude ≤ c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt →
          C.parameterSlack ≤ c' * P.parameterRadius →
          ∃ X : AdditiveChargeData K (.additiveA S C), X.threshold < C.threshold ∧
            ∀ y ∈ additiveABoundedClosure C, complexify y ∈ X.room := by
  obtain ⟨c_base, hc_base, hbase⟩ := exists_additiveA_chargeBase
  refine ⟨c_base, hc_base, ?_⟩
  intro S L A P c' θ hc' hcc Φ
  obtain ⟨θ', θ₀, s₀, α₀, hθθ', hΦθ₀, hs₀_max, hα₀, hα₀Φ, hdesc⟩ :=
    hbase P hc' hcc Φ
  have hΦθ1 : 1 < Φ.threshold := lt_of_le_of_lt (le_max_left 1 _) Φ.threshold_large
  have hθ₀1 : 1 < θ₀ := lt_of_lt_of_le hΦθ1 hΦθ₀
  have hs₀_one : 1 ≤ s₀ := (le_max_left 1 Φ.slope).trans hs₀_max
  have hs₀_Φ : Φ.slope ≤ s₀ := (le_max_right 1 Φ.slope).trans hs₀_max
  obtain ⟨θ₁, s₁, α₁, T₀, r_clock, h₁θ₀, h₁Φθ, h₁s₀, h₁Φs, hs₁_one, hα₁, hα₁₀, hα₁Φ,
      hαθ, _, hr_clock, hlog, _, hball_wide0⟩ :=
    additiveA_chargeRoom_choice (θ₀ := θ₀) (s₀ := s₀) (α₀ := α₀)
      (θ := Φ.threshold) (s := Φ.slope) (α := Φ.angle)
      hθ₀1.le (by linarith) hα₀ Φ.angle_positive
  refine ⟨max θ' (max (θ₁ + 1) T₀), le_trans hθθ' (le_max_left _ _), ?_⟩
  intro a K C hC hamp hpar
  have hC' : θ' ≤ C.threshold := le_trans (le_max_left _ _) hC
  have hC₁ : θ₁ + 1 ≤ C.threshold :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC
  have hCT : T₀ ≤ C.threshold :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC
  have hCl : 1 < C.threshold := C.threshold_large
  have hM0 : 0 ≤ S.stateRadius / 2 := by linarith [S.stateRadius_positive]
  have hF_an := fun upper => additiveAChargeBase_analytic hc' Φ C le_rfl le_rfl le_rfl upper
  have hF_bnd : ∀ upper : Bool, ∀ p : ℂ × ℂ × ComplexSpace a,
      (p.1, p.2.1) ∈ additiveWideClockRoom Φ.threshold Φ.slope Φ.angle upper →
      p.2.2 ∈ additiveAChargeRoom C (3 / 4 * Φ.deviation)
        (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
        (7 / 4 * (c' * P.parameterRadius)) →
      ‖additiveAChargeBase Φ C p.1 p.2.1 p.2.2‖ ≤ S.stateRadius / 2 :=
    fun upper _ h1 h2 => additiveAChargeBase_bound hc' Φ C le_rfl le_rfl le_rfl upper ⟨h1, h2⟩
  obtain ⟨_, _, hU_closure, ρ_room, hρ_room, hU_ball⟩ :=
    additiveAChargeRoom_facts P hc' Φ.deviation_positive C hamp hpar
  have hball_wideΦ : ∀ upper : Bool, ∀ p ∈ additiveAClockRoom θ₁ s₁ α₁ upper,
      Metric.ball p r_clock ⊆ additiveWideClockRoom Φ.threshold Φ.slope Φ.angle upper := by
    intro upper p hp p' hp'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hball_wide0 upper p hp hp'
    have hqre : 0 < p'.1.re := by linarith
    have hqn1 : 1 < ‖p'.1‖ := lt_of_lt_of_le (by linarith) ((le_of_lt h1).trans (Complex.re_le_norm p'.1))
    have hQn1 : 1 < ‖p'.2‖ := by linarith
    have hlog0 : 0 ≤ Real.log ‖p'.2‖ := Real.log_nonneg hQn1.le
    have hQre : 0 < p'.2.re := by
      have : 0 ≤ s₀ * Real.log ‖p'.2‖ := mul_nonneg (by linarith) hlog0
      rw [Complex.sub_re] at h3; linarith
    refine ⟨by linarith, h2, ?_, ?_, ?_⟩
    · calc Φ.slope * Real.log ‖p'.2‖ ≤ s₀ * Real.log ‖p'.2‖ :=
            mul_le_mul_of_nonneg_right hs₀_Φ hlog0
        _ < (p'.2 - p'.1).re := h3
    · have := mul_le_mul_of_nonneg_right hα₀Φ hqre.le; linarith
    · have := mul_le_mul_of_nonneg_right hα₀Φ hQre.le; linarith
  obtain ⟨J, hJθ, hJs, hJα, hJroom, hJjet⟩ :=
    additiveA_chargeJetPart_of_wideExtension hc' Φ C (le_trans hθθ' hC') hamp hpar
      h₁Φθ (by linarith) hs₁_one hα₁ hr_clock (fun Q hQ => hlog Q (by linarith))
      hball_wideΦ hM0 hF_an hF_bnd (fun _ _ _ _ => rfl)
  let d := additiveASlowDenominator S
  have hd : 0 < d := additiveASlowDenominator_pos S
  let r := additiveAChargeRadius d
  have hr : 0 < r := additiveAChargeRadius_pos d
  obtain ⟨B_desc, hB_desc⟩ := hdesc a K C hC' hamp hpar
  have hF_an0 := fun upper =>
    additiveAChargeBase_analytic hc' Φ C hΦθ₀ hs₀_Φ hα₀Φ upper
  have harg₀ : ∀ (upper : Bool) (q Q : ℂ), (q, Q) ∈ additiveAClockRoom θ₀ s₀ α₀ upper →
      chargeArguments d q Q ∈ Metric.ball 0 (r / 2) :=
    fun upper _ _ hqQ => chargeArguments_mem_ball hd hθ₀1.le upper hqQ
  have D_words : ∀ word, ∃ D : AdditiveChargeDescription d r
      (additiveAClockRoom J.threshold J.slope J.angle)
      (additiveInnerRoom J.threshold J.angle) J.room 1 64 (J.jet word), D.FringeAnchorStable := by
    intro word
    rw [hJθ, hJs, hJα, hJroom, hJjet]
    exact additiveChargeDescription_wordJets (PrimitiveCertificate.additiveA S C) hd hr
      hθ₀1 hα₀ harg₀ hF_an0 B_desc hB_desc h₁θ₀ h₁s₀ hα₁ hα₁₀ hαθ hρ_room hU_ball word
  choose D_words hD_words using D_words
  have harg : ∀ (upper : Bool) (q Q : ℂ),
      (q, Q) ∈ additiveAClockRoom J.threshold J.slope J.angle upper →
        chargeArguments d q Q ∈ Metric.ball 0 (r / 2) := by
    intro upper q Q hqQ
    rw [hJθ, hJs, hJα] at hqQ
    exact chargeArguments_mem_ball hd (by linarith) upper hqQ
  refine ⟨additiveChargeDataOfParts J d hd r hr harg D_words hD_words, ?_, ?_⟩
  · change J.threshold < C.threshold
    rw [hJθ]; linarith
  · intro y hy
    change complexify y ∈ J.room
    rw [hJroom]
    exact hU_closure y hy

end Hilbert16.AdditiveA
