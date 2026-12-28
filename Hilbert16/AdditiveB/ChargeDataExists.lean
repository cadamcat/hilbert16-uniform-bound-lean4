import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.Pending.ChargeBase
import Hilbert16.AdditiveB.Pending.ChargeBaseAnalytic
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio
import Hilbert16.AdditiveB.Pending.ChargeJetPart
import Hilbert16.AdditiveB.Pending.ChargeRoomChoice
import Hilbert16.AdditiveB.Pending.ChargeRoomFacts
import Hilbert16.AdditiveB.TerminalData
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# Charge data of the residual additive passage

Retain the coefficients of the residual transformation and drift with
`min (a, b_f) ≤ K` (`t^{[K]}`, `𝒞^{[K]}`): invert `u ↦ u + t^{[K]}(q, E, H, u)` at
the inner clock, solve `u' = 𝒞^{[K]}` along the endpoint path, and transform back
with `z = u + t^{[K]}(p, E, H, u)` at the outer endpoint. Against the continued
passage the residual is `O(C_K |Q|^{C_K} |P|^{K+1})` (charge suppression on the
polygon and Gronwall along the path). With the charge factor in the endpoint
fast arguments replaced by a dummy variable, the three operations are analytic
and bounded for `|P_dummy| ≤ |Q|^{-C_K}`, and Cauchy's formula gives the finite
charge expansion; each coefficient is a finite slow construction (pure-left
inverse kernel at `q`, nested balanced integrals as triangular transfer entries,
the final transformation), with explicit power prefactors. Outer kernels at the
endpoint are optimal polynomials in `Q⁻¹`; inner kernels at `q` are taken at a
finite outer anchor, with their optimal `q⁻¹` series and their infinite-anchor
jets as the two retirements.

Assembly: the charge description of the continued passage on wide rooms
(`exists_additiveB_chargeBase`), passed to every word jet
(`additiveChargeDescription_wordJets`), with the rooms and jets of
`additiveB_chargeJetPart` on clock rooms chosen by `additiveB_chargeRoom_choice`
and the bounded room of fraction `3/2` (`additiveBChargeRoom_facts`).

Source: `06-additive.tex:1090–1208` (residual expansion),
`:1279–1434` (retirements), `:729–960` (slow primitives and their anchors).
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.AdditiveA

/-- From the continued residual passage: for fractions up to a fixed one (depending only on the
room data) and thresholds beyond the passage's, every fitting certificate has charge data whose
threshold is below the certificate's and whose room contains the complexified closed bounded
box. Source: `06-additive.tex:1090–1208,1279–1434`. -/
theorem exists_additiveB_chargeData : ∃ c : AdditiveBRoomData → ℝ, (∀ D, 0 < c D) ∧
    ∀ {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
      {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ},
      0 < c' → c' ≤ c (additiveBRoomData S) → AdditiveBComplexPassage P c' θ →
      ∃ θ' : ℝ, θ ≤ θ' ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveBCertificate K S), θ' ≤ C.threshold →
          C.amplitude ≤ c' *
            min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
              (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) →
          C.inputRadius ≤ c' * P.ordinaryRadius →
          C.parameterSlack ≤ c' * P.ordinaryRadius →
          ∃ X : AdditiveChargeData K (.additiveB S C), X.threshold < C.threshold ∧
            ∀ y ∈ additiveBBoundedClosure C, complexify y ∈ X.room := by
  obtain ⟨c, hc, hbase⟩ := exists_additiveB_chargeBase
  refine ⟨c, hc, ?_⟩
  intro S T A P c' θ hc' hcc Pc
  obtain ⟨θ', θ₀, s₀, α₀, r, d, hθθ', hθ₀, hs₀, hα₀, hα₀', hd, hr, harg, hdesc⟩ :=
    hbase P hc' hcc Pc
  have hPθ : 1 < Pc.threshold := lt_of_le_of_lt (le_max_left 1 _) Pc.threshold_large
  obtain ⟨θ₁, s₁, α₁, T₀, h₁θ₀, h₁θ, h₁s₀, h₁s, hα₁, hα₁₀, hα₁P, hαθ, hT₀, hlog, hmono⟩ :=
    additiveB_chargeRoom_choice (θ₀ := θ₀) (s₀ := s₀) (α₀ := α₀) (θ := Pc.threshold)
      (s := Pc.slope) (α := Pc.angle)
      (by linarith) hα₀ Pc.angle_positive
  refine ⟨max θ' (max (θ₁ + 1) T₀), le_trans hθθ' (le_max_left _ _), ?_⟩
  intro a K C hC hamp hin hpar
  have hC' : θ' ≤ C.threshold := le_trans (le_max_left _ _) hC
  have hC₁ : θ₁ + 1 ≤ C.threshold := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC
  have hCT : T₀ ≤ C.threshold := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC
  have hCl : 1 < C.threshold := C.threshold_large
  obtain ⟨_, _, hUclosure, ρ, hρ, hUρ⟩ := additiveBChargeRoom_facts P hc' C hamp hin hpar
  obtain ⟨J, hJθ, hJs, hJα, hJroom, hJjet⟩ :=
    additiveB_chargeJetPart hc' Pc C (le_trans hθθ' hC') hamp hin hpar h₁θ (by linarith) h₁s hα₁
      hα₁P hαθ (fun Q hQ => hlog Q (by linarith))
  obtain ⟨B, hB⟩ := hdesc a K C hC' hamp hin hpar
  have D : ∀ word, ∃ D : AdditiveChargeDescription d r
      (additiveAClockRoom J.threshold J.slope J.angle)
      (additiveInnerRoom J.threshold J.angle) J.room 1 64 (J.jet word), D.FringeAnchorStable := by
    intro word
    rw [hJθ, hJs, hJα, hJroom, hJjet]
    exact additiveChargeDescription_wordJets (PrimitiveCertificate.additiveB S C) hd hr
      (by linarith) hα₀ harg
      (fun upper => additiveBChargeBase_analytic hc' Pc C hθ₀ hs₀ hα₀' upper) B hB
      h₁θ₀ h₁s₀ hα₁ hα₁₀ hαθ hρ hUρ word
  choose D hD using D
  refine ⟨additiveChargeDataOfParts J d hd r hr ?_ D hD, ?_, ?_⟩
  · intro upper q Q hqQ
    rw [hJθ, hJs, hJα] at hqQ
    exact harg upper q Q (hmono upper hqQ)
  · show J.threshold < C.threshold
    rw [hJθ]
    linarith
  · intro y hy
    show complexify y ∈ J.room
    rw [hJroom]
    exact hUclosure y hy

end Hilbert16.AdditiveB
