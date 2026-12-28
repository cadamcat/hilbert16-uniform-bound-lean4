import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ChargeDescriptionDeriv
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapAnchorBasic
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapAnchorDeriv
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapDerivInner
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapDerivStep
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapDerivTail
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapDerivW
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapEmit
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapPiece
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapProfileEuler
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapProfileShear
import Hilbert16.Blueprint.Controls
/-! # Neighbouring anchors through one derivative step of a capped description

The derived kernel pieces of anchor-stable base pieces are anchor-stable, so one derivative step
and the restriction of a capped charge description keep its anchor stability.
Source: `06-additive.tex:780–781,970–976,1077–1078,1197–1208`. -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint
open Hilbert16.AdditiveA (additiveAClockRoom additiveInnerRoom)

namespace WordJets

open Hilbert16.AdditiveA
open scoped BigOperators

/-- Each piece that the derivative emission attaches to a base index is anchor-stable when the
base piece is. -/
theorem capDerivFringeEmit_anchorStable {a : ℕ} (d n : ℕ) {radius radius' : ℝ}
    {inner inner' : Set ℂ} {room room' : Set (ComplexSpace a)}
    {spread spread' δ_in δ_w cap cap' : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius)
    (hsp' : 0 < spread') (hsp_lt : spread' < spread)
    (hδ_in : 0 < δ_in) (hin_ball : ∀ q ∈ inner', Metric.ball q δ_in ⊆ inner)
    (hin_gt : ∀ q ∈ inner', 1 < ‖q‖)
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (hcap' : 0 < cap') (hcap_lt : cap' < cap)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (basePiece : ℤ × ℤ × ℕ × ℕ → CapPiece a d radius inner room spread cap)
    (hbase : ∀ π, (basePiece π).AnchorStable) (π : ℤ × ℤ × ℕ × ℕ)
    (e : (ℤ × ℤ × ℕ × ℕ) × CapPiece a d radius' inner' room' spread' cap')
    (he : e ∈ capDerivFringeEmit d n hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom
      hcap' hcap_lt v_q v_Q v_w basePiece π) :
    e.2.AnchorStable := by
  have hMm := CapPiece.AnchorStable.mono hr' hr_lt.le (subset_of_ball_subset hδ_in hin_ball)
    (subset_of_ball_subset hδ_w hroom) hsp' hsp_lt.le hcap_lt.le (hbase π)
  have hMi := CapPiece.AnchorStable.mono (cap' := cap) hr' hr_lt.le Subset.rfl
    (subset_of_ball_subset hδ_w hroom) (hsp'.trans hsp_lt) (le_refl spread) le_rfl (hbase π)
  have hMw := CapPiece.AnchorStable.mono hr' hr_lt.le (subset_of_ball_subset hδ_in hin_ball)
    Subset.rfl hsp' hsp_lt.le hcap_lt.le (hbase π)
  have hMr := CapPiece.AnchorStable.mono (cap' := cap) (hr'.trans hr_lt) (le_refl radius)
    (subset_of_ball_subset hδ_in hin_ball) (subset_of_ball_subset hδ_w hroom) hsp' hsp_lt.le
    le_rfl (hbase π)
  have hMrc := CapPiece.AnchorStable.mono (hr'.trans hr_lt) (le_refl radius)
    (subset_of_ball_subset hδ_in hin_ball) (subset_of_ball_subset hδ_w hroom) hsp' hsp_lt.le
    hcap_lt.le (hbase π)
  unfold capDerivFringeEmit at he
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact CapPiece.AnchorStable.scale hsp' _ _ hMm
  · exact CapPiece.AnchorStable.scale hsp' _ _ hMm
  · exact CapPiece.AnchorStable.scale hsp' _ _ hMm
  · exact CapPiece.AnchorStable.scale hsp' _ _ hMm
  · exact CapPiece.AnchorStable.scale hsp' _ _ hMm
  · exact CapPiece.AnchorStable.derivInner hr' hsp' hsp_lt (capInnerDelta_pos hδ_in hcap' hcap_lt)
      (capInnerBall hin_ball) hin_gt (hcap'.trans hcap_lt) (min_le_right _ _) v_q hMi
  · exact CapPiece.AnchorStable.derivW hr' hsp' hδ_w hroom v_w hMw
  · exact CapPiece.AnchorStable.profileEuler hr' hr_lt hsp' hcap' hcap_lt _ _ hMr
  · exact CapPiece.AnchorStable.profileEuler hr' hr_lt hsp' hcap' hcap_lt _ _ hMr
  · exact CapPiece.AnchorStable.profileEuler hr' hr_lt hsp' hcap' hcap_lt _ _ hMr
  · exact CapPiece.AnchorStable.profileEuler hr' hr_lt hsp' hcap' hcap_lt _ _ hMr
  · exact CapPiece.AnchorStable.profileShear hr' hr_lt hsp' _ hMrc
  · exact CapPiece.AnchorStable.profileShear hr' hr_lt hsp' _ hMrc
  · exact CapPiece.AnchorStable.derivTailLinear hr' hr_lt hsp' _ _ _ hMrc
  · exact CapPiece.AnchorStable.derivTailLinear hr' hr_lt hsp' _ _ _ hMrc
  · exact CapPiece.AnchorStable.derivTailLinear hr' hr_lt hsp' _ _ _ hMrc
  · exact CapPiece.AnchorStable.derivTailLinear hr' hr_lt hsp' _ _ _ hMrc
  · exact CapPiece.AnchorStable.derivTailLinear hr' hr_lt hsp' _ _ _ hMrc
  · exact CapPiece.AnchorStable.derivTailLinear hr' hr_lt hsp' _ _ _ hMrc

/-- The derived kernel pieces of anchor-stable base pieces are anchor-stable. -/
theorem capDerivKernelPiece_anchorStable {a : ℕ} (d n : ℕ) {radius radius' : ℝ}
    {inner inner' : Set ℂ} {room room' : Set (ComplexSpace a)}
    {spread spread' δ_in δ_w cap cap' : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius)
    (hsp' : 0 < spread') (hsp_lt : spread' < spread)
    (hδ_in : 0 < δ_in) (hin_ball : ∀ q ∈ inner', Metric.ball q δ_in ⊆ inner)
    (hin_gt : ∀ q ∈ inner', 1 < ‖q‖)
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (hcap' : 0 < cap') (hcap_lt : cap' < cap)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (S : Finset (ℤ × ℤ × ℕ × ℕ))
    (basePiece : ℤ × ℤ × ℕ × ℕ → CapPiece a d radius inner room spread cap)
    (hbase : ∀ π, (basePiece π).AnchorStable) (π' : ℤ × ℤ × ℕ × ℕ) :
    (capDerivKernelPiece d n hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom hcap' hcap_lt
      v_q v_Q v_w S basePiece π').AnchorStable := by
  unfold capDerivKernelPiece
  refine CapPiece.AnchorStable.listSum hr' hsp' _ ?_
  intro X hX
  unfold filterSnd at hX
  obtain ⟨e, he, hfe⟩ := List.mem_filterMap.1 hX
  have hEX : e.2 = X := by
    split_ifs at hfe
    exact Option.some.inj hfe
  obtain ⟨π₀, -, hπ⟩ := List.mem_flatMap.1 he
  rw [← hEX]
  exact capDerivFringeEmit_anchorStable d n hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom
    hcap' hcap_lt v_q v_Q v_w basePiece hbase π₀ e hπ

/-- One derivative step keeps the anchor stability of a capped charge description. -/
theorem capAdditiveChargeDescription_derivStep_fringeAnchorStable {a d : ℕ} (hd : 0 < d)
    {radius radius' : ℝ} (hr' : 0 < radius') (hr_lt : radius' < radius)
    {κ θ s α κ' θ' s' α' : ℝ}
    (hκ : 3 ≤ κ) (hκ_lt : κ < κ')
    (hθ : 1 ≤ θ) (hθ_lt : θ < θ')
    (hs_lt : s < s')
    (hα' : 0 < α') (hα_lt : α' < α)
    {room room' U₀ : Set (ComplexSpace a)} {δ_w : ℝ}
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room) (hrm_U₀ : room ⊆ U₀)
    {spread spread' : ℝ} (hsp' : 1 ≤ spread') (hsp_lt : spread' < spread)
    (hcross : 4 * spread' < κ * spread)
    {cap cap' : ℝ} (hcap' : 0 < cap') (hcap_lt : cap' < cap) (hcap_sp : 4 * spread < cap)
    {V : Bool → Set (ℂ × ℂ)} {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (hF : ∀ upper : Bool, AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ × ComplexSpace a => F p.1 p.2.1 p.2.2)
      {p | (p.1, p.2.1) ∈ V upper ∧ p.2.2 ∈ U₀})
    (hV : ∃ T_V : ℝ, ∀ (upper : Bool) {q Q : ℂ},
      (q, Q) ∈ ratioClockRoom κ θ s α upper → T_V < ‖Q‖ → (q, Q) ∈ V upper)
    (harg_clocks : ∃ T_arg : ℝ, ∀ (upper : Bool) {q Q : ℂ},
      (q, Q) ∈ ratioClockRoom κ θ s α upper → T_arg < ‖Q‖ →
        chargeArguments d q Q ∈ Metric.ball 0 radius)
    (B : AdditiveChargeDescription d radius (ratioClockRoom κ θ s α)
      (additiveInnerRoom θ α) room spread cap F)
    (hB : B.FringeAnchorStable) (v_q v_Q : ℂ) (v_w : ComplexSpace a) :
    (capAdditiveChargeDescription_derivStep hd hr' hr_lt hκ hκ_lt hθ hθ_lt hs_lt hα' hα_lt hδ_w
      hroom hrm_U₀ hsp' hsp_lt hcross hcap' hcap_lt hcap_sp hF hV harg_clocks B v_q v_Q v_w
      ).FringeAnchorStable :=
  fun upper n π' => capDerivKernelPiece_anchorStable d n _ _ _ _ _ _ _ _ _ _ _ v_q v_Q v_w _ _
    (fun π => CapPiece.AnchorStable.ofBase hB upper n π) π'

/-- Restricting a capped charge description keeps its anchor stability. -/
theorem capChargeDescription_mono_fringeAnchorStable {a d : ℕ}
    {radius radius' : ℝ} (hr' : 0 < radius') (hr_le : radius' ≤ radius)
    {clocks clocks' : Bool → Set (ℂ × ℂ)}
    (hcl : ∃ T_cl : ℝ, ∀ (upper : Bool) {q Q : ℂ},
      (q, Q) ∈ clocks' upper → T_cl < ‖Q‖ → (q, Q) ∈ clocks upper)
    {inner inner' : Bool → Set ℂ} (hin : ∀ upper, inner' upper ⊆ inner upper)
    {room room' : Set (ComplexSpace a)} (hrm : room' ⊆ room)
    {spread spread' : ℝ} (hsp' : 0 < spread') (hsp_le : spread' ≤ spread)
    {cap cap' : ℝ} (hcap_le : cap' ≤ cap)
    {F F' : ℂ → ℂ → ComplexSpace a → ℂ} (hF_eq : F = F')
    {B : AdditiveChargeDescription d radius clocks inner room spread cap F}
    (hB : B.FringeAnchorStable) :
    (capChargeDescription_mono hr' hr_le hcl hin hrm hsp' hsp_le hcap_le hF_eq B
      ).FringeAnchorStable := by
  intro upper n π
  obtain ⟨G, c, A, P, hG, hc, hA, hP, hstable⟩ := hB upper n π
  refine ⟨G, c, A, P, hG, hc, hA, hP, ?_⟩
  intro j R R' q ζ w hR hRR' hR' hq hqR hζ hw hcap
  have hRpos : 0 < R := pos_of_norm_lt_mul hsp' hqR
  have hqR_base : ‖q‖ < spread * R :=
    lt_of_lt_of_le hqR (mul_le_mul_of_nonneg_right hsp_le hRpos.le)
  have hζ_base : ζ ∈ Metric.ball 0 radius := Metric.ball_subset_ball hr_le hζ
  change ‖B.fringe upper n π j R q ζ w - B.fringe upper n π j R' q ζ w‖ ≤ _
  exact hstable j R R' q ζ w hR hRR' hR' (hin upper hq) hqR_base hζ_base (hrm hw)
    (hcap.trans_le (mul_le_mul_of_nonneg_right hcap_le (norm_nonneg _)))

end WordJets

end Hilbert16.AdditiveB
