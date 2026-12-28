import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ChargeDescriptionDeriv
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapAnchorStep
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapDerivStep
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
/-! # Charge descriptions of the word jets, with the ratio cap

The word jets of a charge description whose fringe fields are read only where the ratio argument
stays within a fixed factor of its actual size, `‖ζ 0‖ ^ d * R < ratioCap * ‖q‖`.
Source: `06-additive.tex:780–781,970–976,1077–1078,1197–1208,1321–1335`. -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint
open Hilbert16.AdditiveA (additiveAClockRoom additiveInnerRoom chargeArguments)

namespace WordJets

/-- The spreads of the word-jet schedule are at most `2`. -/
private lemma wordJetSpread_le_two (m k : ℕ) : wordJetSpread m k ≤ 2 := by
  unfold wordJetSpread
  split_ifs with hk
  · exact le_rfl
  · have hfrac : ((m - k : ℕ) : ℝ) / (3 * (m : ℝ)) ≤ 1 := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · simp [hm]
      · rw [div_le_one (by positivity)]
        have : ((m - k : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m k
        have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        linarith
    linarith

/-- The word-jet induction with the ratio cap (the statement of
`additiveChargeDescription_wordJets`). -/
private theorem additiveChargeDescription_wordJets_aux {a : ℕ} {K : ScalarKernel a}
    (model : PrimitiveCertificate K) {F : ℂ → ℂ → ComplexSpace a → ℂ} {d : ℕ}
    {r θ₀ s₀ α₀ : ℝ} {U₀ : Set (ComplexSpace a)} (hd : 0 < d) (hr : 0 < r) (hθ₀ : 1 < θ₀)
    (hα₀ : 0 < α₀)
    (harg : ∀ (upper : Bool) (q Q : ℂ), (q, Q) ∈ additiveAClockRoom θ₀ s₀ α₀ upper →
      chargeArguments d q Q ∈ Metric.ball 0 (r / 2))
    (hF : ∀ upper : Bool, AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ × ComplexSpace a => F p.1 p.2.1 p.2.2)
      {p | (p.1, p.2.1) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper ∧ p.2.2 ∈ U₀})
    (B : AdditiveChargeDescription d (2 * r) (additiveWideClockRoom θ₀ s₀ α₀)
      (additiveInnerRoom θ₀ α₀) U₀ 2 128 F)
    (hB : B.FringeAnchorStable)
    {θ s α ρ : ℝ} {U : Set (ComplexSpace a)} (hθ : θ₀ + 2 ≤ θ) (hs : s₀ + 1 ≤ s) (hα : 0 < α)
    (hα' : 2 * α ≤ α₀) (hαθ : 1 ≤ α * θ) (hρ : 0 < ρ) (hU : ∀ w ∈ U, Metric.ball w ρ ⊆ U₀)
    (word : List (Fin a)) :
    ∃ D : AdditiveChargeDescription d r (additiveAClockRoom θ s α) (additiveInnerRoom θ α) U 1 64
      (additiveWordJet model F word), D.FringeAnchorStable := by
  have _ := hαθ
  by_cases hnil : word = []
  · subst hnil
    have hcl : ∃ T_cl : ℝ, ∀ (upper : Bool) {q Q : ℂ},
        (q, Q) ∈ additiveAClockRoom θ s α upper → T_cl < ‖Q‖ →
          (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper :=
      ratioClockRoom_eventually_subset (le_refl 3) (by norm_num) hθ₀.le
        (by linarith) (by linarith) hα (by linarith)
    exact ⟨_, capChargeDescription_mono_fringeAnchorStable hr (by linarith) hcl
      (fun upper => additiveInnerRoom_mono (by linarith) (by linarith) (by linarith) upper)
      (subset_of_ball_subset hρ hU) zero_lt_one (by norm_num) (by norm_num) rfl hB⟩
  · let m : ℕ := word.length
    have hm : 0 < m := by
      cases word with
      | nil => exact absurd rfl hnil
      | cons _ _ => exact Nat.succ_pos _
    obtain ⟨T_wide, _, hT_wide⟩ := wide_argMem_of_clockRoom_argMem hd hr hθ₀ hα₀ harg
    have step : ∀ k : ℕ, k ≤ m →
        ∃ D : AdditiveChargeDescription d (wordJetAngle (2 * r) r m k)
          (ratioClockRoom (wordJetKappa m k) (wordJetTheta θ₀ θ m k)
            (wordJetTheta s₀ s m k) (wordJetAngle α₀ α m k))
          (additiveInnerRoom (wordJetTheta θ₀ θ m k) (wordJetAngle α₀ α m k))
          (wordJetRoom U₀ U ρ m k)
          (wordJetSpread m k) (wordJetAngle 128 64 m k)
          (additiveWordJet model F (word.drop (m - k))), D.FringeAnchorStable := by
      intro k
      induction k with
      | zero =>
        intro _
        have hdrop : word.drop (m - 0) = [] := by simp [m]
        rw [hdrop, wordJetAngle_zero, wordJetKappa_zero, wordJetTheta_zero,
          wordJetTheta_zero, wordJetAngle_zero, wordJetRoom_zero, wordJetSpread_zero,
          wordJetAngle_zero]
        exact ⟨B, hB⟩
      | succ k ih =>
        intro hk1
        have hk : k < m := Nat.lt_of_succ_le hk1
        obtain ⟨B_k, hB_k⟩ := ih hk.le
        have hV_k : ∃ T_V : ℝ, ∀ (upper : Bool) {q Q : ℂ},
            (q, Q) ∈ ratioClockRoom (wordJetKappa m k) (wordJetTheta θ₀ θ m k)
              (wordJetTheta s₀ s m k) (wordJetAngle α₀ α m k) upper → T_V < ‖Q‖ →
                (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper := by
          by_cases hk0 : k = 0
          · subst hk0
            refine ⟨0, fun upper q Q hqQ _ => ?_⟩
            simpa [wordJetKappa_zero, wordJetTheta_zero, wordJetAngle_zero,
              ratioClockRoom_three] using hqQ
          · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
            exact ratioClockRoom_eventually_subset (le_refl 3)
              (wordJetKappa_gt_three hm hk_pos) hθ₀.le
              (wordJetTheta_gt hm hk_pos (by linarith))
              (wordJetTheta_gt hm hk_pos (by linarith))
              (lt_of_lt_of_le hα (wordJetAngle_ge hm hk.le (by linarith)))
              (wordJetAngle_lt_zero hm hk_pos (by linarith))
        have harg_k : ∃ T_arg : ℝ, ∀ (upper : Bool) {q Q : ℂ},
            (q, Q) ∈ ratioClockRoom (wordJetKappa m k) (wordJetTheta θ₀ θ m k)
              (wordJetTheta s₀ s m k) (wordJetAngle α₀ α m k) upper → T_arg < ‖Q‖ →
                chargeArguments d q Q ∈ Metric.ball 0 (wordJetAngle (2 * r) r m k) := by
          obtain ⟨T_V, hT_V⟩ := hV_k
          refine ⟨max T_V T_wide, fun upper q Q hqQ hQT => ?_⟩
          have hw_mem := hT_V upper hqQ (lt_of_le_of_lt (le_max_left _ _) hQT)
          have hball39 := hT_wide upper hw_mem (lt_of_le_of_lt (le_max_right _ _) hQT)
          have hr_le_k : 39 * r / 40 ≤ wordJetAngle (2 * r) r m k :=
            le_trans (by linarith) (wordJetAngle_ge hm hk.le (by linarith))
          exact Metric.ball_subset_ball hr_le_k hball39
        have hF_k : ∀ upper : Bool, AnalyticOnNhd ℂ
            (fun p : ℂ × ℂ × ComplexSpace a =>
              additiveWordJet model F (word.drop (m - k)) p.1 p.2.1 p.2.2)
            {p | (p.1, p.2.1) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper ∧ p.2.2 ∈ U₀} :=
          fun upper => additiveWordJet_analytic model (hF upper) (word.drop (m - k))
        have hidx : m - (k + 1) < word.length := by omega
        have hsub_eq : m - (k + 1) + 1 = m - k := by omega
        have hdrop_eq : word.drop (m - (k + 1)) = word[m - (k + 1)] :: word.drop (m - k) := by
          rw [List.drop_eq_getElem_cons hidx, hsub_eq]
        let j : Fin a := word[m - (k + 1)]
        let v_q : ℂ := ((model.clock 0 (Pi.single j (1 : ℝ)) : ℝ) : ℂ)
        let v_Q : ℂ := ((model.clock 1 (Pi.single j (1 : ℝ)) : ℝ) : ℂ)
        let v_w : ComplexSpace a := complexify (model.withoutClocks (Pi.single j (1 : ℝ)))
        have hδ_w : 0 < ρ / (2 * (m : ℝ)) := div_pos hρ (by
          have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
          positivity)
        have hcap' : 0 < wordJetAngle 128 64 m (k + 1) :=
          lt_of_lt_of_le (by norm_num) (wordJetAngle_ge hm hk1 (by norm_num))
        have hcap_sp : 4 * wordJetSpread m k < wordJetAngle 128 64 m k := by
          have h1 := wordJetSpread_le_two m k
          have h2 : (64 : ℝ) ≤ wordJetAngle 128 64 m k := wordJetAngle_ge hm hk.le (by norm_num)
          linarith
        have hB_next := capAdditiveChargeDescription_derivStep_fringeAnchorStable hd
          (lt_of_lt_of_le hr (wordJetAngle_ge hm hk1 (by linarith)))
          (wordJetAngle_strictAnti hm (by linarith) k)
          (wordJetKappa_ge_three hm)
          (wordJetKappa_strictMono hm hk)
          (le_trans hθ₀.le (wordJetTheta_ge (by linarith) m k))
          (wordJetTheta_strictMono hm (by linarith) k)
          (wordJetTheta_strictMono hm (by linarith) k)
          (lt_of_lt_of_le hα (wordJetAngle_ge hm hk1 (by linarith)))
          (wordJetAngle_strictAnti hm (by linarith) k)
          hδ_w
          (wordJetRoom_step hρ hU hk)
          (wordJetRoom_subset_U₀ hρ hU hm k)
          (wordJetSpread_ge_one m (k + 1))
          (wordJetSpread_strictAnti hm hk)
          (wordJet_cross hm hk)
          hcap' (wordJetAngle_strictAnti hm (by norm_num) k) hcap_sp
          hF_k hV_k harg_k B_k hB_k v_q v_Q v_w
        rw [hdrop_eq]
        exact ⟨_, hB_next⟩
    obtain ⟨B_m, hB_m⟩ := step m (le_refl m)
    have hdrop0 : word.drop (m - m) = word := by simp
    revert B_m hB_m
    rw [hdrop0, wordJetAngle_self (2 * r) r hm, wordJetKappa_self hm,
      wordJetTheta_self θ₀ θ hm, wordJetTheta_self s₀ s hm, wordJetAngle_self α₀ α hm,
      wordJetRoom_self U₀ U ρ hm, wordJetSpread_self hm, wordJetAngle_self 128 64 hm]
    exact fun B_m hB_m => ⟨B_m, hB_m⟩

end WordJets

/-- A charge description of a function on the wide clock rooms, with spread `2`, radius `2r` and
ratio cap `128`, whose small arguments lie in the ball of radius `r / 2` on the base clock room and
whose fringe is stable under neighbouring finite anchors, gives a charge description of each of its
word jets on clock rooms with unit margins inside them, with spread `1`, radius `r` and ratio cap `64`,
again stable under neighbouring finite anchors.
Source: `06-additive.tex:780–781,970–976,1077–1078,1197–1208,1321–1335`. -/
theorem additiveChargeDescription_wordJets {a : ℕ} {K : ScalarKernel a}
    (model : PrimitiveCertificate K) {F : ℂ → ℂ → ComplexSpace a → ℂ} {d : ℕ}
    {r θ₀ s₀ α₀ : ℝ} {U₀ : Set (ComplexSpace a)} (hd : 0 < d) (hr : 0 < r) (hθ₀ : 1 < θ₀)
    (hα₀ : 0 < α₀)
    (harg : ∀ (upper : Bool) (q Q : ℂ), (q, Q) ∈ additiveAClockRoom θ₀ s₀ α₀ upper →
      chargeArguments d q Q ∈ Metric.ball 0 (r / 2))
    (hF : ∀ upper : Bool, AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ × ComplexSpace a => F p.1 p.2.1 p.2.2)
      {p | (p.1, p.2.1) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper ∧ p.2.2 ∈ U₀})
    (B : AdditiveChargeDescription d (2 * r) (additiveWideClockRoom θ₀ s₀ α₀)
      (additiveInnerRoom θ₀ α₀) U₀ 2 128 F)
    (hB : B.FringeAnchorStable)
    {θ s α ρ : ℝ} {U : Set (ComplexSpace a)} (hθ : θ₀ + 2 ≤ θ) (hs : s₀ + 1 ≤ s) (hα : 0 < α)
    (hα' : 2 * α ≤ α₀) (hαθ : 1 ≤ α * θ) (hρ : 0 < ρ) (hU : ∀ w ∈ U, Metric.ball w ρ ⊆ U₀)
    (word : List (Fin a)) :
    ∃ D : AdditiveChargeDescription d r (additiveAClockRoom θ s α) (additiveInnerRoom θ α) U 1 64
      (additiveWordJet model F word), D.FringeAnchorStable :=
  WordJets.additiveChargeDescription_wordJets_aux model hd hr hθ₀ hα₀ harg hF B hB hθ hs hα hα'
    hαθ hρ hU word

end Hilbert16.AdditiveB
