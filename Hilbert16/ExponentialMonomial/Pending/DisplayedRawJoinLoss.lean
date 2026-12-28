import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundBound
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPointGrowth
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.ExpLinear
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialSkeleton
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.TaylorGrowth
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.FormalRateTranslation
/-!
# Loss control of the displayed raws, with the later-band join factors
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section RawInputLeaves

variable (F) (C : PacketCore Tag F n b) (γ : Space m)
  (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
  {R Q : PacketRequest m n k b}
  (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
  (ι : Type) (A_base : ControlledPacketTests F b Q ι)
  (E_base : ∀ i, PacketEvaluation C (A_base.test i))
  (B_base : DifferentiatedPacketBounds A_base E_base)

/- Task sheet. Source: 03-separation.tex:197–202 (later-rate losses at a join are o(V_i));
04-calculus.tex:305–310,315–354,407–415,425–429.
Idea: the proof of `displayedRawLoss_exists` (ExponentialMonomial/MonomialSkeleton.lean) with the
same `κ = max 1 (2 D)` and `κ' = D (Bf + 1) + Ml`, plus the clause `DisplayedRawJoinLoss`: at a
point `z` where the base later-band factors are bounded by `X = eta · V_j + c` (`V_j = joinCost j z.re`), a displayed raw of a band `l > j` is a finite sum of
Taylor terms in base background raws of band `l`, `exp (∑ p_l b_l)` and `exp (-∑ μ_l Z_l)` with the
scales of the band-`l` determination; the dependency identity bounds `Re b_l` by a multiple of
`X` (scale clause of `JoinFactorsBoundedAt`), so every jet has logarithmic size at most
`κ X + κ'` exactly as in the cutoff case, with `X ≥ 0` from the scale clause at `l' = l`. The
background raws, backgrounds and scales of the displayed evaluations are the base ones, bounded
by `X ≤ κ X + κ'` (`κ ≥ 1`, `κ' ≥ 0`).
Constants: those of `displayedRawLoss_exists`. [critical]
-/
/-- Loss control of the displayed raws at cutoff sources and at the later-band
join factors, with one factor and shift.
Source: 03-separation.tex:197–202; 04-calculus.tex:305–310,315–354,407–415,425–429. -/
theorem displayedRawLoss_join_exists :
    ∃ κ κ' : ℝ, DisplayedRawLoss F C γ scaleCoeff scaleRep h_src A_base E_base B_base κ κ' ∧
      DisplayedRawJoinLoss F C γ scaleCoeff scaleRep h_src A_base E_base B_base κ κ' := by
  classical
  obtain ⟨Ml, hMl0, hleaf⟩ := displayedLeafRaw_bounded F C γ scaleCoeff scaleRep h_src ι A_base E_base
  have hcB := A_base.commonBound_positive
  set Bf : ℝ := (Q.taylorOrder + 2 : ℝ) * A_base.commonBound *
    (1 + A_base.commonBound ^ 2) ^ (Q.taylorOrder + 1) with hBfdef
  have hBf : 0 ≤ Bf := by positivity
  let W := displayedMergeRequest F C γ scaleCoeff scaleRep R Q
  let keys := (displayedFactorKeys W.labels W.domainUses).toFinset
  set D := displayedRequestConst F C γ keys Q.derivatives with hDdef
  have hD0 : 0 ≤ D := displayedRequestConst_nonneg F C γ _ _
  have hreqQ : ∀ {sign j α l},
      RequestedBackgroundLabel (displayedSourceRequest F C γ scaleCoeff scaleRep R) sign j α l →
      RequestedBackgroundLabel Q sign j α l := by
    rintro sign j α l ⟨u, hu, hs, hbn, hlab⟩
    exact ⟨u, h_src.2.2.2.1 u hu, hs, hbn, hlab⟩
  have hWQ := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src
  have hreqMergeQ : ∀ {sign j α l},
      RequestedBackgroundLabel (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) sign j α l →
      RequestedBackgroundLabel Q sign j α l := by
    rintro sign j α l ⟨u, hu, hs, hbn, hlab⟩
    exact ⟨u, hWQ.2.2.2.1 u hu, hs, hbn, hlab⟩
  have hκone : 1 ≤ max 1 (2 * D) := le_max_left _ _
  have hshift0 : 0 ≤ D * (Bf + 1) + Ml := by positivity
  have hbound (X : ℝ) (hX : 0 ≤ X) :
      X ≤ max 1 (2 * D) * X + (D * (Bf + 1) + Ml) := by
    have hmul : 0 ≤ (max 1 (2 * D) - 1) * X :=
      mul_nonneg (sub_nonneg.mpr hκone) hX
    nlinarith
  refine ⟨max 1 (2 * D), D * (Bf + 1) + Ml,
    ⟨le_max_left _ _, by positivity, ?_⟩, ?_⟩
  · intro eta c heta hc i sign j z U hz hB sign' α demand word hw hd
    have hα := demand.requestedMainLabel
    set X := eta * U + c with hXdef
    have hX : 0 ≤ X :=
      le_trans (add_nonneg (abs_nonneg _) (logPlusNorm_nonneg _))
        (hB.2 sign j j le_rfl hz)
    have hκ := le_max_right 1 (2 * D)
    obtain ⟨d, β⟩ := α
    by_cases hdm : d.val < m
    · obtain ⟨j', rfl⟩ : ∃ j' : Fin m, d = j'.castSucc := ⟨⟨d.val, hdm⟩, Fin.ext rfl⟩
      have hzr : z ∈ ((A_base.test i).geometry.room sign' j').domain := by
        have h := PacketEvaluation.mem_room_of_mem_lossDomain (α := ⟨j'.castSucc, β⟩) (by simp) hd
        exact (A_base.test i).weaken_domain_subset hWQ h
      have hsub : ∀ v, v.Sublist word → v ∈ Q.derivatives :=
        fun v hv => Q.derivatives_sublist _ (hWQ.2.2.1 hw) v hv
      have main := demand.resolve_right (fun terminal => (Nat.ne_of_lt j'.isLt) terminal.1)
      have hx := hd
      unfold PacketEvaluation.lossDomain at hx
      rw [dif_pos (show j'.castSucc.val < m from j'.isLt)] at hx
      have hdomf := displayed_factor_mem F C γ scaleCoeff scaleRep h_src (E_base i)
        (sign := sign') (j := j') (α := β) hx.2
      have hY0 : 0 ≤ X + Bf := add_nonneg hX hBf
      have hb := displayedRaw_jet_le F C γ scaleCoeff scaleRep h_src (E_base i) sign' j' β hzr word
        hX hY0
        (fun f hf v hv => norm_le_exp_of_logPlusNorm (hB.1.2.1 sign' j' f.2 f.1
          (hreqQ (displayedFactor_requested_of_occurrence F C γ scaleCoeff scaleRep hα (Or.inl hf))) v (hsub v hv)
          (displayed_background_at_occurrence F C γ scaleCoeff scaleRep h_src (fun _ _ _ => Set.Subset.rfl) main (Or.inl hf))
          (hdomf f hf)))
        (fun l v hv => by
          rw [← (E_base i).background_zero_value l sign' j' v z hzr]
          exact norm_le_exp_of_logPlusNorm (hB.1.2.1 sign' j' 0 l
            (hreqQ (displayedFactor_requested_of_occurrence F C γ scaleCoeff scaleRep hα (f := (l, 0)) (Or.inr rfl))) v (hsub v hv)
            (displayed_background_at_occurrence F C γ scaleCoeff scaleRep h_src (fun _ _ _ => Set.Subset.rfl) main
            (f := (l, 0)) (Or.inr rfl))
          ((E_base i).background_zero_prefix l sign' j' hzr)))
        (fun l hl => by
          have h5 := hB.2 sign' j' l hl hzr
          have habs := abs_nonneg (((A_base.test i).geometry.determination sign' j').scale l z).re
          have hlp : logPlusNorm (((A_base.test i).geometry.determination sign' j').scale l z) ≤ X := by
            linarith
          exact (norm_le_exp_of_logPlusNorm hlp).trans
            (Real.exp_le_exp.mpr (by linarith)))
        (fun _ _ l _ => (Complex.re_le_norm _).trans
          ((norm_band_background_le_room A_base i sign' j' l hzr).trans (by linarith)))
        (fun l hl => by
          have h5 := hB.2 sign' j' l hl hzr
          have := logPlusNorm_nonneg (((A_base.test i).geometry.determination sign' j').scale l z)
          linarith)
      have hle := hb.trans (taylorGrowthBound_le_displayedTermConst F C γ sign' j' β word.length hX hY0)
      have hDt := displayedTermConst_le_request F C γ (List.mem_toFinset.mpr (mem_displayedFactorKeys hα)) (hWQ.2.2.1 hw)
      have hDt0 := displayedTermConst_nonneg F C γ sign' j' β word.length
      have hlog : logPlusNorm (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src
          (E_base i)).raw sign' ⟨j'.castSucc, β⟩).jet word z) ≤
          displayedTermConst F C γ sign' j' β word.length * (X + (X + Bf) + 1) := by
        unfold logPlusNorm
        have h1 : max 1 ‖((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)).raw
            sign' ⟨j'.castSucc, β⟩).jet word z‖ ≤ Real.exp (displayedTermConst F C γ sign' j' β
              word.length * (X + (X + Bf) + 1)) :=
          max_le (Real.one_le_exp (mul_nonneg hDt0 (by linarith))) hle
        calc _ ≤ Real.log (Real.exp (displayedTermConst F C γ sign' j' β word.length *
              (X + (X + Bf) + 1))) :=
              Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) h1
          _ = _ := Real.log_exp _
      have h2 : displayedTermConst F C γ sign' j' β word.length * (X + (X + Bf) + 1) ≤
          D * (X + (X + Bf) + 1) := mul_le_mul_of_nonneg_right hDt (by linarith)
      nlinarith
    · obtain rfl : d = Fin.last m := Fin.ext (by have := d.isLt; simp only [Fin.val_last]; omega)
      have h : logPlusNorm (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src
          (E_base i)).raw sign' ⟨Fin.last m, β⟩).jet word z) ≤ Ml := hleaf i sign' β hα word hw z
            (PacketEvaluation.mem_domain_of_mem_lossDomain (Nat.lt_irrefl m) hd)
      have : 0 ≤ max 1 (2 * D) * X := mul_nonneg (by linarith) hX
      nlinarith
  · refine ⟨?_⟩
    intro eta c heta hc i j z h
    let X := eta * (A_base.test i).path.joinCost j z.re + c
    change JoinFactorsBoundedAt A_base E_base i j z X at h
    have hout : (max 1 (2 * D) * eta) * (A_base.test i).path.joinCost j z.re +
        (max 1 (2 * D) * c + (D * (Bf + 1) + Ml)) =
        max 1 (2 * D) * X + (D * (Bf + 1) + Ml) := by
      dsimp [X]
      ring
    rw [hout]
    have hX_nonneg : ∀ sign' l, j < l → z ∈ ((A_base.test i).geometry.room sign' l).domain → 0 ≤ X := by
      intro sign' l hjl hz
      exact le_trans (add_nonneg (abs_nonneg _) (logPlusNorm_nonneg _))
        (h.2.2.2 sign' l l hjl le_rfl hz)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign' l α hjl demand word hw hz hzE
      have hα := demand.requestedMainLabel
      have main := PacketTest.mainDemandAt_mono ((A_base.test i).ownerRegion_weaken_subset hWQ) demand
      have hz := (A_base.test i).weaken_domain_subset hWQ hz
      have hX := hX_nonneg sign' l hjl hz
      have hκ := le_max_right 1 (2 * D)
      have hsub : ∀ v, v.Sublist word → v ∈ Q.derivatives :=
        fun v hv => Q.derivatives_sublist _ (hWQ.2.2.1 hw) v hv
      have hzr : z ∈ ((A_base.test i).geometry.room sign' l).domain := hz
      have hdomf := displayed_factor_mem F C γ scaleCoeff scaleRep h_src (E_base i)
        (sign := sign') (j := l) (α := α) hzE
      have hY0 : 0 ≤ X + Bf := add_nonneg hX hBf
      have hb := displayedRaw_jet_le F C γ scaleCoeff scaleRep h_src (E_base i) sign' l α hzr word
        hX hY0
        (fun f hf v hv => by
          have hfac := h.2.1 sign' l f.2 f.1 hjl
            (hreqQ (displayedFactor_requested_of_occurrence F C γ scaleCoeff scaleRep hα (Or.inl hf))) v (hsub v hv)
            hzr (displayed_background_at_occurrence F C γ scaleCoeff scaleRep h_src (fun _ _ _ => Set.Subset.rfl) main (Or.inl hf))
            (hdomf f hf)
          exact norm_le_exp_of_logPlusNorm hfac)
        (fun l' v hv => by
          have hbg := h.2.2.1 sign' l l' hjl v (hsub v hv) hzr
          exact norm_le_exp_of_logPlusNorm hbg)
        (fun l' hll => by
          have hscale := h.2.2.2 sign' l l' hjl hll hzr
          have hlp : logPlusNorm (((A_base.test i).geometry.determination sign' l).scale l' z) ≤ X := by
            have := abs_nonneg (((A_base.test i).geometry.determination sign' l).scale l' z).re
            linarith
          exact (norm_le_exp_of_logPlusNorm hlp).trans
            (Real.exp_le_exp.mpr (by linarith)))
        (fun _ _ l' _ => (Complex.re_le_norm _).trans
          ((norm_band_background_le_room A_base i sign' l l' hzr).trans (by linarith)))
        (fun l' hll => by
          have hscale := h.2.2.2 sign' l l' hjl hll hzr
          have habs : |(((A_base.test i).geometry.determination sign' l).scale l' z).re| ≤ X := by
            have := logPlusNorm_nonneg (((A_base.test i).geometry.determination sign' l).scale l' z)
            linarith
          exact habs.trans (le_add_of_nonneg_right hBf))
      have hle := hb.trans (taylorGrowthBound_le_displayedTermConst F C γ sign' l α word.length hX hY0)
      have hDt := displayedTermConst_le_request F C γ (List.mem_toFinset.mpr (mem_displayedFactorKeys hα)) (hWQ.2.2.1 hw)
      have hDt0 := displayedTermConst_nonneg F C γ sign' l α word.length
      have hlog : logPlusNorm (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src
          (E_base i)).raw sign' ⟨l.castSucc, α⟩).jet word z) ≤
          displayedTermConst F C γ sign' l α word.length * (X + (X + Bf) + 1) := by
        unfold logPlusNorm
        have h1 : max 1 ‖((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)).raw
            sign' ⟨l.castSucc, α⟩).jet word z‖ ≤ Real.exp (displayedTermConst F C γ sign' l α
              word.length * (X + (X + Bf) + 1)) :=
          max_le (Real.one_le_exp (mul_nonneg hDt0 (by linarith))) hle
        calc _ ≤ Real.log (Real.exp (displayedTermConst F C γ sign' l α word.length *
              (X + (X + Bf) + 1))) :=
              Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) h1
          _ = _ := Real.log_exp _
      have h2 : displayedTermConst F C γ sign' l α word.length * (X + (X + Bf) + 1) ≤
          D * (X + (X + Bf) + 1) := mul_le_mul_of_nonneg_right hDt (by linarith)
      have hraw : logPlusNorm (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src
          (E_base i)).raw sign' ⟨l.castSucc, α⟩).jet word z) ≤ max 1 (2 * D) * X + (D * (Bf + 1) + Ml) := by
        nlinarith
      simpa [X] using hraw
    · intro sign' l α l' hjl hreq word hw hz demand hzD
      obtain ⟨v, hv, hs, hb, he, ho, hvz⟩ := demand
      have hz := (A_base.test i).weaken_domain_subset hWQ hz
      have hX := hX_nonneg sign' l hjl hz
      have hbg := h.2.1 sign' l α l' hjl (hreqMergeQ hreq) word (hWQ.2.2.1 hw) hz
        ⟨v, hWQ.2.2.2.1 v hv, hs, hb, he, ho,
          (A_base.test i).ownerRegion_weaken_subset hWQ _ _ _ hvz⟩ hzD
      exact hbg.trans (hbound X hX)
    · intro sign' l l' hjl word hw hz
      have hz := (A_base.test i).weaken_domain_subset hWQ hz
      have hX := hX_nonneg sign' l hjl hz
      exact (h.2.2.1 sign' l l' hjl word (hWQ.2.2.1 hw) hz).trans (hbound X hX)
    · intro sign' l l' hjl hll hz
      have hz := (A_base.test i).weaken_domain_subset hWQ hz
      have hX := hX_nonneg sign' l hjl hz
      exact (h.2.2.2 sign' l l' hjl hll hz).trans (hbound X hX)

end RawInputLeaves

end Hilbert16.ExponentialMonomial
