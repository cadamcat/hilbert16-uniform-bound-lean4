import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.CutInside
/-! # Normalizing the outer buffers of an angular tail -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Filter Set Hilbert16.Blueprint
open private cutEnlargeConstant cutReplaceRooms cutRoom cut_cw_lower cut_cw_upper cut_cw_quarter
  cut_domain_le_G cut_sw_le cut_sw_ge cut_entering cut_entering_overlap cut_fringe_overlap cut_root
  cut_first cutSideWidth cutUpper cut_ordered cutCap cutCap_eq cutCollar cutLower from
  Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.CutInside

/-- Renormalizing the upper polynomial buffers keeps the good and side
contours and leaves the regions at or below the side inside the original
rooms. The operation retains the collars and the path.
Source: `03-separation.tex:106–147`, `04-calculus.tex:46–77,128–133`. -/
theorem AngularGeometry.exists_normalizedBuffers {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (M : ℝ) (large : 4 * G.constant ≤ M) :
    ∃ G' : AngularGeometry P,
      G'.commonStart = G.commonStart ∧ G'.determination = G.determination ∧
      G'.sideWeight = G.sideWeight ∧ G'.sidePower = G.sidePower ∧ G'.epsilon = G.epsilon ∧
      G'.constant = M ∧ G'.error = G.error ∧ G'.jetOrder = G.jetOrder ∧
      G'.polylogPower = G.polylogPower ∧ G'.bufferPower = G.bufferPower ∧
      (∀ sign j, (G'.room sign j).good = (G.room sign j).good ∧
        (G'.room sign j).side = (G.room sign j).side ∧
        (G'.room sign j).lower = (G.room sign j).lower ∧
        (G'.room sign j).collarWidth = (G.room sign j).collarWidth ∧
        (G'.room sign j).domain ⊆ (G.room sign j).domain) ∧
      ∀ sign j u, (G'.room sign j).start < u →
        (G'.room sign j).upper u ≤ (G'.room sign j).side u + 2 * (G'.room sign j).sideWidth u ∧
        (G'.room sign j).sideWidth u ≤ 2 / (M * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower) := by
  have hC : G.constant ≤ M := by linarith [G.constant_positive]
  have hM : 0 < M := G.constant_positive.trans_le hC
  let G₁ := cutEnlargeConstant G M hC
  have side (sign : Bool) (j : Fin m) (u : ℝ) (hu : G.commonStart < u) :
      (G.room sign j).side u < (G.room sign j).side u + (G.room sign j).sideWidth u / 2 := by
    have start : (G.room sign j).start < u := (G.common_start sign j).symm ▸ hu
    linarith [(G.room sign j).side_positive u start]
  have widths (sign : Bool) (j : Fin m) (u : ℝ) (hu : G.commonStart < u) :
      2 / (M * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower) ≤
        (G.room sign j).sideWidth u := by
    have start : (G.room sign j).start < u := (G.common_start sign j).symm ▸ hu
    have rate := G.rates_positive sign j u start
    have ref := G.reference_positive sign j j u start
    let B := (1 + P.referenceLog j u) ^ G.bufferPower
    have hB : 0 < B := pow_pos (by linarith) _
    have bound : 1 / ((M / 2) * P.rate j u * B) ≤ 1 / (G.constant * P.rate j u * B) :=
      one_div_le_one_div_of_le (mul_pos (mul_pos G.constant_positive rate) hB)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [G.constant_positive]) rate.le) hB.le)
    have half : 2 / (M * P.rate j u * B) = 1 / ((M / 2) * P.rate j u * B) := by
      field_simp
    exact (half.le.trans bound).trans (G.side_width_lower sign j u start)
  let rooms := cutRoom G G M G.bufferPower hC hM le_rfl (fun _ _ _ _ => le_rfl) side widths
  obtain ⟨G', room, start, det, weight, power, eps, constant, error, order, logPower, buffer⟩ :=
    cutReplaceRooms G₁ rooms G.bufferPower le_rfl
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ _ => min_le_left _ _)
      (cut_cw_lower G G M hC hM large (fun _ => le_rfl) le_rfl (fun _ _ _ _ => le_rfl))
      (cut_cw_upper G G M hC hM large (fun _ => le_rfl) le_rfl (fun _ _ _ _ => le_rfl))
      (cut_cw_quarter G G M hM le_rfl (fun _ _ _ _ => le_rfl))
      (cut_domain_le_G G G M G.bufferPower hC hM le_rfl (fun _ _ _ _ => le_rfl) side widths)
      (cut_sw_le G G M G.bufferPower hC hM le_rfl (fun _ _ _ _ => le_rfl) side widths)
      (cut_sw_ge G G M G.bufferPower hC hM large le_rfl le_rfl (fun _ _ _ _ => le_rfl) side widths)
      (cut_entering G G le_rfl)
      (cut_entering_overlap G G M G.bufferPower hC hM le_rfl (fun _ _ _ _ => le_rfl) side widths)
      (cut_fringe_overlap G G M G.bufferPower hC hM le_rfl (fun _ _ _ _ => le_rfl) side widths)
      (cut_root G G M G.bufferPower hC hM le_rfl (fun _ _ _ _ => le_rfl) side widths)
      (cut_first G G)
  refine ⟨G', start, det, weight, power, eps, constant, error, order, logPower, buffer, ?_, ?_⟩
  · rw [room]
    intro sign j
    refine ⟨rfl, rfl, ?_, ?_,
      cut_domain_le_G G G M G.bufferPower hC hM le_rfl (fun _ _ _ _ => le_rfl) side widths sign j⟩
    · funext u
      change cutLower G G sign j u = _
      simp [cutLower]
    · funext u
      change cutCollar G G sign j u = _
      simp [cutCollar]
  · rw [room]
    intro sign j u hu
    change G.commonStart < u at hu
    change cutUpper G G M G.bufferPower sign j u ≤
        (G.room sign j).side u + 2 * cutSideWidth G G M G.bufferPower sign j u ∧ _
    refine ⟨by unfold cutSideWidth; linarith only, ?_⟩
    change cutSideWidth G G M G.bufferPower sign j u ≤
      2 / (M * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower)
    have cap := min_le_right
      (min ((G.room sign j).upper u) ((G.room sign j).upper u))
      ((G.room sign j).side u + cutCap P M G.bufferPower j u)
    unfold cutSideWidth cutUpper
    rw [cutCap_eq G M hC hM G.bufferPower sign j hu] at cap ⊢
    have scale : 4 / (M * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower) =
        2 * (2 / (M * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower)) := by ring
    rw [scale] at cap ⊢
    linarith only [cap]

#print axioms AngularGeometry.exists_normalizedBuffers

end Hilbert16.OneRateLayers.PathSupply
