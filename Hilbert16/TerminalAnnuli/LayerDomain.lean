import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.MixedMargins
/-!
# The admitted one-rate domain and its analytic margins

The one-rate kernel admits a rate above a threshold, small endpoint
amplitudes, a bounded input state and a parameter near its center. Squared
margins keep every bound analytic; positivity of all margins is membership,
and positive-margin limits stay inside.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

section LayerDomain

variable (e h p : ℕ) (thr amp inRad pSlack zc : ℝ) (ηc : Space p)

/-- The admitted one-rate domain, right-nested. -/
def layerDomain : Set (Space (1 + (e + (h + (1 + p))))) :=
  {x | thr < layerRate e h p x} ∩ ({x | ‖layerLeft e h p x‖ < amp} ∩
    ({x | ‖layerRight e h p x‖ < amp} ∩ ({x | |layerInput e h p x - zc| < inRad} ∩
      {x | ‖layerParam e h p x - ηc‖ < pSlack})))

theorem layerDomain_open : IsOpen (layerDomain e h p thr amp inRad pSlack zc ηc) := by
  refine IsOpen.inter (isOpen_lt continuous_const (layerRate_cont e h p))
    (IsOpen.inter (isOpen_lt (layerLeft_cont e h p).norm continuous_const)
      (IsOpen.inter (isOpen_lt (layerRight_cont e h p).norm continuous_const)
        (IsOpen.inter (isOpen_lt ((layerInput_cont e h p).sub continuous_const).abs
          continuous_const)
          (isOpen_lt ((layerParam_cont e h p).sub continuous_const).norm continuous_const))))

/-- Margin count: rate, coordinate squares of both amplitude blocks, state,
parameter coordinates. -/
def layerMarginCount : ℕ := 1 + (e + (h + (1 + p)))

/-- The margin vector. -/
def layerMarginVec (x : Space (1 + (e + (h + (1 + p))))) : Space (layerMarginCount e h p) :=
  Fin.append (fun _ : Fin 1 => layerRate e h p x - thr)
    (Fin.append (fun j => amp ^ 2 - (layerLeft e h p x j) ^ 2)
      (Fin.append (fun j => amp ^ 2 - (layerRight e h p x j) ^ 2)
        (Fin.append (fun _ : Fin 1 => inRad ^ 2 - (layerInput e h p x - zc) ^ 2)
          (fun k => pSlack ^ 2 - (layerParam e h p x k - ηc k) ^ 2))))

theorem layerMargin_analytic_univ (j : Fin (layerMarginCount e h p)) :
    AnalyticOnNhd ℝ (fun x => layerMarginVec e h p thr amp inRad pSlack zc ηc x j) univ := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [layerMarginVec, Fin.append_left]
    exact (layerRate_analytic e h p).sub analyticOnNhd_const
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [layerMarginVec, Fin.append_left, Fin.append_right]
    exact analyticOnNhd_const.sub ((layerLeft_coord_analytic e h p i).pow 2)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [layerMarginVec, Fin.append_left, Fin.append_right]
    exact analyticOnNhd_const.sub ((layerRight_coord_analytic e h p i).pow 2)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [layerMarginVec, Fin.append_left, Fin.append_right]
    exact analyticOnNhd_const.sub (((layerInput_analytic e h p).sub analyticOnNhd_const).pow 2)
  · simp only [layerMarginVec, Fin.append_right]
    exact analyticOnNhd_const.sub
      (((layerParam_coord_analytic e h p i).sub analyticOnNhd_const).pow 2)

theorem layerMargin_mem_iff (hamp : 0 < amp) (hinRad : 0 < inRad) (hpSlack : 0 < pSlack)
    (x : Space (1 + (e + (h + (1 + p))))) :
    x ∈ layerDomain e h p thr amp inRad pSlack zc ηc ↔
      ∀ j, 0 < layerMarginVec e h p thr amp inRad pSlack zc ηc x j := by
  constructor
  · rintro ⟨hq, hE, hD, hz, hη⟩ j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [layerMarginVec, Fin.append_left]
      exact sub_pos.mpr hq
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [layerMarginVec, Fin.append_left, Fin.append_right]
      have hlt : |layerLeft e h p x i| < amp := by
        rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans_lt hE
      exact (square_margin_iff amp _ hamp).mpr hlt
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [layerMarginVec, Fin.append_left, Fin.append_right]
      have hlt : |layerRight e h p x i| < amp := by
        rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans_lt hD
      exact (square_margin_iff amp _ hamp).mpr hlt
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [layerMarginVec, Fin.append_left, Fin.append_right]
      exact (square_margin_iff inRad _ hinRad).mpr hz
    · simp only [layerMarginVec, Fin.append_right]
      have hlt : |layerParam e h p x i - ηc i| < pSlack := by
        have h2 := (norm_le_pi_norm (layerParam e h p x - ηc) i).trans_lt hη
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using h2
      exact (square_margin_iff pSlack _ hpSlack).mpr hlt
  · intro hm
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h0 := hm (Fin.castAdd _ 0)
      simp only [layerMarginVec, Fin.append_left] at h0
      exact sub_pos.mp h0
    · show ‖layerLeft e h p x‖ < amp
      refine (pi_norm_lt_iff hamp).mpr fun j => ?_
      have h0 := hm (Fin.natAdd 1 (Fin.castAdd _ j))
      simp only [layerMarginVec, Fin.append_left, Fin.append_right] at h0
      simpa only [Real.norm_eq_abs] using (square_margin_iff amp _ hamp).mp h0
    · show ‖layerRight e h p x‖ < amp
      refine (pi_norm_lt_iff hamp).mpr fun j => ?_
      have h0 := hm (Fin.natAdd 1 (Fin.natAdd _ (Fin.castAdd _ j)))
      simp only [layerMarginVec, Fin.append_left, Fin.append_right] at h0
      simpa only [Real.norm_eq_abs] using (square_margin_iff amp _ hamp).mp h0
    · show |layerInput e h p x - zc| < inRad
      have h0 := hm (Fin.natAdd 1 (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ 0))))
      simp only [layerMarginVec, Fin.append_left, Fin.append_right] at h0
      exact (square_margin_iff inRad _ hinRad).mp h0
    · show ‖layerParam e h p x - ηc‖ < pSlack
      refine (pi_norm_lt_iff hpSlack).mpr fun k => ?_
      have h0 := hm (Fin.natAdd 1 (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd 1 k))))
      simp only [layerMarginVec, Fin.append_right] at h0
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using (square_margin_iff pSlack _ hpSlack).mp h0

theorem layerMargin_complete (hamp : 0 < amp) (hinRad : 0 < inRad) (hpSlack : 0 < pSlack)
    (pts : ℕ → Space (1 + (e + (h + (1 + p))))) (b : Space (1 + (e + (h + (1 + p)))))
    (hlim : Filter.Tendsto pts Filter.atTop (nhds b))
    (hmargin : ∀ j, ∃ c : ℝ, 0 < c ∧
      ∀ k, c ≤ layerMarginVec e h p thr amp inRad pSlack zc ηc (pts k) j) :
    b ∈ layerDomain e h p thr amp inRad pSlack zc ηc := by
  apply (layerMargin_mem_iff e h p thr amp inRad pSlack zc ηc hamp hinRad hpSlack b).mpr
  intro j
  obtain ⟨c, hc, hbound⟩ := hmargin j
  have hcont : Continuous (fun y => layerMarginVec e h p thr amp inRad pSlack zc ηc y j) :=
    continuousOn_univ.mp (layerMargin_analytic_univ e h p thr amp inRad pSlack zc ηc j).continuousOn
  exact hc.trans_le (ge_of_tendsto (hcont.continuousAt.tendsto.comp hlim)
    (Filter.Eventually.of_forall hbound))

end LayerDomain

#print axioms layerDomain_open
#print axioms layerMargin_mem_iff
#print axioms layerMargin_complete

end Hilbert16.TerminalAnnuli
