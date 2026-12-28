import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.PowerAnnuli.GeneralSwap
import Hilbert16.PowerAnnuli.OrdinaryBall
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.L3Schwarz
import Hilbert16.TerminalAnnuli.SwapData
/-!
# Exchanging clock and state keeps a normalized ordinary-ball room

The inverse factor is defined where the factor stays within one half of one.
On a normalized ordinary-ball room the factor is one at the projection of
every argument onto its ordinary block, so a Schwarz estimate along the
profile and state directions keeps it near one on a smaller room.
Source: 10-terminal.tex:362-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

private theorem argOrdC_ordProj_add_smul {k r : ℕ} (w : ComplexSpace (k + r + 1)) (μ : ℂ) :
    argOrdC (ordProj (k := k) (r := r) w + μ • (w - ordProj (k := k) (r := r) w)) = argOrdC w := by
  funext i
  simp [argOrdC, ordProj]

private theorem argProfC_ordProj_add_smul {k r : ℕ} (w : ComplexSpace (k + r + 1)) (μ : ℂ) :
    argProfC (ordProj (k := k) (r := r) w + μ • (w - ordProj (k := k) (r := r) w)) = μ • argProfC w := by
  funext j
  simp [argProfC, ordProj]

private theorem ordProj_add_smul_last {k r : ℕ} (w : ComplexSpace (k + r + 1)) (μ : ℂ) :
    (ordProj (k := k) (r := r) w + μ • (w - ordProj (k := k) (r := r) w)) (Fin.last _) = μ * w (Fin.last _) := by
  simp [ordProj]

private theorem ordProj_add_smul_mem_ordBallSet {k r_prof : ℕ} {c : ComplexSpace k} {ρ r' r : ℝ}
    {w : ComplexSpace (k + r_prof + 1)} (hw : w ∈ ordBallSet c (2 * ρ) (2 * r'))
    (s : ℝ) (hs : 0 < s) (hprof : ‖argProfC w‖ ≤ s) (hlast : ‖w (Fin.last _)‖ ≤ s)
    (μ : ℂ) (hμ : ‖μ‖ < 2 * r / s) :
    ordProj (k := k) (r := r_prof) w + μ • (w - ordProj (k := k) (r := r_prof) w) ∈
      ordBallSet c (2 * ρ) (2 * r) := by
  obtain ⟨h1, -, -⟩ := hw
  refine ⟨?_, ?_, ?_⟩
  · rw [argOrdC_ordProj_add_smul]
    exact h1
  · rw [argProfC_ordProj_add_smul, norm_smul]
    calc ‖μ‖ * ‖argProfC w‖ ≤ ‖μ‖ * s := mul_le_mul_of_nonneg_left hprof (norm_nonneg _)
      _ < 2 * r / s * s := mul_lt_mul_of_pos_right hμ hs
      _ = 2 * r := div_mul_cancel₀ (2 * r) hs.ne'
  · rw [ordProj_add_smul_last, norm_mul]
    calc ‖μ‖ * ‖w (Fin.last _)‖ ≤ ‖μ‖ * s := mul_le_mul_of_nonneg_left hlast (norm_nonneg _)
      _ < 2 * r / s * s := mul_lt_mul_of_pos_right hμ hs
      _ = 2 * r := div_mul_cancel₀ (2 * r) hs.ne'

theorem OrdinaryBall.dataSwap {ε : ℝ} {N : AnnulusData P ε} {ρ r : ℝ} (h : OrdinaryBall N ρ r)
    (k : ℤ) (hk : N.clockPower = k) (hε : ε ≤ 1 / 2) (hερ : ε < swapRadius N) :
    OrdinaryBall (dataSwap N k hk hε hερ) ρ (min (r / 4) (r / (8 * N.factor.field.bound))) := by
  set r' := min (r / 4) (r / (8 * N.factor.field.bound)) with hr'_def
  have hr'1 : r' ≤ r / 4 := min_le_left _ _
  have hr'2 : r' ≤ r / (8 * N.factor.field.bound) := min_le_right _ _
  have hK := N.factor.field.bound_positive
  change 0 < ρ ∧ ∃ c : ComplexSpace N.factor.ordinaryCount, ∀ x ∈ P.region,
    ‖complexify (N.factor.ordinary (fun j => x (Fin.castAdd 2 j))) - c‖ < ρ ∧
    ordBallSet (r := N.profiles.count) c (2 * ρ) (2 * r') ⊆ (invField N.factor.field).domain ∧
    ∀ w ∈ ordBallSet (r := N.profiles.count) c (2 * ρ) (2 * r'),
      (invField N.factor.field).value (ordProj w) = 1
  obtain ⟨hρ, c, hc⟩ := h
  refine ⟨hρ, c, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hc x hx
  refine ⟨h1, fun w hw => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨hw1, hw2, hw3⟩ := hw
    have hr'pos : 0 < r' := by linarith [norm_nonneg (w (Fin.last _)), hw3]
    have hrpos : 0 < r := by linarith [hr'1]
    have hw_large : w ∈ ordBallSet c (2 * ρ) (2 * r) := by
      refine ⟨hw1, ?_, ?_⟩
      · calc ‖argProfC w‖ < 2 * r' := hw2
          _ ≤ 2 * (r / 4) := by linarith [hr'1]
          _ < 2 * r := by linarith
      · calc ‖w (Fin.last _)‖ < 2 * r' := hw3
          _ ≤ 2 * (r / 4) := by linarith [hr'1]
          _ < 2 * r := by linarith
    exact h2 hw_large
  · obtain ⟨hw1, hw2, hw3⟩ := hw
    have hr'pos : 0 < r' := by linarith [norm_nonneg (w (Fin.last _)), hw3]
    have hrpos : 0 < r := by linarith [hr'1]
    have hw_large : w ∈ ordBallSet c (2 * ρ) (2 * r) := by
      refine ⟨hw1, ?_, ?_⟩
      · calc ‖argProfC w‖ < 2 * r' := hw2
          _ ≤ 2 * (r / 4) := by linarith [hr'1]
          _ < 2 * r := by linarith
      · calc ‖w (Fin.last _)‖ < 2 * r' := hw3
          _ ≤ 2 * (r / 4) := by linarith [hr'1]
          _ < 2 * r := by linarith
    set s := max (max ‖argProfC w‖ ‖w (Fin.last _)‖) r' with hs_def
    have hspos : 0 < s := lt_of_lt_of_le hr'pos (le_max_right _ _)
    have hs_prof : ‖argProfC w‖ ≤ s := le_trans (le_max_left _ _) (le_max_left _ _)
    have hs_last : ‖w (Fin.last _)‖ ≤ s := le_trans (le_max_right _ _) (le_max_left _ _)
    have hs_lt : s < 2 * r' := max_lt (max_lt hw2 hw3) (by linarith)
    have hs_r : s < 2 * r := by
      calc s < 2 * r' := hs_lt
        _ ≤ 2 * (r / 4) := by linarith [hr'1]
        _ < 2 * r := by linarith
    set R₁ := 2 * r / s with hR₁_def
    have h1R : ‖(1 : ℂ)‖ < R₁ := by
      rw [norm_one, hR₁_def, lt_div_iff₀ hspos]
      linarith
    have hordProj_mem : ordProj w ∈ ordBallSet c (2 * ρ) (2 * r) := ordProj_mem_ordBallSet hw_large
    have hline_mem : ∀ μ : ℂ, ‖μ‖ < R₁ →
        ordProj w + μ • (w - ordProj w) ∈ ordBallSet c (2 * ρ) (2 * r) :=
      fun μ hμ => ordProj_add_smul_mem_ordBallSet ⟨hw1, hw2, hw3⟩ s hspos hs_prof hs_last μ hμ
    have hU : ∀ μ : ℂ, ‖μ‖ < R₁ → ordProj w + μ • (w - ordProj w) ∈ N.factor.field.domain :=
      fun μ hμ => h2 (hline_mem μ hμ)
    have hb : ∀ μ : ℂ, ‖μ‖ < R₁ →
        ‖N.factor.field.value (ordProj w + μ • (w - ordProj w)) -
          N.factor.field.value (ordProj w)‖ ≤ 2 * N.factor.field.bound := by
      intro μ hμ
      have hval1 := N.factor.field.bounded (ordProj w + μ • (w - ordProj w)) (hU μ hμ)
      have hval0 := N.factor.field.bounded (ordProj w) (h2 hordProj_mem)
      have hsub := norm_sub_le (N.factor.field.value (ordProj w + μ • (w - ordProj w)))
        (N.factor.field.value (ordProj w))
      linarith
    have hs := schwarz_line N.factor.field.value N.factor.field.domain N.factor.field.analytic
      (ordProj w) (w - ordProj w) R₁ (2 * N.factor.field.bound) hU hb 1 h1R
    have e_w : ordProj w + (1 : ℂ) • (w - ordProj w) = w := by
      funext i
      simp [ordProj]
    have e_one : ‖(1 : ℂ)‖ = 1 := norm_one
    rw [e_w, e_one, mul_one, h3 w hw_large] at hs
    have eR : 2 * N.factor.field.bound / R₁ = N.factor.field.bound * s / r := by
      rw [hR₁_def]; field_simp
    rw [eR] at hs
    have hbound : N.factor.field.bound * s / r < 1 / 2 := by
      have hs2 : N.factor.field.bound * s / r < N.factor.field.bound * (2 * r') / r := by
        have : N.factor.field.bound * s < N.factor.field.bound * (2 * r') :=
          mul_lt_mul_of_pos_left hs_lt hK
        exact div_lt_div_of_pos_right this hrpos
      have hr'le : N.factor.field.bound * (2 * r') / r ≤ 1 / 4 := by
        rw [div_le_iff₀ hrpos]
        have : N.factor.field.bound * (2 * (r / (8 * N.factor.field.bound))) = r / 4 := by
          field_simp; ring
        nlinarith
      linarith
    show N.factor.field.value w ∈ ball (1 : ℂ) (1 / 2)
    rw [mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hs hbound
  · intro w hw
    have hw3 : ‖w (Fin.last _)‖ < 2 * r' := hw.2.2
    have hr'pos : 0 < r' := by linarith [norm_nonneg (w (Fin.last _)), hw3]
    have hrpos : 0 < r := by linarith [hr'1]
    have hw_large : w ∈ ordBallSet c (2 * ρ) (2 * r) := by
      refine ⟨hw.1, ?_, ?_⟩
      · calc ‖argProfC w‖ < 2 * r' := hw.2.1
          _ ≤ 2 * (r / 4) := by linarith [hr'1]
          _ < 2 * r := by linarith
      · calc ‖w (Fin.last _)‖ < 2 * r' := hw3
          _ ≤ 2 * (r / 4) := by linarith [hr'1]
          _ < 2 * r := by linarith
    show (N.factor.field.value (ordProj w))⁻¹ = 1
    rw [h3 w hw_large, inv_one]

end Hilbert16.PowerAnnuli
