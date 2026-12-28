import Hilbert16.AdditivePrimitives.JetCauchy
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearizer.Defs
/-!
# Cauchy bound for the partial derivatives of the linearizer
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric

private theorem norm_argOrdC_sub_le {k r : ℕ} (w w' : ComplexSpace (k + r + 1)) :
    ‖argOrdC w - argOrdC w'‖ ≤ ‖w - w'‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  simpa [argOrdC] using norm_le_pi_norm (w - w') (Fin.castAdd 1 (Fin.castAdd r i))

private theorem norm_argProfC_sub_le {k r : ℕ} (w w' : ComplexSpace (k + r + 1)) :
    ‖argProfC w - argProfC w'‖ ≤ ‖w - w'‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro j
  simpa [argProfC] using norm_le_pi_norm (w - w') (Fin.castAdd 1 (Fin.natAdd k j))

private theorem norm_last_sub_le {k r : ℕ} (w w' : ComplexSpace (k + r + 1)) :
    ‖w (Fin.last (k + r)) - w' (Fin.last (k + r))‖ ≤ ‖w - w'‖ := by
  simpa using norm_le_pi_norm (w - w') (Fin.last (k + r))

private theorem norm_add4_le (a b c d : ℂ) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  calc
    ‖a + b + c + d‖ ≤ ‖a + b + c‖ + ‖d‖ := norm_add_le _ _
    _ ≤ ‖a + b‖ + ‖c‖ + ‖d‖ := add_le_add_left (norm_add_le _ _) _
    _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
      add_le_add_left (add_le_add_left (norm_add_le _ _) _) _

/-- The state gap on the closed ball of radius `δ/2` stays strictly below `ρc`. -/
private theorem cauchy_tube_radius_lt {ρc Lr δ a : ℝ}
    (hδ : 0 < δ) (hδc : δ ≤ ρc / 8) (hδL : 4 * Lr * δ ≤ ρc / 8)
    (ha : a ≤ ρc / 2) :
    δ / 2 + a + Lr * δ + Lr * (3 * δ / 2) < ρc := by
  have hρc : 0 < ρc := by
    have hlt : 0 < ρc / 8 := lt_of_lt_of_le hδ hδc
    rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 8), zero_mul] at hlt
    exact hlt
  have hhalf : δ / 2 ≤ ρc / 16 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2)]
    have : ρc / 16 * 2 = ρc / 8 := by ring
    rw [this]
    exact hδc
  have hLrδ : Lr * δ ≤ ρc / 32 := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 32)]
    have h8 : 4 * Lr * δ * 8 ≤ ρc := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 8)] at hδL
      exact hδL
    have heq : 4 * Lr * δ * 8 = Lr * δ * 32 := by ring
    rwa [← heq]
  have hnonneg : (0 : ℝ) ≤ 5 / 2 := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2), zero_mul]
    linarith
  have htail : (5 / 2) * (Lr * δ) ≤ (5 / 2) * (ρc / 32) :=
    mul_le_mul_of_nonneg_left hLrδ hnonneg
  have htailEq : (5 / 2) * (ρc / 32) = 5 * ρc / 64 := by ring
  have h41 : (41 : ℝ) / 64 < 1 := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 64), one_mul]
    linarith
  calc
    δ / 2 + a + Lr * δ + Lr * (3 * δ / 2)
        = δ / 2 + a + (5 / 2) * (Lr * δ) := by ring
    _ ≤ δ / 2 + ρc / 2 + (5 / 2) * (Lr * δ) := by linarith [ha]
    _ ≤ ρc / 16 + ρc / 2 + (5 / 2) * (ρc / 32) := by linarith [hhalf, htail]
    _ = ρc / 16 + ρc / 2 + 5 * ρc / 64 := by rw [htailEq]
    _ = (41 : ℝ) / 64 * ρc := by ring
    _ < ρc := by
        have hmul := mul_lt_mul_of_pos_right h41 hρc
        rw [one_mul] at hmul
        exact hmul

/-
Proof sketch:
`closedBall W (δ/2)` lies in the tube: blocks below `3δ/2 < ρa`, and for `W'` in it,
`|W' last - root W'| ≤ δ/2 + |W last - root W| + |root W - ζ₀| + |root W' - ζ₀|
< ρc/16 + ρc/2 + Lr δ + 3 Lr δ / 2 < ρc` (near bound). There `|lin| ≤ C ρc`, so
`norm_complexProfileJet_le` with the word `[i]` and radius `δ/2`
gives `‖coordDeriv i lin W‖ = ‖complexProfileJet [i] lin W‖ ≤ C ρc (1 / (δ/2))`.
-/
/-- The partial derivatives of the linearizer are bounded near the centre of
the tube. -/
theorem lin_coordDeriv_bound {k r : ℕ} {ω₀ : Space k} {ζ₀ : ℝ} {ρa ρc C Lr δ : ℝ}
    {root lin : ComplexSpace (k + r + 1) → ℂ}
    (hnear : ∀ w ∈ baseBoxC (complexify ω₀) ρa,
      ‖root w - ζ₀‖ ≤ Lr * max ‖argOrdC w - complexify ω₀‖ ‖argProfC w‖)
    (han : AnalyticOnNhd ℂ lin {w | w ∈ baseBoxC (complexify ω₀) ρa ∧
      ‖w (Fin.last _) - root w‖ < ρc})
    (hsize : ∀ w, w ∈ baseBoxC (complexify ω₀) ρa → ‖w (Fin.last _) - root w‖ < ρc →
      ‖lin w‖ ≤ C * ‖w (Fin.last _) - root w‖)
    (hLr : 0 ≤ Lr) (hC : 0 ≤ C) (hδ : 0 < δ) (hδa : 2 * δ ≤ ρa) (hδc : δ ≤ ρc / 8)
    (hδL : 4 * Lr * δ ≤ ρc / 8)
    {W : ComplexSpace (k + r + 1)} (hW : W ∈ baseBoxC (complexify ω₀) δ)
    (hWs : ‖W (Fin.last _) - root W‖ < ρc / 2) (i : Fin (k + r + 1)) :
    ‖coordDeriv i lin W‖ ≤ 2 * C * ρc / δ := by
  have h32 : 3 * δ / 2 ≤ ρa := by
    have hle : 3 * δ / 2 ≤ 2 * δ := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2)]
      linarith
    exact hle.trans hδa
  have hδρa : δ ≤ ρa := by
    have : δ ≤ 2 * δ := by linarith [hδ]
    exact this.trans hδa
  have hWρa : W ∈ baseBoxC (complexify ω₀) ρa :=
    ⟨hW.1.trans_le hδρa, hW.2.trans_le hδρa⟩
  have hrootW : ‖root W - ζ₀‖ ≤ Lr * δ :=
    (hnear W hWρa).trans (mul_le_mul_of_nonneg_left (max_le hW.1.le hW.2.le) hLr)
  have hsub : Metric.closedBall W (δ / 2) ⊆
      {w | w ∈ baseBoxC (complexify ω₀) ρa ∧ ‖w (Fin.last _) - root w‖ < ρc} := by
    intro W' hW'
    have hdist : ‖W' - W‖ ≤ δ / 2 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hW'
    have hOrd : ‖argOrdC W' - complexify ω₀‖ < 3 * δ / 2 := by
      have hsum : argOrdC W' - complexify ω₀ =
          (argOrdC W' - argOrdC W) + (argOrdC W - complexify ω₀) := by
        ext j
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
      calc
        ‖argOrdC W' - complexify ω₀‖
            = ‖(argOrdC W' - argOrdC W) + (argOrdC W - complexify ω₀)‖ := by rw [hsum]
        _ ≤ ‖argOrdC W' - argOrdC W‖ + ‖argOrdC W - complexify ω₀‖ := norm_add_le _ _
        _ ≤ ‖W' - W‖ + ‖argOrdC W - complexify ω₀‖ :=
            add_le_add (norm_argOrdC_sub_le W' W) le_rfl
        _ ≤ δ / 2 + ‖argOrdC W - complexify ω₀‖ := add_le_add hdist le_rfl
        _ < δ / 2 + δ := add_lt_add_right hW.1 _
        _ = 3 * δ / 2 := by ring
    have hProf : ‖argProfC W'‖ < 3 * δ / 2 := by
      calc
        ‖argProfC W'‖ = ‖(argProfC W' - argProfC W) + argProfC W‖ := by
          congr 1
          ext j
          simp only [Pi.add_apply, Pi.sub_apply]
          ring
        _ ≤ ‖argProfC W' - argProfC W‖ + ‖argProfC W‖ := norm_add_le _ _
        _ ≤ ‖W' - W‖ + ‖argProfC W‖ := add_le_add (norm_argProfC_sub_le W' W) le_rfl
        _ ≤ δ / 2 + ‖argProfC W‖ := add_le_add hdist le_rfl
        _ < δ / 2 + δ := add_lt_add_right hW.2 _
        _ = 3 * δ / 2 := by ring
    have hBox : W' ∈ baseBoxC (complexify ω₀) ρa :=
      ⟨hOrd.trans_le h32, hProf.trans_le h32⟩
    have hrootW' : ‖root W' - ζ₀‖ ≤ Lr * (3 * δ / 2) :=
      (hnear W' hBox).trans
        (mul_le_mul_of_nonneg_left (max_le hOrd.le hProf.le) hLr)
    have hnorm_le : ‖W' (Fin.last (k + r)) - root W'‖ ≤
        δ / 2 + ‖W (Fin.last (k + r)) - root W‖ + Lr * δ + Lr * (3 * δ / 2) := by
      have hsplit : W' (Fin.last (k + r)) - root W' =
          (W' (Fin.last (k + r)) - W (Fin.last (k + r))) +
          (W (Fin.last (k + r)) - root W) +
          (root W - ζ₀) + (ζ₀ - root W') := by
        ring
      have hsum : ‖W' (Fin.last (k + r)) - root W'‖ ≤
          ‖W' (Fin.last (k + r)) - W (Fin.last (k + r))‖ +
          ‖W (Fin.last (k + r)) - root W‖ +
          ‖root W - ζ₀‖ + ‖ζ₀ - root W'‖ := by
        rw [hsplit]
        exact norm_add4_le _ _ _ _
      have h1 : ‖W' (Fin.last (k + r)) - W (Fin.last (k + r))‖ ≤ δ / 2 :=
        (norm_last_sub_le W' W).trans hdist
      have h4 : ‖ζ₀ - root W'‖ ≤ Lr * (3 * δ / 2) := by
        rw [norm_sub_rev]
        exact hrootW'
      linarith [hsum, h1, hrootW, h4]
    exact ⟨hBox, hnorm_le.trans_lt (cauchy_tube_radius_lt hδ hδc hδL hWs.le)⟩
  have hM : ∀ y ∈ Metric.closedBall W (δ / 2), ‖lin y‖ ≤ C * ρc := by
    intro y hy
    have hyS := hsub hy
    exact (hsize y hyS.1 hyS.2).trans (mul_le_mul_of_nonneg_left hyS.2.le hC)
  have hjet := norm_complexProfileJet_le han (half_pos hδ) hsub hM [i]
  have hcoord : coordDeriv i lin = Elimination.complexProfileJet [i] lin :=
    (complexProfileJet_cons i ([] : List (Fin (k + r + 1))) lin).symm
  have hscale : C * ρc * ((([i] : List (Fin (k + r + 1))).length : ℝ) / (δ / 2)) ^
      ([i] : List (Fin (k + r + 1))).length = 2 * C * ρc / δ := by
    rw [show (([i] : List (Fin (k + r + 1))).length) = 1 from rfl, Nat.cast_one, pow_one,
      one_div_div]
    ring
  calc
    ‖coordDeriv i lin W‖ = ‖Elimination.complexProfileJet [i] lin W‖ := by rw [hcoord]
    _ ≤ C * ρc * ((([i] : List (Fin (k + r + 1))).length : ℝ) / (δ / 2)) ^
        ([i] : List (Fin (k + r + 1))).length := hjet
    _ = 2 * C * ρc / δ := hscale

end Hilbert16.BoxKernels
