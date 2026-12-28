import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryAnalytic
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryTail
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryTerms
import Hilbert16.MixedLayers.SeparatedRecipe
/-! # A continuous envelope for the finite head and geometric tail -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def auxiliaryEnvelope {S : MixedSpec} (c₀ : ℝ) (ν : mixedTreeChargeSet S c₀)
    (Bs : Finset ℚ) (c : ℕ) (r : ℝ) (z : Fin 6 → ℂ) : ℝ :=
  ∑ B ∈ Bs, ∑ l ∈ Finset.range c,
    (‖auxiliaryExponential c₀ ν B z‖ * ‖z 3‖ ^ l +
      ∑ e ∈ Finset.Icc (-(c : ℤ)) (c : ℤ),
        ‖auxiliaryMonomial z (mixedSeparatedMonomial c₀ (some (ν, B, l, e)))‖ / r ^ e)

theorem auxiliaryEnvelope_nonneg {S : MixedSpec} (c₀ : ℝ) (ν : mixedTreeChargeSet S c₀)
    (Bs : Finset ℚ) (c : ℕ) {r : ℝ} (hr : 0 < r) (z : Fin 6 → ℂ) :
    0 ≤ auxiliaryEnvelope c₀ ν Bs c r z := by
  unfold auxiliaryEnvelope
  positivity

theorem auxiliaryEnvelope_continuousAt {S : MixedSpec} (c₀ : ℝ) (ν : mixedTreeChargeSet S c₀)
    (Bs : Finset ℚ) (c : ℕ) (r : ℝ) (z : Fin 6 → ℂ) (hL : z 3 ≠ 0) (hH : z 5 ≠ 0) :
    ContinuousAt (auxiliaryEnvelope c₀ ν Bs c r) z := by
  unfold auxiliaryEnvelope
  apply tendsto_finset_sum
  intro B hB
  apply tendsto_finset_sum
  intro l hl
  apply ContinuousAt.add
  · unfold auxiliaryExponential
    fun_prop
  · apply tendsto_finset_sum
    intro e he
    exact (auxiliaryMonomial_analyticAt _ z hL hH).continuousAt.norm.div_const _

theorem auxiliaryEnvelope_piece_le {S : MixedSpec} (c₀ : ℝ) (ν : mixedTreeChargeSet S c₀)
    (Bs : Finset ℚ) (c : ℕ) {r : ℝ} (hr : 0 < r) (B : ℚ) (hB : B ∈ Bs)
    (l : ℕ) (hl : l < c) (z : Fin 6 → ℂ) :
    ‖auxiliaryExponential c₀ ν B z‖ * ‖z 3‖ ^ l +
      ∑ e ∈ Finset.Icc (-(c : ℤ)) (c : ℤ),
        ‖auxiliaryMonomial z (mixedSeparatedMonomial c₀ (some (ν, B, l, e)))‖ / r ^ e ≤
          auxiliaryEnvelope c₀ ν Bs c r z := by
  let f := fun (B : ℚ) (l : ℕ) =>
    ‖auxiliaryExponential c₀ ν B z‖ * ‖z 3‖ ^ l +
      ∑ e ∈ Finset.Icc (-(c : ℤ)) (c : ℤ),
        ‖auxiliaryMonomial z (mixedSeparatedMonomial c₀ (some (ν, B, l, e)))‖ / r ^ e
  have hf : ∀ B l, 0 ≤ f B l := by intros; dsimp [f]; positivity
  exact (Finset.single_le_sum (f := f B) (fun l _ => hf B l) (Finset.mem_range.mpr hl)).trans
    (Finset.single_le_sum (f := fun B => ∑ l ∈ Finset.range c, f B l)
      (fun B _ => Finset.sum_nonneg (fun l _ => hf B l)) hB)

theorem auxiliaryEnvelope_tail_le {S : MixedSpec} (c₀ : ℝ) (ν : mixedTreeChargeSet S c₀)
    (Bs : Finset ℚ) (c : ℕ) {r : ℝ} (hr : 0 < r) (B : ℚ) (hB : B ∈ Bs)
    (l : ℕ) (hl : l < c) (z : Fin 6 → ℂ) :
    ‖auxiliaryExponential c₀ ν B z‖ * ‖z 3‖ ^ l ≤ auxiliaryEnvelope c₀ ν Bs c r z := by
  have hlocal : ‖auxiliaryExponential c₀ ν B z‖ * ‖z 3‖ ^ l ≤
      ‖auxiliaryExponential c₀ ν B z‖ * ‖z 3‖ ^ l +
        ∑ e ∈ Finset.Icc (-(c : ℤ)) (c : ℤ),
          ‖auxiliaryMonomial z (mixedSeparatedMonomial c₀ (some (ν, B, l, e)))‖ / r ^ e := by
    exact le_add_of_nonneg_right (by positivity)
  exact hlocal.trans (auxiliaryEnvelope_piece_le c₀ ν Bs c hr B hB l hl z)

theorem auxiliaryEnvelope_head_le {S : MixedSpec} (c₀ : ℝ) (ν : mixedTreeChargeSet S c₀)
    (Bs : Finset ℚ) (c : ℕ) {r : ℝ} (hr : 0 < r) (B : ℚ) (hB : B ∈ Bs)
    (l : ℕ) (hl : l < c) (e : ℤ) (he : e ∈ Finset.Icc (-(c : ℤ)) (c : ℤ)) (z : Fin 6 → ℂ) :
    ‖auxiliaryMonomial z (mixedSeparatedMonomial c₀ (some (ν, B, l, e)))‖ / r ^ e ≤
      auxiliaryEnvelope c₀ ν Bs c r z := by
  have hlocal := Finset.single_le_sum (f := fun e : ℤ =>
    ‖auxiliaryMonomial z (mixedSeparatedMonomial c₀ (some (ν, B, l, e)))‖ / r ^ e)
    (fun _ _ => by positivity) he
  have hadd : (∑ e ∈ Finset.Icc (-(c : ℤ)) (c : ℤ),
      ‖auxiliaryMonomial z (mixedSeparatedMonomial c₀ (some (ν, B, l, e)))‖ / r ^ e) ≤
      ‖auxiliaryExponential c₀ ν B z‖ * ‖z 3‖ ^ l +
        ∑ e ∈ Finset.Icc (-(c : ℤ)) (c : ℤ),
          ‖auxiliaryMonomial z (mixedSeparatedMonomial c₀ (some (ν, B, l, e)))‖ / r ^ e :=
    le_add_of_nonneg_left (by positivity)
  exact hlocal.trans (hadd.trans (auxiliaryEnvelope_piece_le c₀ ν Bs c hr B hB l hl z))

end Hilbert16.MixedLayers.MixedSepExpansion
