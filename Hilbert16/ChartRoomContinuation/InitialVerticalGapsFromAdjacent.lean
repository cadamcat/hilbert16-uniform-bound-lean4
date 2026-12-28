import Hilbert16.FlagPaths.CxAffine
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.VertCalc
/-! # Vertical jets of ordered logarithm gaps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.FlagPaths

/-- On nested vertical ranges, summing positive adjacent gaps preserves a
common jet constant and exponent. Source: `02-flags.tex:366–387,409–424`. -/
theorem initialVerticalGaps_jets_from_adjacent {m N p : ℕ} {B : ℝ}
    (cap : 0 ≤ B) (U : Fin m → Set ℝ) (reference : Fin m → ℝ)
    (logarithm : Fin m → ℝ → ℂ)
    (openU : ∀ i, IsOpen (U i)) (nested : ∀ i j, i ≤ j → U i ⊆ U j)
    (smooth : ∀ i, VSm (logarithm i) (U i))
    (floor : ∀ i j, i < j → 1 ≤ reference i - reference j)
    (adjacent : ∀ (i : Fin m) (h : i.val + 1 < m),
      let j : Fin m := ⟨i.val + 1, h⟩
      VJ N (B * (reference i - reference j) * plog p (reference i - reference j))
        (fun v => logarithm i v - logarithm j v) (U i)) :
    ∀ i j, i < j →
      VJ N (B * (reference i - reference j) * plog p (reference i - reference j))
        (fun v => logarithm i v - logarithm j v) (U i) := by
  let gap (i j : Fin m) := reference i - reference j
  let vg (i j : Fin m) := fun v => logarithm i v - logarithm j v
  have smoothGap (i j : Fin m) (ordered : i ≤ j) : VSm (vg i j) (U i) :=
    (smooth i).sub (fun n => (smooth j n).mono (nested i j ordered))
  suffices all : ∀ d : ℕ, ∀ i j : Fin m, j.val - i.val = d → i < j →
      VJ N (B * gap i j * plog p (gap i j)) (vg i j) (U i) by
    exact fun i j ordered => all (j.val - i.val) i j rfl ordered
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i j distance ordered
    have next : i.val + 1 < m := (Nat.succ_le_of_lt ordered).trans_lt j.isLt
    let e : Fin m := ⟨i.val + 1, next⟩
    have first : i < e := Fin.lt_def.mpr (by dsimp [e]; omega)
    have compare : e ≤ j := Fin.le_def.mpr (Nat.succ_le_of_lt ordered)
    rcases compare.eq_or_lt with same | after
    · simpa only [← same] using adjacent i next
    · have closer : j.val - e.val < d := by
        have order := Fin.lt_def.mp after
        dsimp only [e] at order ⊢
        omega
      have j₁ : VJ N (B * gap i e * plog p (gap i e)) (vg i e) (U i) := adjacent i next
      have j₂ : VJ N (B * gap e j * plog p (gap e j)) (vg e j) (U i) :=
        fun v hv => ih (j.val - e.val) closer e j rfl after v (nested i e first.le hv)
      have verticalSum : (fun v => vg i e v + vg e j v) = vg i j := by
        funext v
        dsimp [vg]
        ring
      have realSum : gap i e + gap e j = gap i j := by
        dsimp [gap]
        ring
      have f₁ : 1 ≤ gap i e := floor i e first
      have f₂ : 1 ≤ gap e j := floor e j after
      have w₁ := plog_mono f₁ (show gap i e ≤ gap i j by linarith only [realSum, f₂]) p
      have w₂ := plog_mono f₂ (show gap e j ≤ gap i j by linarith only [realSum, f₁]) p
      have jets := j₁.add (openU i) j₂ (smoothGap i e first.le)
        (fun n => (smoothGap e j after.le n).mono (nested i e first.le))
      rw [verticalSum] at jets
      refine jets.mono ?_
      calc
        _ ≤ B * gap i e * plog p (gap i j) + B * gap e j * plog p (gap i j) :=
          add_le_add (mul_le_mul_of_nonneg_left w₁ (mul_nonneg cap (zero_le_one.trans f₁)))
            (mul_le_mul_of_nonneg_left w₂ (mul_nonneg cap (zero_le_one.trans f₂)))
        _ = B * (gap i e + gap e j) * plog p (gap i j) := by ring
        _ = _ := by rw [realSum]

#print axioms initialVerticalGaps_jets_from_adjacent

end Hilbert16.FramePolynomial.ChartRoomAssembly
