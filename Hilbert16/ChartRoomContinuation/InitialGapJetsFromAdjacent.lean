import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealClasses
/-! # Real jets of sums of adjacent logarithm gaps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.FlagPaths

/-- A common jet bound on the positive adjacent gaps controls all ordered
gaps with the same constant and power. Source: `02-flags.tex:366–387,409–424`. -/
theorem initialGap_jets_from_adjacent {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (u : ℝ) {B : ℝ} (nonnegative : 0 ≤ B) (p N : ℕ)
    (floor : ∀ i j, i < j → 1 ≤ P.referenceLog i u - P.referenceLog j u)
    (adjacent : ∀ (i : Fin m) (h : i.val + 1 < m), JetsAt N B p
      (fun v => P.referenceLog i v - P.referenceLog (⟨i.val + 1, h⟩ : Fin m) v) u) :
    ∀ i j, i < j → JetsAt N B p (fun v => P.referenceLog i v - P.referenceLog j v) u := by
  let gap (i j : Fin m) (v : ℝ) := P.referenceLog i v - P.referenceLog j v
  have smooth (i j : Fin m) (r : ℕ) : ContDiff ℝ r (gap i j) :=
    ((P.referenceLog_smooth i).sub (P.referenceLog_smooth j)).of_le (by exact_mod_cast le_top)
  suffices all : ∀ d : ℕ, ∀ i j : Fin m, j.val - i.val = d → i < j → JetsAt N B p (gap i j) u by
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
      have j₁ : JetsAt N B p (gap i e) u := adjacent i next
      have j₂ := ih (j.val - e.val) closer e j rfl after
      have sum : gap i j = gap i e + gap e j := by
        funext v
        dsimp [gap]
        ring
      have f₁ : 1 ≤ gap i e u := floor i e first
      have f₂ : 1 ≤ gap e j u := floor e j after
      have w₁ : plog p (gap i e u) ≤ plog p (gap i j u) := by
        refine plog_mono f₁ ?_ p
        rw [sum, Pi.add_apply]
        linarith only [f₂]
      have w₂ : plog p (gap e j u) ≤ plog p (gap i j u) := by
        refine plog_mono f₂ ?_ p
        rw [sum, Pi.add_apply]
        linarith only [f₁]
      intro r hr hrN
      have derivative : iteratedDeriv r (gap i j) u =
          iteratedDeriv r (gap i e) u + iteratedDeriv r (gap e j) u :=
        (congrArg (fun f => iteratedDeriv r f u) sum).trans
          (iteratedDeriv_add (smooth i e r).contDiffAt (smooth e j r).contDiffAt)
      rw [derivative]
      refine (abs_add_le _ _).trans ((add_le_add (j₁ r hr hrN) (j₂ r hr hrN)).trans ?_)
      calc
        _ ≤ B * gap i e u * plog p (gap i j u) + B * gap e j u * plog p (gap i j u) :=
          add_le_add (mul_le_mul_of_nonneg_left w₁ (mul_nonneg nonnegative (zero_le_one.trans f₁)))
            (mul_le_mul_of_nonneg_left w₂ (mul_nonneg nonnegative (zero_le_one.trans f₂)))
        _ = B * (gap i e u + gap e j u) * plog p (gap i j u) := by ring
        _ = B * gap i j u * plog p (gap i j u) := by
          exact congrArg (fun g => B * g * plog p (gap i j u)) (congrFun sum u).symm

#print axioms initialGap_jets_from_adjacent

end Hilbert16.FramePolynomial.ChartRoomAssembly
