import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Splitting a shift monomial at its first node -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A shift exponent vanishing before node `j` gives the full shift monomial as the current power
`exp (-ν_j Z_j)` times the shift from node `j + 1` on.

Proof sketch: unfold `flagShiftFrom` (`OneRateLayers/FlagPresentation.lean`); in the left sum every
condition `0 ≤ l.val` holds. Write `∑ l, ν l Z_l = ν j Z_j + ∑ l, if j.val + 1 ≤ l.val then ν l Z_l
else 0` term by term (`Finset.sum_congr` after `Finset.add_sum_erase` at `j`, or
`Finset.sum_ite`; `lt_trichotomy l j`: `l < j` gives `ν l = 0`), then `neg_add` and
`Complex.exp_add`. Source: `03-separation.tex:62–76`; `07-regular.tex:436–447`. -/
theorem flagShiftFrom_zero_eq_exp_mul_succ (E : FlagChartExtension D) (j : Fin m) (ν : Space m)
    (hν : ∀ l : Fin m, l < j → ν l = 0) (x : ComplexSpace (n + k)) :
    flagShiftFrom E 0 ν x =
      Complex.exp (-(ν j : ℂ) * flagScales E x j) * flagShiftFrom E (j.val + 1) ν x := by
  have key : ∀ l : Fin m,
      (if 0 ≤ l.val then (ν l : ℂ) * flagScales E x l else 0) =
        (if l = j then (ν l : ℂ) * flagScales E x l else 0) +
          (if j.val + 1 ≤ l.val then (ν l : ℂ) * flagScales E x l else 0) := by
    intro l
    rcases lt_trichotomy l j with h | h | h
    · have hl : ν l = 0 := hν l h
      have hlt : l.val < j.val := Fin.lt_def.mp h
      have hn : ¬ (j.val + 1 ≤ l.val) := by omega
      have hne : l ≠ j := h.ne
      simp [hl, hn, hne]
    · rw [h]
      simp
    · have hgt : j.val < l.val := Fin.lt_def.mp h
      have hp : j.val + 1 ≤ l.val := by omega
      have hne : l ≠ j := h.ne'
      simp [hne, hp]
  have hsum : (∑ l : Fin m, if 0 ≤ l.val then (ν l : ℂ) * flagScales E x l else 0) =
      (ν j : ℂ) * flagScales E x j +
        ∑ l : Fin m, if j.val + 1 ≤ l.val then (ν l : ℂ) * flagScales E x l else 0 := by
    rw [Finset.sum_congr rfl (fun l _ => key l), Finset.sum_add_distrib]
    simp
  unfold flagShiftFrom
  rw [← Complex.exp_add, hsum]
  congr 1
  ring

end Hilbert16.AdditiveA
