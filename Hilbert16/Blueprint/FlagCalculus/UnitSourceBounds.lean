import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
/-! # Growth and safe columns for source jets in the unit ball -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Unit source jets have exactly zero logarithmic growth. -/
theorem logPlusNorm_eq_zero_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : logPlusNorm z = 0 := by
  simp only [logPlusNorm, max_eq_left hz, Real.log_one]

/-- The original retained angular buffer has strictly positive real scale.
Source: 02-flags.tex:581–774; 03-separation.tex:84–89. -/
theorem AngularGeometry.scale_re_positive {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j i : Fin m} {z : ℂ}
    (hji : j ≤ i) (hz : z ∈ (G.room sign j).domain) :
    0 < ((G.determination sign j).scale i z).re := by
  have href := G.reference_positive sign j i z.re hz.1
  have hpositive : 0 < P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact hpositive.trans_le (G.retained_buffer sign j i z hji hz)

/-- Uncapped positive source anchors have nonnegative exceptional costs. -/
theorem FreePath.exceptional_nonnegative {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (i : Fin m) : 0 ≤ P.exceptional i := by
  cases h : P.uncappedAnchor i with
  | none => simp only [FreePath.exceptional, h]; norm_num
  | some x =>
    simp only [FreePath.exceptional, h]
    change 0 ≤ Real.log (2 + x)
    apply Real.log_nonneg
    have hx := P.uncapped_positive i x h
    linarith

/-- The first-band entering cost is zero, and later entering costs remain
nonnegative on their actual source paths. -/
theorem FreePath.enteringExceptional_nonnegative {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · exact P.exceptional_nonnegative _
  · exact le_rfl

end Hilbert16.Blueprint
