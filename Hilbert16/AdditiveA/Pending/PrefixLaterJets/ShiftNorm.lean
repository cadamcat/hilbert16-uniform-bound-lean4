import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Norms of shift monomials -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The modulus of a shift monomial from node `j` on is `exp (-Σ_{l ≥ j} ν_l Re Z_l)`.

Proof sketch: `flagShiftFrom` (`OneRateLayers/FlagPresentation.lean`) is `Complex.exp (-Σ …)`;
`Complex.norm_exp`, `Complex.neg_re`, `Complex.re_sum`, and termwise
`(if j ≤ l then (ν_l : ℂ) Z_l else 0).re = if j ≤ l then ν_l Re Z_l else 0` (`split_ifs`,
`Complex.re_ofReal_mul`, `Complex.zero_re`). Source: `03-separation.tex:62–76`. -/
theorem norm_flagShiftFrom (E : FlagChartExtension D) (j : ℕ) (ν : Space m)
    (x : ComplexSpace (n + k)) :
    ‖flagShiftFrom E j ν x‖ =
      Real.exp (-∑ l : Fin m, if j ≤ l.val then ν l * (flagScales E x l).re else 0) := by
  have hterm : ∀ l : Fin m,
      (if j ≤ l.val then (ν l : ℂ) * flagScales E x l else 0).re =
        if j ≤ l.val then ν l * (flagScales E x l).re else 0 := by
    intro l
    split_ifs
    · exact Complex.re_ofReal_mul _ _
    · exact Complex.zero_re
  unfold flagShiftFrom
  rw [Complex.norm_exp, Complex.neg_re, Complex.re_sum]
  simp only [hterm]

end Hilbert16.AdditiveA
