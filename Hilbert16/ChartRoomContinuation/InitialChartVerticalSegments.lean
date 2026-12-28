import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagPaths.VertCalc
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
/-! # Vertical segments of the selected chart determination -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.FlagPaths

/-- The signed heights of the width-four angular range at the real column. -/
def initialVerticalSegment {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (j : Fin m) (u : ℝ) : Set ℝ :=
  Ioo (-(4 / P.rate j u)) (4 / P.rate j u)

/-- The selected logarithm along the vertical line through the real column. -/
def initialVerticalLog {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (D : BandDetermination P) (j : Fin m) (u : ℝ) (v : ℝ) : ℂ :=
  D.logarithm j ((u : ℂ) + Complex.I * v)

/-- Larger positive rates give smaller vertical segments.
Source: `02-flags.tex:352–364,366–387`. -/
theorem initialVerticalSegment_subset_of_rate_le {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} {j l : Fin m} {u : ℝ}
    (positive : 0 < P.rate l u) (ordered : P.rate l u ≤ P.rate j u) :
    initialVerticalSegment P j u ⊆ initialVerticalSegment P l u := by
  have widths : 4 / P.rate j u ≤ 4 / P.rate l u :=
    div_le_div_of_nonneg_left (by norm_num) positive ordered
  exact Ioo_subset_Ioo (neg_le_neg widths) widths

/-- The vertical segments parametrize the broad angular range at their real
column. Source: `02-flags.tex:352–364,389–407`. -/
theorem initialVerticalSegment_mem_angularRange {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} {j : Fin m} {u start v : ℝ}
    (past : start < u) (height : v ∈ initialVerticalSegment P j u) :
    (u : ℂ) + Complex.I * v ∈ angularRange P j 4 start := by
  exact ⟨by simpa using past, by simpa using abs_lt.mpr height⟩

/-- The actual logarithms of a determination are smooth on each admitted
vertical segment. Source: `02-flags.tex:352–364,389–407`. -/
theorem initialVerticalLog_smooth {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (D : BandDetermination P) {start u : ℝ} (j l : Fin m)
    (past : start < u) (inside : angularRange P j 4 start ⊆ D.domain) :
    VSm (initialVerticalLog D l u) (initialVerticalSegment P j u) := by
  intro r
  let line := fun v : ℝ => (u : ℂ) + Complex.I * v
  have smooth : ContDiff ℝ r line :=
    contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have covers : MapsTo line (initialVerticalSegment P j u) D.domain :=
    fun _ hv => inside (initialVerticalSegment_mem_angularRange past hv)
  exact ((D.logarithm_smooth l).of_le (by exact_mod_cast le_top)).comp smooth.contDiffOn covers

#print axioms initialVerticalSegment_subset_of_rate_le
#print axioms initialVerticalSegment_mem_angularRange
#print axioms initialVerticalLog_smooth

end Hilbert16.FramePolynomial.ChartRoomAssembly
