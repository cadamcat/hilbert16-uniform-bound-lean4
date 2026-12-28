import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
/-! # Exact independent slow-profile reanchoring at multiplicative cuts -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def additiveReanchoredSlow (L : SlowProfileList) (q Q q' Q' : ℝ)
    (χ : Space L.count) : Space L.count :=
  fun j => χ j * Real.rpow (if L.exponent j < 0 then q' / q else Q' / Q) (L.exponent j : ℝ)

/-- The old slow profiles agree on the whole independent middle interval
after reanchoring their signed powers. The amplitudes remain separate
from the new clock arguments until the physical graph is imposed.
Source: 10-terminal.tex:316–330,890–945; 11-counting.tex:724–778. -/
theorem additiveReanchoredSlow_identity (L : SlowProfileList) (q Q q' Q' w : ℝ)
    (χ : Space L.count) (hq : 0 < q) (hQ : 0 < Q) (hq' : 0 < q') (hQ' : 0 < Q')
    (hw : 0 < w) :
    slowProfiles L q' Q' w (additiveReanchoredSlow L q Q q' Q' χ) = slowProfiles L q Q w χ := by
  ext j
  simp only [slowProfiles, additiveReanchoredSlow, Real.rpow_eq_pow]
  split_ifs
  · rw [mul_assoc, ← Real.mul_rpow (div_nonneg hq'.le hq.le) (div_nonneg hw.le hq'.le)]
    congr 2
    field_simp
  · rw [mul_assoc, ← Real.mul_rpow (div_nonneg hQ'.le hQ.le) (div_nonneg hw.le hQ'.le)]
    congr 2
    field_simp

/-- The limiting signed-power amplitudes after a fixed multiplicative cut. -/
def additiveMiddleSlowLimit (L : SlowProfileList) (A : ℝ) (χ : Space L.count) : Space L.count :=
  fun j => χ j * Real.rpow A (-|(L.exponent j : ℝ)|)

/-- All nonconstant powers decay together as the single cut scale grows.
This finite-dimensional limit is chosen before requesting an input radius.
Source: 10-terminal.tex:316–330; 11-counting.tex:724–778. -/
theorem additiveMiddleSlowLimit_tendsto_zero (L : SlowProfileList) (χ : Space L.count) :
    Tendsto (fun A => additiveMiddleSlowLimit L A χ) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have he : (L.exponent j : ℝ) ≠ 0 := by exact_mod_cast L.nonzero j
  simpa only [additiveMiddleSlowLimit, Real.rpow_eq_pow, mul_zero, Pi.zero_apply] using
    (tendsto_const_nhds (x := χ j)).mul (tendsto_rpow_neg_atTop (abs_pos.mpr he))

end Hilbert16.RawPackets
