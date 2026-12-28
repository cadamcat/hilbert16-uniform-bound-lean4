import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveInfiniteRatioClocks
import Hilbert16.TerminalModels.AdditiveActionCoordinate
/-! # Exact multiplicative middle clocks for additive passages -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def additiveMiddleInner (A q : ℝ) : ℝ := A * q

def additiveMiddleOuter (A q Q δ : ℝ) : ℝ := Q / A - δ * q * Real.log A

def additiveMiddleDelta (A δ : ℝ) : ℝ := δ / A

/-- The logarithmic action changes by one constant. The physical damping
coefficient is unchanged on the entire independent middle interval.
Source: 10-terminal.tex:316–330,890–945; 11-counting.tex:724–778. -/
theorem additiveMiddleAction_identity (A q δ w : ℝ) (hA : 0 < A) (hq : 0 < q) (hw : 0 < w) :
    action (additiveMiddleInner A q) (additiveMiddleDelta A δ) w =
      action q δ w - δ * q * Real.log A := by
  simp only [action, additiveMiddleInner, additiveMiddleDelta,
    Real.log_div hw.ne' (mul_pos hA hq).ne', Real.log_div hw.ne' hq.ne',
    Real.log_mul hA.ne' hq.ne']
  field_simp [hA.ne']
  <;> ring

theorem additiveMiddleDelta_inner (A q δ : ℝ) (hA : A ≠ 0) :
    additiveMiddleDelta A δ * additiveMiddleInner A q = δ * q := by
  dsimp only [additiveMiddleDelta, additiveMiddleInner]
  field_simp

theorem additiveMiddleOuter_clockRatio (A q Q δ : ℝ) (hA : A ≠ 0) (hq : q ≠ 0) :
    additiveMiddleOuter A q Q δ / additiveMiddleInner A q =
      (Q / q) / (A * A) - δ * Real.log A / A := by
  dsimp only [additiveMiddleOuter, additiveMiddleInner]
  field_simp
  <;> ring

theorem additiveMiddleOuter_oldRatio (A q Q δ : ℝ) (hA : A ≠ 0) (hQ : Q ≠ 0) :
    additiveMiddleOuter A q Q δ / Q = 1 / A - δ * (q / Q) * Real.log A := by
  dsimp only [additiveMiddleOuter]
  field_simp
  <;> ring

/-- Every physical point with old action Q/A is the new outer endpoint
in the same logarithmic action coordinate. No physical state is changed.
Source: 10-terminal.tex:316–330,890–945. -/
theorem additiveMiddleOuter_action (A q Q δ w : ℝ) (hA : 0 < A) (hq : 0 < q)
    (hw : 0 < w) (heq : action q δ w = Q / A) :
    action (additiveMiddleInner A q) (additiveMiddleDelta A δ) w =
      additiveMiddleOuter A q Q δ := by
  rw [additiveMiddleAction_identity A q δ w hA hq hw, heq]
  rfl

end Hilbert16.RawPackets
