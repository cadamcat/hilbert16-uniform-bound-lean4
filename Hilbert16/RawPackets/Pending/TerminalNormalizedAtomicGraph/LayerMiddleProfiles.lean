import Mathlib.Topology.Algebra.Order.Field
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripOriginal
/-! # Exact middle-interval clocks and endpoint amplitudes -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The time shift stays independent until its physical clock tie is used. -/
def layerMiddleTime {𝕜 : Type*} [CommRing 𝕜] (δ s : 𝕜) : 𝕜 := δ + (1 - 2 * δ) * s

theorem layerMiddleTime_derivative (δ s : ℝ) :
    HasDerivAt (layerMiddleTime δ) (1 - 2 * δ) s := by
  simpa only [layerMiddleTime, id_eq, mul_one, zero_add] using!
    (hasDerivAt_const s δ).add ((hasDerivAt_id s).const_mul (1 - 2 * δ))

theorem layerMiddleTime_mem {δ s : ℝ} (hδ : δ ∈ Icc (0 : ℝ) (1 / 2))
    (hs : s ∈ Icc (0 : ℝ) 1) : layerMiddleTime δ s ∈ Icc (0 : ℝ) 1 := by
  have hc : 0 ≤ 1 - 2 * δ := by linarith [hδ.2]
  have hl := mul_nonneg hc hs.1
  have hu := mul_le_mul_of_nonneg_left hs.2 hc
  dsimp only [layerMiddleTime]
  constructor <;> nlinarith [hδ.1]

theorem layerMiddleShift_mem {A q : ℝ} (hA : 0 ≤ A) (hq : 0 < q) (hAq : 2 * A ≤ q) :
    A / q ∈ Icc (0 : ℝ) (1 / 2) := by
  refine ⟨div_nonneg hA hq.le, (div_le_iff₀ hq).mpr ?_⟩
  linarith

theorem layerMiddleTime_clock (A q s : ℝ) (hq : q ≠ 0) :
    q * layerMiddleTime (A / q) s = A + (q - 2 * A) * s := by
  unfold layerMiddleTime
  field_simp
  <;> ring

theorem layerMiddleTime_complement (δ s : ℝ) :
    1 - layerMiddleTime δ s = layerMiddleTime δ (1 - s) := by
  unfold layerMiddleTime
  ring

/-- Both old endpoint profiles are exact middle-interval profiles, with
the same residual clock and fixed-strip inner amplitudes.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem layerProfiles_middle_reanchor (E : ChargeList) (A q s : ℝ)
    (e : Space E.count) (hq : q ≠ 0) :
    layerProfiles E q (layerMiddleTime (A / q) s) e =
      layerProfiles E (q - 2 * A) s (layerProfiles E A 1 e) := by
  ext j
  simp only [layerProfiles, mul_assoc, ← Real.exp_add]
  congr 2
  have h := layerMiddleTime_clock A q s hq
  nlinarith [show -(E.weight j : ℝ) * q * layerMiddleTime (A / q) s =
    -(E.weight j : ℝ) * (q * layerMiddleTime (A / q) s) by ring]

theorem layerMiddleTime_endpoints (δ : ℝ) :
    layerMiddleTime δ 0 = δ ∧ layerMiddleTime δ 1 = 1 - δ := by
  dsimp only [layerMiddleTime]
  constructor <;> ring

theorem layer_middle_clock_and_shift_limits (q : ℕ → ℝ) (large : Tendsto q atTop atTop)
    (A : ℝ) :
    Tendsto (fun n => q n - 2 * A) atTop atTop ∧
      Tendsto (fun n => A / q n) atTop (𝓝 0) := by
  constructor
  · simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(2 * A)) large
  · simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := A)).mul (tendsto_inv_atTop_zero.comp large)

end Hilbert16.RawPackets
