import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.TailDefs
/-!
# The tail constant of one tree with a column cut

`stColConst f μ A₀ βT Cmax q C h L` bounds the residues of one tree outside the retained set `{A < A₀, B < C A}`
(per factorial budget and per `e^{E₀}`): the slanted sector with vertex `-A₀ - βT h` and the columns below `A₀`, at the
small radius `stTailR₀ μ h` and the far threshold `stColY₀ A₀ Cmax h`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

/-- The small radius of the tail contours. -/
def stTailR₀ (μ : ℝ) (h : ℂ) : ℝ := min 1 (μ * |h.im| / 2)

/-- The far threshold of the column estimate. -/
def stColY₀ (A₀ Cmax : ℝ) (h : ℂ) : ℝ := 8 * (A₀ + Cmax + 4)

/-- The part of the slanted sector in the tail constant. -/
def stColTPart (f μ A₀ βT Cmax : ℝ) (h L : ℂ) : ℝ :=
  2 / ((h * L).re / ‖h‖) * smallPoleConst f (|h.im| / ‖h‖ / 2) μ (stColY₀ A₀ Cmax h) ‖-(A₀ : ℂ) - (βT : ℂ) * h‖ +
    2 / (L.re / 4) * smallPoleConst f (|h.im| / 4) μ (stColY₀ A₀ Cmax h) ‖-(A₀ : ℂ) - (βT : ℂ) * h‖ + 2 * Real.pi +
    Real.pi * stTailR₀ μ h * smallPoleConst f (|h.im| / 4) μ (stColY₀ A₀ Cmax h) (‖-(A₀ : ℂ) - (βT : ℂ) * h‖ + stTailR₀ μ h)

/-- The part of the column `k` in the tail constant (vertices `-(k/q ∓ 1/(2q)) - C(k/q) h`). -/
def stColPart (f μ A₀ Cmax : ℝ) (q : ℕ) (C : ℝ → ℝ) (h L : ℂ) (k : ℕ) : ℝ :=
  2 / ((h * L).re / ‖h‖) *
      (smallPoleConst f (|h.im| / ‖h‖ / 2) μ (stColY₀ A₀ Cmax h)
          ‖-(((k : ℝ) / q - 1 / (2 * q) : ℝ) : ℂ) - (C ((k : ℝ) / q) : ℂ) * h‖ +
        smallPoleConst f (|h.im| / ‖h‖ / 2) μ (stColY₀ A₀ Cmax h)
          ‖-(((k : ℝ) / q + 1 / (2 * q) : ℝ) : ℂ) - (C ((k : ℝ) / q) : ℂ) * h‖) +
    ((k : ℝ) / q + 1 / (2 * q) - ((k : ℝ) / q - 1 / (2 * q))) *
      smallPoleConst f (|h.im| / 4) μ (stColY₀ A₀ Cmax h)
        (‖-(((k : ℝ) / q - 1 / (2 * q) : ℝ) : ℂ) - (C ((k : ℝ) / q) : ℂ) * h‖ +
          (stTailR₀ μ h + ((k : ℝ) / q + 1 / (2 * q) - ((k : ℝ) / q - 1 / (2 * q))))) +
    4 * Real.pi +
    Real.pi * stTailR₀ μ h *
      (smallPoleConst f (|h.im| / 4) μ (stColY₀ A₀ Cmax h)
          (‖-(((k : ℝ) / q - 1 / (2 * q) : ℝ) : ℂ) - (C ((k : ℝ) / q) : ℂ) * h‖ + stTailR₀ μ h) +
        smallPoleConst f (|h.im| / 4) μ (stColY₀ A₀ Cmax h)
          (‖-(((k : ℝ) / q + 1 / (2 * q) : ℝ) : ℂ) - (C ((k : ℝ) / q) : ℂ) * h‖ + stTailR₀ μ h))

/-- The tail constant of one tree with a column cut. -/
def stColConst (f μ A₀ βT Cmax : ℝ) (q : ℕ) (C : ℝ → ℝ) (h L : ℂ) : ℝ :=
  (stColTPart f μ A₀ βT Cmax h L + ∑ k ∈ Finset.range ⌈(q : ℝ) * A₀⌉₊, stColPart f μ A₀ Cmax q C h L k) /
    (2 * Real.pi)

/-- The modulus bound of the contour points of the tail constant. -/
def stColSmax (A₀ Cmax : ℝ) : ℝ := A₀ + Cmax + 3

/-- The constant part of the exponent of the near-pole constants. -/
def stColExpA (f μ A₀ Cmax : ℝ) : ℝ :=
  (16 * (stColSmax A₀ Cmax + 1) / f + 1) +
    (4 * (8 * (A₀ + Cmax + 4)) / f + 1) * Real.log (max 1 (9 * (8 * (A₀ + Cmax + 4)) / (8 * μ)))

/-- The rate of the logarithmic loss in the exponent of the near-pole constants. -/
def stColExpB (f A₀ Cmax : ℝ) : ℝ := 16 * (stColSmax A₀ Cmax + 1) / f + 4 * (8 * (A₀ + Cmax + 4)) / f + 3

/-- The constant factor of the tail constant. -/
def stColK (f μ A₀ Cmax : ℝ) (q : ℕ) : ℝ :=
  (((4 + Real.pi) + ((q : ℝ) * A₀ + 1) * (5 + 2 * Real.pi)) * ((2 / 9 + 1 / μ) * Real.exp (stColExpA f μ A₀ Cmax)) +
      2 * Real.pi + ((q : ℝ) * A₀ + 1) * (4 * Real.pi)) / (2 * Real.pi)

end Hilbert16.MixedLayers
