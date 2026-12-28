import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.PowerAnnuli.LayerLarge.FieldDefs
import Hilbert16.TerminalModels.ComplexActionProfiles
/-!
# Residual layer field: `lyValue_zero_layers`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalModels

variable {k r : ℕ}

/- Proof sketch. At this argument `lyE = 0` and `lyH = 0` (`simp [lyE, lyH]`), so every fast
slot `0 * _ + 0 * _` is `0` and `lySlots a b σ w = lySlots0 a b σ w` (`funext` with
`Fin.lastCases`; the pure slots and the ratio entry agree by definition). Hence
`lyMap = lyMap0`, the difference of the two `G.value`s is `0`, and `lyValue = _ * 0 = 0`. -/
/-- The residual layer field vanishes at zero layers. -/
theorem lyValue_zero_layers (G : BoundedAnalyticField (k + (r + 1) + 1)) (a b : Fin r → ℚ)
    (σ : Bool) (c : ℝ) (t z : ℂ) (η : ComplexSpace (lyDim k r)) :
    lyValue G a b σ c (Fin.append (Fin.append (Fin.append
      (Fin.append (fun _ : Fin 1 => t) (0 : ComplexSpace r)) (0 : ComplexSpace r))
        (fun _ : Fin 1 => z)) η) = 0 := by
  let w : LyArg k r := Fin.append (Fin.append (Fin.append
    (Fin.append (fun _ : Fin 1 => t) (0 : ComplexSpace r)) (0 : ComplexSpace r))
      (fun _ : Fin 1 => z)) η
  have hE : lyE w = 0 := by
    ext j
    simp [lyE, w]
  have hH : lyH w = 0 := by
    ext j
    simp [lyH, w]
  have hSlots : lySlots a b σ w = lySlots0 a b σ w := by
    funext j
    simp [lySlots, lySlots0, hE, hH]
  have hMap : lyMap a b σ w = lyMap0 a b σ w := by
    simp [lyMap, lyMap0, hSlots]
  simp [lyValue, w, hMap]

end Hilbert16.PowerAnnuli
