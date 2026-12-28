import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.LayerLarge.Field
import Hilbert16.PowerAnnuli.LayerLarge.FieldDefs
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LyLargerRoom
import Hilbert16.PowerAnnuli.LayerLarge.RoomDefs
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.ZeroBase
/-!
# Residual layer specs

At a realized center `c = (z_c, η_c)` of a residual layer room, for the side
sign `s = κ σ` and the orientation `σ` of the action along the passage, the
zero-base one-rate layer spec has left layers the fast slots with
`s b_j < 0` and right layers those with `s b_j > 0`, integer weights
`D |b_j|`, field the residual layer field with coefficient `s D`, state center
`z_c` and parameter center `η_c`.
Source: 10-terminal.tex:519-530; 07-regular.tex:24-40.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {k r : ℕ}

namespace LyRoom

variable {f : ComplexSpace (k + r + 1) → ℂ} {a b : Fin r → ℚ} {ω₀ : Space k} {K : LyConst}
variable (W : LyRoom f a b ω₀ K)

/-- The residual layer spec at a realized center for the side sign `s`, the
orientation `σ` and the charge unit `D`. -/
def spec (s : ℝ) (σ : Bool) (D : ℕ) (c : ℝ × Space (lyDim k r)) (hc : c ∈ W.centerSet) :
    LayerSpec where
  left := residCharges (leftSide s b) b D
  right := residCharges (rightSide s b) b D
  ordinaryDimension := lyDim k r
  base := zeroBase (lyDim k r) c.1 K.ρs K.ρs K.ρs_pos K.ρs_pos c.2 K.ρp K.ρp_pos
  field := lyField W.Rd.resid a b σ (s * D)
  profileRadius := K.ρm
  profileRadius_positive := K.ρm_pos
  zero_layers := fun t z η => lyField_zero_layers W.Rd.resid a b σ (s * D) t z η
  larger_room := fun t z E H η ht hE hH hz hη =>
    ly_larger_room W σ c hc t z E H η ht hE hH hz hη

theorem spec_base_zero (s : ℝ) (σ : Bool) (D : ℕ) (c : ℝ × Space (lyDim k r))
    (hc : c ∈ W.centerSet) : ∀ w, (W.spec s σ D c hc).base.field.realValue w = 0 :=
  fun w => zeroField_realValue _ w

end LyRoom

/-- A residual layer point from its rate, layer amplitudes, input and
ordinary parameter. -/
def lyPoint (S : LayerSpec) (rate : ℝ) (E : Space S.left.count) (H : Space S.right.count)
    (zin : ℝ) (η : Space S.ordinaryDimension) : LayerPoint S :=
  (layerEquiv S.left.count S.right.count S.ordinaryDimension).symm (rate, E, H, zin, η)

end Hilbert16.PowerAnnuli
