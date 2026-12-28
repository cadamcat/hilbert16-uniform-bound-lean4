import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.LayerLarge.Field
import Hilbert16.PowerAnnuli.LayerLarge.FieldDefs
/-!
# Room constants of the residual layer specs

A residual layer room around a real residual center `ω₀` is residual data
there together with fixed radii: the state radius `ρs` (also the time and
state slack of the zero base), the parameter radius `ρp`, the profile radius
`ρm`, and the size of the realized centers (state `≤ Zc`, ordinary block within
`ρO ≤ ρ₁ / 2` of `ω₀`, pure inner slots and `δ` at most `Yc`, relative action length
`M ∈ [0, 9]`). The constant `Ka` bounds the anchoring powers `y^{a_j}` and
`(y / (1 + M))^{a_j}` on the complex room.
Source: 10-terminal.tex:519-530.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint
open Hilbert16.BoxKernels (argOrd argProf)

variable {k r : ℕ}

/-- The bound `64^{Σ |a_j|}` of the anchoring powers on the complex room. -/
def lyKa (a : Fin r → ℚ) : ℝ := Real.rpow 64 (∑ j, |((a j : ℚ) : ℝ)|)

/-- Room constants of residual layer specs. -/
structure LyConst where
  ρ₁ : ℝ
  ρ₃ : ℝ
  Mr : ℝ
  Cr : ℝ
  Ka : ℝ
  Zc : ℝ
  ρO : ℝ
  Yc : ℝ
  ρs : ℝ
  ρp : ℝ
  ρm : ℝ
  ρ₁_pos : 0 < ρ₁
  ρ₃_pos : 0 < ρ₃
  Cr_ge : 1 ≤ Cr
  Ka_ge : 1 ≤ Ka
  Zc_nonneg : 0 ≤ Zc
  ρO_nonneg : 0 ≤ ρO
  Yc_nonneg : 0 ≤ Yc
  ρs_pos : 0 < ρs
  ρp_pos : 0 < ρp
  ρm_pos : 0 < ρm
  hZ : Zc + 3 * ρs < min ρ₁ ρ₃
  hO : ρO + ρp < ρ₁
  hY : (Yc + ρp) * Ka < min ρ₁ ρ₃ / 4
  hδ : Yc + ρp < 1 / 16
  hp : ρp < 1 / 64
  hm : ρm * Ka < min ρ₁ ρ₃ / 8
  hs : ρs < 1 / 128
  hO2 : 2 * ρO ≤ ρ₁

/-- A residual layer room: residual data at the real center `ω₀` with the
constants `K`, whose profile powers have anchoring bound at most `K.Ka`. -/
structure LyRoom (f : ComplexSpace (k + r + 1) → ℂ) (a b : Fin r → ℚ) (ω₀ : Space k)
    (K : LyConst) where
  Rd : AnnularResidual f a b (complexify ω₀) K.ρ₁ K.ρ₃ K.Mr K.Cr
  Ka_le : lyKa a ≤ K.Ka

namespace LyRoom

variable {f : ComplexSpace (k + r + 1) → ℂ} {a b : Fin r → ℚ} {ω₀ : Space k} {K : LyConst}
/-- The realized centers: state, ordinary block, pure inner slots with `δ`,
and relative action length. -/
def centerSet (_W : LyRoom f a b ω₀ K) : Set (ℝ × Space (lyDim k r)) :=
  {c | |c.1| ≤ K.Zc ∧ ‖argOrd c.2 - ω₀‖ ≤ K.ρO ∧ ‖argProf c.2‖ ≤ K.Yc ∧
    c.2 (Fin.last _) ∈ Icc (0 : ℝ) 9}

end LyRoom

end Hilbert16.PowerAnnuli
