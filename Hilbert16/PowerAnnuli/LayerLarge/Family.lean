import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LyCentersExist
import Hilbert16.PowerAnnuli.LayerLarge.RoomDefs
import Hilbert16.PowerAnnuli.LayerLarge.Rooms
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# Finite families of residual layer rooms

For annulus data with time power one and state power one, finitely many real
ordinary centers carry residual layer rooms with constants depending only on
the frame, each with finitely many library rooms over its realized centers;
every realized ordinary block lies within a fixed slack of a center.
Source: 10-terminal.tex:519-530.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/-- A finite family of residual layer rooms covering the realized ordinary
blocks. -/
structure LyFamily (N : AnnulusData P ε) (K : LyConst) (D : ℕ) (pS : ℝ) where
  count : ℕ
  ω₀ : Fin count → Space N.factor.ordinaryCount
  W : ∀ q, LyRoom N.factor.field.value N.profiles.clockPower N.profiles.statePower (ω₀ q) K
  Cs : ∀ q, LyCenters (W q) D
  cover : ∀ x ∈ P.region, ∃ q,
    ‖N.factor.ordinary (fun j => x (Fin.castAdd 2 j)) - ω₀ q‖ < pS

end Hilbert16.PowerAnnuli
