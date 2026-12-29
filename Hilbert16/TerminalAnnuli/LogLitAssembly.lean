import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.L2Lit
import Hilbert16.TerminalAnnuli.L3Rep
import Hilbert16.TerminalAnnuli.LogAnnuli
import Hilbert16.TerminalAnnuli.LitAtlasEq
/-!
# Literal inputs of logarithmic annuli from literal chart presentations

From a literal chart presentation of the piece, the logarithmic chart atlas
and all literal systems of the bounded-slope catalog (over the atlas and over
its reversed clock) are constructed. The literal systems of the
small-amplitude and large-amplitude catalogs over the straightened atlases
remain as the only further input.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The literal atlas of a presentation of an annulus piece. -/
abbrev presAtlas (L0 : LiteralChartPresentation P) {ε : ℝ} (N : AnnulusForm P ε) : LogChartAtlas P :=
  litAtlas L0 (baseWitness L0 N.positive_state 1 (Or.inl rfl))

/-- The literal systems over the straightened atlases. -/
structure L3LitPart (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε) where
  lit3 : ∀ (hε : ε < N.factor.radius / 4) (hε0 : 0 ≤ ε), L3LiteralSystems C (formData N hε hε0)
  lit3neg : ∀ (hε : ε < N.factor.radius / 4) (hε0 : 0 ≤ ε),
    L3LiteralSystems C.neg (formData N hε hε0)
  lit1 : ∀ (hε : ε < N.factor.radius / 4) (hε0 : 0 ≤ ε)
    (hm : (formData N hε hε0).statePower = 1) (hc : (formData N hε hε0).clockPower = 0)
    (hε2 : ε ≤ 1 / 2) (hερ : ε < swapRadius (formData N hε hε0)),
    L3LiteralSystems (swapAtlas (hm := hm) (hc := hc) (hε := hε2) C 1 (Or.inl rfl))
      (swapData (formData N hε hε0) hm hc hε2 hερ)
  lit1neg : ∀ (hε : ε < N.factor.radius / 4) (hε0 : 0 ≤ ε)
    (hm : (formData N hε hε0).statePower = 1) (hc : (formData N hε hε0).clockPower = 0)
    (hε2 : ε ≤ 1 / 2) (hερ : ε < swapRadius (formData N hε hε0)),
    L3LiteralSystems (swapAtlas (hm := hm) (hc := hc) (hε := hε2) C 1 (Or.inl rfl)).neg
      (swapData (formData N hε hε0) hm hc hε2 hερ)

/-- The literal input of a logarithmic annulus from a literal chart
presentation and the straightened literal systems. -/
def logLiteralInput_of (L0 : LiteralChartPresentation P) {ε : ℝ} (N : AnnulusForm P ε)
    (H : L3LitPart (presAtlas L0 N) N) : LogLiteralInput N where
  C := presAtlas L0 N
  lit2 := l2Literal L0 (baseWitness L0 N.positive_state 1 (Or.inl rfl)) N
  lit2neg := l2LiteralNeg L0 N.positive_state N
  lit3 := H.lit3
  lit3neg := H.lit3neg
  lit1 := H.lit1
  lit1neg := H.lit1neg

end Hilbert16.TerminalAnnuli
