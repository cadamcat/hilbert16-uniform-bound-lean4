import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.L2Lit
import Hilbert16.TerminalAnnuli.L3Rep
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitAtlasEq
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAnnuli
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.SwapData
import Hilbert16.TerminalAnnuli.SwapPiece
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

/-- The logarithmic annulus package, given a literal chart presentation of
every logarithmic annulus piece together with the straightened literal
systems over its atlas. -/
theorem terminal_logarithmic_annuli_of_presentation
    (hP : ∀ (d a : ℕ) (A : PolynomialFieldFamily d a) (P : ScalarIdentityPiece A) (ε : ℝ)
      (N : AnnulusForm P ε), N.statePower = 1 → N.clockPower = 0 →
        ∃ L0 : LiteralChartPresentation P, Nonempty (L3LitPart (presAtlas L0 N) N))
    (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ (d a : ℕ) (A : PolynomialFieldFamily d a)
      (P : ScalarIdentityPiece A) (ε : ℝ), 0 < ε → ε ≤ η →
      ∀ N : AnnulusForm P ε, N.FitsFrame F →
        N.statePower = 1 → N.clockPower = 0 → Nonempty (TerminalPieceCatalog P) :=
  terminal_logarithmic_annuli_of_literal (fun d a A P ε N hm hc => by
    obtain ⟨L0, ⟨H⟩⟩ := hP d a A P ε N hm hc
    exact ⟨logLiteralInput_of L0 N H⟩) F

#print axioms logLiteralInput_of
#print axioms terminal_logarithmic_annuli_of_presentation

end Hilbert16.TerminalAnnuli
