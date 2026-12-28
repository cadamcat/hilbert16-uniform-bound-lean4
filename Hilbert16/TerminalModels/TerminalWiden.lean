import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame4
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Preparation.Statements
import Hilbert16.TerminalModels.LaterFrameBasic
/-! # Widening terminal forms to a larger tolerance

A terminal box or annulus valid at a small tolerance is valid at any larger
tolerance with the same data: profile smallness, the error sum, and the
root closeness only improve. The frame fits are unchanged, except for the
root closeness in a box fit. This lets a subdivision built at a fixed small
tolerance serve every larger tolerance.
Source: 09-subdivision.tex:365–401 (root chart fixed before the profile
smallness), 233–254 (annulus error control).
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a}
variable {P : ScalarIdentityPiece A} {η₀ η : ℝ}

/-- A terminal box valid at `η₀` is valid at any larger `η` with the same data. -/
def terminalBoxForm_widen (N : TerminalBoxForm P η₀) (h : η₀ ≤ η) :
    TerminalBoxForm P η :=
  ⟨N.profiles, N.pure_time, N.factor, N.amplitude, N.amplitude_positive, N.clockPower,
    fun x hx j => (N.profile_small x hx j).trans_le h, N.room, N.identity, by
      rcases N.alternative with ⟨c, hc, hbound⟩ | ⟨root, c, hc, hroot, hprof⟩
      · exact Or.inl ⟨c, hc, hbound⟩
      · refine Or.inr ⟨root, c, hc, ?_, hprof⟩
        intro x hx
        obtain ⟨hz, hderiv, hclose, hz0, hderiv0⟩ := hroot x hx
        exact ⟨hz, hderiv, hclose.trans_le h, hz0, hderiv0⟩⟩

/-- A monomial annulus valid at `η₀` is valid at any larger `η` with the same data. -/
def annulusForm_widen (N : AnnulusForm P η₀) (h : η₀ ≤ η) :
    AnnulusForm P η := by
  refine ⟨N.profiles, N.factor, N.amplitude, N.clockPower, N.statePower,
    N.amplitude_nonzero, N.positive_state, N.normalized, N.profile_only, ?_, N.identity⟩
  intro x hx
  obtain ⟨hsmall, hroom, herr⟩ := N.bounds x hx
  exact ⟨fun j => (hsmall j).trans_le h, hroom, herr.trans_le h⟩

/-- A box fit at `η₀` is a box fit at any larger `η` with the same frame. -/
theorem terminalBoxForm_fits_widen {F : TerminalAnalyticFrame}
    (N : TerminalBoxForm P η₀) (hN : N.FitsFrame F) (h : η₀ ≤ η) :
    (terminalBoxForm_widen N h).FitsFrame F := by
  obtain ⟨hprof, hfactor, hclock, hor⟩ := hN
  refine ⟨hprof, hfactor, hclock, ?_⟩
  rcases hor with ⟨center, hcenter⟩ | ⟨root, hroot, hprof⟩
  · refine Or.inl ⟨center, fun x hx => ?_⟩
    obtain ⟨hclose, hbound⟩ := hcenter x hx
    exact ⟨hclose.trans_le h, hbound⟩
  · refine Or.inr ⟨root, ?_, hprof⟩
    intro x hx
    obtain ⟨hz, hderiv, hclose, hroot0⟩ := hroot x hx
    exact ⟨hz, hderiv, hclose.trans_le h, hroot0⟩

/-- A framed piece alternative at `η₀` is one at any larger `η`. -/
theorem framedPieceForm_widen {F : TerminalAnalyticFrame}
    {Q : ScalarIdentityPiece A} {η₀ η : ℝ}
    (h : FramedPieceForm Q F η₀) (hle : η₀ ≤ η) : FramedPieceForm Q F η := by
  rcases h with hzero | ⟨N, hfit, hatlas⟩ | ⟨N, hfit, hatlas, hamp⟩
  · exact Or.inl hzero
  · exact Or.inr (Or.inl ⟨terminalBoxForm_widen N hle,
      terminalBoxForm_fits_widen N hfit hle, hatlas⟩)
  · exact Or.inr (Or.inr ⟨annulusForm_widen N hle, hfit, hatlas, hamp⟩)

#print axioms terminalBoxForm_widen
#print axioms annulusForm_widen
#print axioms terminalBoxForm_fits_widen
#print axioms framedPieceForm_widen

end Hilbert16.TerminalModels
