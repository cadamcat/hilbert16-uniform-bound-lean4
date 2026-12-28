import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame4
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.TerminalModels.TerminalTolerance
/-! # A larger frame still accepts a fitted box

Adding exponents, raising the argument count and the analytic bound, or
lowering the room and the regular margin keeps every box that already fit.
Source: 09-subdivision.tex:115–145,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem terminalBox_fits_mono {P : ScalarIdentityPiece A} {ε : ℝ}
    {N : TerminalBoxForm P ε} {F G : TerminalAnalyticFrame} (hN : N.FitsFrame F)
    (hclock : F.clockPowers ⊆ G.clockPowers) (hprof : F.profilePowers ⊆ G.profilePowers)
    (hcount : F.profileCountBound ≤ G.profileCountBound)
    (hargs : F.argumentCountBound ≤ G.argumentCountBound)
    (hanalytic : F.analyticBound ≤ G.analyticBound) (hroom : G.room ≤ F.room)
    (hmargin : G.regularMargin ≤ F.regularMargin) : N.FitsFrame G := by
  obtain ⟨hprofiles, hfactor, hclockN, halt⟩ := hN
  refine ⟨?_, ?_, hclock hclockN, ?_⟩
  · exact ⟨hprofiles.1.trans hcount, fun j => hprof (hprofiles.2 j)⟩
  · exact ⟨hfactor.1.trans hargs, hfactor.2.1.trans hanalytic, hroom.trans hfactor.2.2⟩
  · rcases halt with ⟨center, hclose⟩ | ⟨root, hroot, hprofile⟩
    · exact Or.inl ⟨center, fun x hx =>
        ⟨(hclose x hx).1, hmargin.trans (hclose x hx).2⟩⟩
    · refine Or.inr ⟨root, ?_, scalarRootProfileRoom_anti hmargin hprofile⟩
      intro x hx
      rcases hroot x hx with ⟨hzero, hderiv, hgap, hzero0, hderiv0⟩
      exact ⟨hzero, hmargin.trans hderiv, hgap, hzero0, hmargin.trans hderiv0⟩

#print axioms terminalBox_fits_mono

end Hilbert16.TerminalModels
