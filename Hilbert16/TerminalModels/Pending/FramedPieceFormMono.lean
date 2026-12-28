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
/-! # Framed alternatives under a coarser frame -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint

/- Proof sketch. Split the three alternatives of `FramedPieceForm`. The zero
alternative is unchanged. For a box, unfold `TerminalBoxForm.FitsFrame` and
argue exactly as `terminalBox_fits_mono` (TerminalFrameMono.lean), using the
fields of `FrameCoarser`. For an annulus, unfold `AnnulusForm.FitsFrame`:
counts and exponent lists by inclusion, `analyticBound` and `room` by `le_trans`,
the rate clause by `hFG.rate.trans`. -/
private theorem scalarRootProfileRoom_anti {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {profiles : ScalarProfiles a}
    {factor : ScalarFactor a profiles.count}
    {root : Space a → Space profiles.count → ℝ} {c c' : ℝ}
    (hle : c' ≤ c) (hprofile : ScalarRootProfileRoom P profiles factor root c) :
    ScalarRootProfileRoom P profiles factor root c' := by
  rcases hprofile with ⟨radius, hradius, hroom⟩
  refine ⟨radius, hradius, ?_⟩
  intro x hx
  have h := hroom x hx
  dsimp only at h ⊢
  intro Y hY
  have h' := h Y hY
  exact ⟨h'.1, hle.trans h'.2⟩

private theorem terminalBox_fits_coarser {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ}
    {N : TerminalBoxForm P ε} {F G : TerminalAnalyticFrame} (hFG : FrameCoarser F G)
    (hN : N.FitsFrame F) : N.FitsFrame G := by
  obtain ⟨hprofiles, hfactor, hclockN, halt⟩ := hN
  refine ⟨?_, ?_, hFG.clock hclockN, ?_⟩
  · exact ⟨hprofiles.1.trans hFG.count, fun j => hFG.profile (hprofiles.2 j)⟩
  · exact ⟨hfactor.1.trans hFG.arguments, hfactor.2.1.trans hFG.analytic, hFG.room.trans hfactor.2.2⟩
  · rcases halt with ⟨center, hclose⟩ | ⟨root, hroot, hprofile⟩
    · exact Or.inl ⟨center, fun x hx =>
        ⟨(hclose x hx).1, hFG.regular.trans (hclose x hx).2⟩⟩
    · refine Or.inr ⟨root, ?_, scalarRootProfileRoom_anti hFG.regular hprofile⟩
      intro x hx
      rcases hroot x hx with ⟨hzero, hderiv, hgap, hzero0, hderiv0⟩
      exact ⟨hzero, hFG.regular.trans hderiv, hgap, hzero0, hFG.regular.trans hderiv0⟩

private theorem annulus_fits_coarser {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ}
    {N : AnnulusForm P ε} {F G : TerminalAnalyticFrame} (hFG : FrameCoarser F G)
    (hN : N.FitsFrame F) : N.FitsFrame G := by
  obtain ⟨hprofiles, hfactor, hclockN, hstateN, hrateN⟩ := hN
  refine ⟨?_, ?_, hFG.clock hclockN, hFG.state hstateN, ?_⟩
  · exact ⟨hprofiles.1.trans hFG.count, fun j => hFG.profile (hprofiles.2 j)⟩
  · exact ⟨hfactor.1.trans hFG.arguments, hfactor.2.1.trans hFG.analytic, hFG.room.trans hfactor.2.2⟩
  · intro hs ht x hx j hj
    exact hFG.rate.trans (hrateN hs ht x hx j hj)

theorem FramedPieceForm.mono {d a : ℕ} {A : PolynomialFieldFamily d a}
    {Q : ScalarIdentityPiece A} {F G : TerminalAnalyticFrame} {η : ℝ}
    (hFG : FrameCoarser F G) (h : FramedPieceForm Q F η) :
    FramedPieceForm Q G η := by
  rcases h with hzero | ⟨N, hN, hatlas⟩ | ⟨N, hN, hatlas, hamp⟩
  · exact Or.inl hzero
  · exact Or.inr (Or.inl ⟨N, terminalBox_fits_coarser hFG hN, hatlas⟩)
  · exact Or.inr (Or.inr ⟨N, annulus_fits_coarser hFG hN, hatlas, hamp⟩)

theorem DefinableFramedPieceForm.mono {d a : ℕ} {A : PolynomialFieldFamily d a}
    {Q : ScalarIdentityPiece A} {F G : TerminalAnalyticFrame} {η : ℝ}
    (hFG : FrameCoarser F G) (h : DefinableFramedPieceForm Q F η) :
    DefinableFramedPieceForm Q G η := by
  rcases h with hzero | ⟨N, hN, hatlas, hamp⟩ | ⟨N, hN, hatlas, hamp⟩
  · exact Or.inl hzero
  · exact Or.inr (Or.inl ⟨N, terminalBox_fits_coarser hFG hN, hatlas, hamp⟩)
  · exact Or.inr (Or.inr ⟨N, annulus_fits_coarser hFG hN, hatlas, hamp⟩)

end Hilbert16.TerminalModels
