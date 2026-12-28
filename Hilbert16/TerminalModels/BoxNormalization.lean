import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame4
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ActualScalarDefinability
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.TerminalModels.BoxNormalizationBasic
import Hilbert16.TerminalModels.LaterFrameBasic
import Hilbert16.TerminalModels.Pending.FramedPieceFormMono
import Hilbert16.TerminalModels.Pending.NozeroBoxScale
import Hilbert16.TerminalModels.Pending.RescaledBox
import Hilbert16.TerminalModels.Pending.RootBoxScale
import Hilbert16.TerminalModels.TerminalWiden
/-! # Later frames with globally subanalytic amplitudes

A framed terminal box at a tolerance below `boxScaleTolerance` is
renormalized, in the frame `normalizedFrame` fixed by the old frame, so that
its amplitude is globally subanalytic: the factor is divided by its value
(nozero box) or its state slope (simple-root box) at definably chosen realized
points of each parameter fiber. Selected annuli already have definable
amplitudes. Hence every later frame is a later frame with definable
amplitudes, for the same tolerance range.
Source: 09-subdivision.tex:50–67,115–145,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A framed terminal box at a tolerance below `boxScaleTolerance` has a
renormalized form in `normalizedFrame` with a globally subanalytic amplitude.
Source: 09-subdivision.tex:50–67,365–401. -/
theorem exists_definable_box_of_fits {Q : ScalarIdentityPiece A} {η : ℝ}
    {F : TerminalAnalyticFrame} (N : TerminalBoxForm Q η) (hfit : N.FitsFrame F)
    (hη : η ≤ boxScaleTolerance F) :
    ∃ N' : TerminalBoxForm Q η, N'.FitsFrame (normalizedFrame F) ∧
      GloballySubanalyticOn Q.region (fun x => N'.amplitude (fun i => x (Fin.castAdd 2 i))) := by
  have hB := F.analyticBound_positive
  have hm := F.regularMargin_positive
  have hroom := F.room_positive
  obtain ⟨hprof, hfactor, hclock, halt⟩ := hfit
  obtain ⟨r, hr, hdef⟩ : ∃ r : Space a → ℝ,
      (∀ x ∈ Q.region, boxScaleLower F ≤ r (fun i => x (Fin.castAdd 2 i)) ∧
        r (fun i => x (Fin.castAdd 2 i)) ≤ boxScaleUpper F) ∧
      GloballySubanalyticOn Q.region
        (fun x => N.amplitude (fun i => x (Fin.castAdd 2 i)) /
          r (fun i => x (Fin.castAdd 2 i))) := by
    rcases halt with ⟨center, hcenter⟩ | ⟨root, hroot, -⟩
    · obtain ⟨r, hr, hdef⟩ :=
        exists_definable_nozero_scale N hfactor (fun x hx => (hcenter x hx).2)
      refine ⟨r, fun x hx => ⟨?_, ?_⟩, hdef⟩
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (hr x hx).1
      · refine (hr x hx).2.trans ?_
        unfold boxScaleUpper
        exact div_le_div_of_nonneg_right (by norm_num) hm.le
    · obtain ⟨r, hr, hdef⟩ := exists_definable_root_scale N hfactor hη root hroot
      refine ⟨r, fun x hx => ⟨?_, (hr x hx).2⟩, hdef⟩
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans (hr x hx).1
  obtain ⟨N', hN', hamp⟩ := exists_rescaled_box N ⟨hprof, hfactor, hclock, halt⟩
    (boxScaleUpper_pos F) (boxScaleLower_pos F) r hr
  exact ⟨N', hN', globallySubanalyticOn_eqOn hdef (fun x _ => (hamp _).symm)⟩

/-- Every later frame is a later frame whose selected forms have globally
subanalytic amplitudes, in the normalized frame.
Source: 09-subdivision.tex:50–67,115–145,365–401. -/
theorem hasDefinableLaterFrame_of_hasLaterFrame {P : ScalarIdentityPiece A} {ε : ℝ}
    (h : HasLaterFrame P ε) : HasDefinableLaterFrame P ε := by
  obtain ⟨F, hF⟩ := h
  refine ⟨normalizedFrame F, fun η hη hηε => ?_⟩
  have hη'0 : 0 < min η (boxScaleTolerance F) := lt_min hη (boxScaleTolerance_pos F)
  have hle : min η (boxScaleTolerance F) ≤ η := min_le_left _ _
  obtain ⟨D, hD⟩ := hF (min η (boxScaleTolerance F)) hη'0 (hle.trans hηε)
  refine ⟨D, fun k => ?_⟩
  rcases hD k with hzero | ⟨N, hN, hatlas⟩ | ⟨N, hN, hatlas, hamp⟩
  · exact Or.inl hzero
  · obtain ⟨N', hN', hamp'⟩ := exists_definable_box_of_fits N hN (min_le_right _ _)
    exact Or.inr (Or.inl ⟨terminalBoxForm_widen N' hle,
      terminalBoxForm_fits_widen N' hN' hle, hatlas, hamp'⟩)
  · exact DefinableFramedPieceForm.mono (normalizedFrame_coarser F)
      (Or.inr (Or.inr ⟨annulusForm_widen N hle, hN, hatlas, hamp⟩))

end Hilbert16.TerminalModels
