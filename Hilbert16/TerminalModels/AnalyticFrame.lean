import Hilbert16.Blueprint.Subdivision.Covers.Regular
import Hilbert16.Blueprint.Subdivision.Covers.Regular2
import Hilbert16.Blueprint.Subdivision.Covers.Regular3
import Hilbert16.Blueprint.Subdivision.Covers.ResonanceSubdivision
import Hilbert16.Blueprint.Subdivision.Covers.RootStateRoom
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCoverRefinement
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FramedScalarCover
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.TerminalModels.BoxDataChoice
import Hilbert16.TerminalModels.BoxNormalization
import Hilbert16.TerminalModels.CommonCoarserFrame
import Hilbert16.TerminalModels.LaterFrameAnnulus
import Hilbert16.TerminalModels.LaterFrameBasic
import Hilbert16.TerminalModels.LaterFrameNozero
import Hilbert16.TerminalModels.LaterFrameRootAssembly
import Hilbert16.TerminalModels.LaterFrameRootCore
import Hilbert16.TerminalModels.Pending.FramedCoverAssembly
import Hilbert16.TerminalModels.Pending.FramedPieceFormMono
import Hilbert16.TerminalModels.TerminalTolerance
/-! # The terminal analytic frame

The one-redo preparation fixes the resonant rate margin. Each prepared piece
then has its own analytic frame before every later tolerance: constant-state
pieces trivially, nozero and simple-root boxes through contact bins, and
annuli through their generator cuts. Finitely many frames have a common
coarser frame. For a tolerance `η ≤ ε`, the framed piece subdivisions at
`min η ε'` assemble into a refinement of the original cover. Every selected
box and annulus keeps a globally subanalytic amplitude on its piece.
Source: 09-subdivision.tex:115–145,365–401,597–650,746–795.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Refinements of scalar covers compose. -/
def refinementTrans {S T U : ScalarCover A} (f : ScalarCoverRefinement S T)
    (g : ScalarCoverRefinement T U) : ScalarCoverRefinement S U where
  parent j := f.parent (g.parent j)
  subset j := (g.subset j).trans (f.subset _)
  old_boundary := f.old_boundary.trans g.old_boundary

/-- After the one-redo preparation every piece has a later frame: its
selected annulus carries the redo's rate margin and rate relations, and its
other pieces are constant-state pieces or regular terminal boxes.
Source: 09-subdivision.tex:365–401,597–650,749–757. -/
theorem resonance_piece_later_frame {S : ScalarCover A} {ε : ℝ} (hε : 0 < ε)
    (R : ResonanceSubdivision S ε) (hR : R.Regular) (j : Fin R.cover.count) :
    HasLaterFrame (R.cover.piece j) ε := by
  cases hN : R.annulus j with
  | some N =>
    obtain ⟨hN_reg, hatlas, hrate⟩ := hR.2.2 j N hN
    exact annulus_later_frame hε hR.1 N hN_reg hatlas R.rateMargin_positive
      (R.no_second_resonance j N hN) hrate
  | none =>
    rcases hR.2.1 j hN with ⟨hzero, hatlas⟩ | ⟨B, hB, hatlas⟩
    · exact zero_piece_later_frame ε hzero hatlas
    · obtain ⟨hord, hcoef, hB⟩ := hB
      rcases hB with ⟨c, hc, hbound⟩ | ⟨root, c, hc, hroot, hroom, hstate, hzero⟩
      · exact nozero_box_later_frame hε B hatlas hc hbound
      · have hRB : RootBounds B root c := hroot
        exact root_box_later_frame_of_state_room hε B hatlas root hc hRB hroom hstate
          hord hcoef hzero

/-- The same later frames, with globally subanalytic amplitudes for every
selected box and annulus. Selected annuli keep the definable amplitude of the
regular annulus; selected boxes are renormalized by their factor size at
definably chosen realized points.
Source: 09-subdivision.tex:50–67,365–401,597–650,749–757. -/
theorem resonance_piece_definable_later_frame {S : ScalarCover A} {ε : ℝ} (hε : 0 < ε)
    (R : ResonanceSubdivision S ε) (hR : R.Regular) (j : Fin R.cover.count) :
    HasDefinableLaterFrame (R.cover.piece j) ε :=
  hasDefinableLaterFrame_of_hasLaterFrame (resonance_piece_later_frame hε R hR j)

end Hilbert16.TerminalModels

namespace Hilbert16.Blueprint.Packages

open Hilbert16.TerminalModels Hilbert16.ScalarSubdivision

/-- Contact refinements and state boxes retain finite exponent lists and
uniform larger analytic room before any final profile smallness is requested.
The one-redo preparation fixes nonzero resonance rate margins at this stage.
Source: 09-subdivision.tex:115–145,365–401,597–650,746–795. -/
theorem terminal_analytic_frame_proof {d a : ℕ} {A : PolynomialFieldFamily d a}
    {S : ScalarCover A} (ε : ℝ) (hε : 0 < ε)
    (R : ResonanceSubdivision S ε) (hR : R.Regular) :
    ∃ F : TerminalAnalyticFrame, ∀ η : ℝ, 0 < η → η ≤ ε →
      ∃ S' : ScalarCover A, Nonempty (ScalarCoverRefinement S S') ∧
        Nonempty (FramedScalarCover S' F η) := by
  classical
  choose G hG using fun j => resonance_piece_definable_later_frame hε R hR j
  obtain ⟨F, hF⟩ := exists_common_coarser_frame G
  refine ⟨F, fun η hη hηε => ?_⟩
  choose D hD using fun j => hG j η hη hηε
  refine ⟨assembledCover R.cover D,
    ⟨refinementTrans R.refinement (assembledRefinement R.cover D)⟩, ?_⟩
  exact framed_cover_of_piece_forms R.cover F η D
    (fun j k => (hD j k).mono (hF j))

#print axioms terminal_analytic_frame_proof

end Hilbert16.Blueprint.Packages
