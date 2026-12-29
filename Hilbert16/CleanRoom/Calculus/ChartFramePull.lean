import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.CleanRoom.Calculus.OrdinaryImage
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
/-! # The frame of a chart along a change of its ordinary coordinates

A real affine change of the ordinary coordinates carries the trials of the new chart to trials of the
old one, over the same free paths. The old chart serves its frame there, and the same paths, rooms and
determinations serve the new chart, with its own ordinary tests.
Source: `04-calculus.tex:46–77,95–127,223–241,663–694,1089–1137`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n l k : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l} {ι : Type}

namespace OrdinaryImage

variable (M : OrdinaryImage b c)

/-- The change of the real independent coordinates. -/
def input (k : ℕ) (x : Space (l + k)) : Space (n + k) :=
  Fin.append (M.real fun j => x (Fin.castAdd k j)) fun j => x (Fin.natAdd l j)

theorem input_freePath (P : FreePath F) (x : ℝ → Space l) (t : ℝ) :
    M.input k (freePathInput P x t) = freePathInput P (fun t => M.real (x t)) t := by
  simp only [input, freePathInput, Fin.append_left, Fin.append_right]

end OrdinaryImage

namespace FramePull

variable {M : OrdinaryImage b c} {K : PacketCore Tag F n b} {Z : PacketCore Tag F l c}

end FramePull

namespace OrdinaryImage

variable (M : OrdinaryImage b c)

end OrdinaryImage

end Hilbert16.CleanRoom
