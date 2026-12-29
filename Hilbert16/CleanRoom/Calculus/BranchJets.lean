import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.GraphGrowth
import Hilbert16.CleanRoom.Calculus.SolvedJets
/-! # Vertical jets of the old backgrounds on the graph of a smooth sheet

Over an explicit family of tests of the new chart take all points of all usable bands, and in each fibre all smooth
sheets whose value and vertical jets follow the Taylor polynomial of the branch. Along such a sheet the backgrounds of
the wide chart are read through one representative at the mark of the path, and their vertical jets follow the Taylor
polynomial of the reference backgrounds, with one bound and one common threshold. When the chart grows on its frame,
its own logarithm grows there with one constant.
Source: `04-calculus.tex:46–77,95–127,663–709,729–786,795–869,927–1004`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

open private scalarTaylor_gap from Hilbert16.CleanRoom.Calculus.BroadTaylorFit
open private jet_abs from Hilbert16.CleanRoom.Calculus.BranchReads

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- The input over the free path of a test along its ordinary test and a sheet is the graph input of the sheet. -/
theorem pathInputAlong_graph {R : PacketRequest m n k b} (T : PacketTest F n b R) (φ : ℂ → ComplexSpace q) (w : ℂ) :
    pathInputAlong T.path (fun z => (Fin.append (T.ordinary.value z) (φ z) : ComplexSpace (n + q))) w =
      ordinaryGraphInput (T.input w) (φ w) := by
  funext l
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;>
      simp only [pathInputAlong, ordinaryGraphInput, PacketTest.input, Fin.append_left, Fin.append_right]
  · simp only [pathInputAlong, ordinaryGraphInput, PacketTest.input, Fin.append_right]

/-- The complex input of a real point of a free path. -/
theorem complexify_freePathInput {P : FreePath F} {x : ℝ → Space (n + q)} {u : ℝ} (late : P.start < u) :
    Blueprint.complexify (freePathInput P x u) =
      Fin.append (fun j => ((x u j : ℝ) : ℂ)) (fun j => Complex.exp (P.freeLog (u : ℂ) j)) := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · simp [Blueprint.complexify, freePathInput]
  · have im0 := P.freeLog_real u late l
    simp only [Blueprint.complexify, freePathInput, Fin.append_right]
    apply Complex.ext
    · simp
    · simp [Complex.exp_im, im0]

end Hilbert16.CleanRoom
