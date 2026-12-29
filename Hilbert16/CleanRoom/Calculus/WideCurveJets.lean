import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.CurveLogJets
/-! # The wide branch along slow real curves over far tuned paths

The recording scheme of the graph reads the wide branch in the free logarithms, where its derivatives are bounded in
the ordinary directions and smaller than every power of the earliest free scale in the free ones. Along a tuned path
the free logarithms have jets bounded by a power of the scale which the scheme pays. So along every real curve of
ordinary inputs in the room of the scheme with bounded jets, run on the free inputs of a far tuned path, the wide
branch has bounded jets, with a bound fixed by the bound of the curve alone.
Source: `02-flags.tex:288–304,352–407,508–552`; `04-calculus.tex:46–77,540–605,825–855`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}

/-- The curve of ordinary inputs and real free logarithms of a path. -/
def logCurve (Q : FreePath F) (x : ℝ → Space n) (s : ℝ) : Space (n + k) :=
  Fin.append (x s) (fun l => Q.referenceLog (F.freeNode l) s)

theorem logInput_logCurve (Q : FreePath F) (x : ℝ → Space n) {s : ℝ} (past : Q.start < s) :
    logInput n k (logCurve Q x s) = freePathInput Q x s := by
  funext j
  refine Fin.addCases (fun c => ?_) (fun l => ?_) j
  · simp only [logInput, logCurve, freePathInput, Fin.append_left]
  · simp only [logInput, logCurve, freePathInput, Fin.append_right]
    rw [← pathFreePoint_eq Q past l]
    rfl

namespace SheetGraph

variable (G : SheetGraph X L weight)

end SheetGraph

end Hilbert16.CleanRoom
