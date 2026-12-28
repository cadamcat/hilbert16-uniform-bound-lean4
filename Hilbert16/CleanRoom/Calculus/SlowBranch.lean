import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BranchRayJets
import Hilbert16.CleanRoom.Calculus.GraphFrameTrials
import Hilbert16.CleanRoom.Calculus.JetStrips
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # Inputs of the old chart at a real branch over a free path

The input of the old chart at a real branch over a free path is the free input of the composite reference, and it is
smooth where the real source path of a test is analytic.
Source: `04-calculus.tex:46–77,663–694,795–855,943–967`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag T₀ Lift : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- The input of the old chart at a real branch over a free path. -/
theorem freePathInput_graph (Q : FreePath F) (x : ℝ → Space n) (branch : Space (n + k) → Space q) (t : ℝ) :
    freePathInput Q (fun s => Fin.append (x s) (branch (freePathInput Q x s))) t =
      realOrdinaryGraphInput (freePathInput Q x t) (branch (freePathInput Q x t)) := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) l <;>
      simp only [freePathInput, realOrdinaryGraphInput, packetOrdinaryInput, Fin.append_left, Fin.append_right]
  · simp only [freePathInput, realOrdinaryGraphInput, packetFreeInput, Fin.append_right]

/-- The real input over a free path is as smooth as its ordinary part after the cut of a test. -/
theorem freePathInput_contDiffAt {n₁ p : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁}
    (T : PacketTest F n₁ b₁ R₁) (band : Fin m) (first : band.val = 0) {t : ℝ}
    (past : T.workingAnchor - R₁.backstep < t) {x : ℝ → Space p} {r : ℕ} (smooth : ContDiffAt ℝ r x t) :
    ContDiffAt ℝ r (freePathInput T.path x) t := by
  have path := realTestPath_analyticAt_backstep T band first past
  refine contDiffAt_pi.mpr fun j => ?_
  refine Fin.addCases (fun e => ?_) (fun e => ?_) j
  · simpa only [freePathInput, Fin.append_left] using (contDiffAt_pi.mp smooth) e
  · have read := (analyticAt_pi_iff.mp path) (Fin.natAdd n₁ e)
    have analytic : AnalyticAt ℝ (fun s : ℝ => (Complex.exp (T.path.freeLog s e)).re) t := by
      simpa only [packetRealSourcePath, Fin.append_right] using read
    simpa only [freePathInput, Fin.append_right] using analytic.contDiffAt

#print axioms freePathInput_graph

end Hilbert16.CleanRoom
