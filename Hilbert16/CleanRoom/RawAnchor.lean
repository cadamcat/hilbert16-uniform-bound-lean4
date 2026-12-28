import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RawPullback
import Hilbert16.CleanRoom.RawReadyGraph
import Hilbert16.CleanRoom.RegimeGraph
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.PacketReferenceTargets
/-! # The retained anchors of each simultaneous raw pullback -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Stage.RawLibrary

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts

variable {T : Type} {m n k q d s : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem T F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R.problem}
  {G : LiftedImplicitGraph S R branch}
  {old : Fin (d+1+s) → RealPacketField T F (n+q) (Fin.append b u)}
  (h : RawLibrary G old) (W : PacketRegimeWitness S.context)

/-- The graph and the raw list can depend on the request. For
this list, every slot contains the projected old anchors on
a tail. Source: `04-calculus.tex:943–953,998–1004,1068–1087`. -/
theorem domain_tail (i : Fin (d+s+1)) :
    ∀ᶠ a in atTop, eraseGraphState (W.point a) ∈ (h.slots i).core.realDomain := by
  let j := (index d s).symm i
  obtain ⟨O, _, targets⟩ :=
    (h.choose_spec.2.2.1 j).cofinal (PacketRequest.nonempty m (n+q) k _).some
  exact packetRegime_eventually_of_targets W O
    (fun x => eraseGraphState x ∈ (h.slots i).core.realDomain) targets

theorem selected_regime :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ RegimeAt (h.slots 0).core
      (fun a => eraseGraphState (W.point (sub a))) := by
  refine regimeAt_of_free_tail W (h.slots 0).core (fun a => eraseGraphState (W.point a))
    (h.domain_tail W 0) ?_ ?_
  · apply tendsto_pi_nhds.mpr
    intro i
    simpa only [eraseGraphState,Fin.append_left] using
      tendsto_pi_nhds.mp W.ordinary_converges (Fin.castAdd q i)
  · intro a i
    exact Fin.append_right _ _ _

#print axioms domain_tail
#print axioms selected_regime

end Hilbert16.CleanRoom.Stage.RawLibrary
