import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OldList
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RawPullback
import Hilbert16.CleanRoom.RawReady
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The common chart of all raw pullbacks by one implicit branch -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Stage

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts

variable {T : Type} {m n k q d s : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem T F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R.problem}
  {G : LiftedImplicitGraph S R branch}
  {Y : Fin (d+1) → RealPacketField T F (n+q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}
  {fs : Fin s → PacketFormula (d+1) (n+q) m k}
  {ok : (evaluateList Y B fs).isSome}

private theorem listed_cast {a z : ℕ} (same : a = z) (C : PacketCore G.Lift F n b)
    (Z : Fin a → PacketCore G.Lift F n b) (listed : JointGrowth.Recorded C Z) :
    JointGrowth.Recorded C (fun i => Z ((finCongr same).symm i)) := by
  subst z
  exact listed

/-- All of the transported raws use the same domain and the same
determination of the actual graph. The old context keeps zero as
a lower bound on both sides. No sign hypothesis on a passenger
is needed. Source: `04-calculus.tex:210–241,1068–1105`. -/
theorem RawLibrary.ready (h : RawLibrary G (oldList Y B fs ok))
    (pos : (Y 0).Positive) : RawReady h.slots := by
  let e := (RawLibrary.index d s).symm
  have slots (i : Fin (d+s+1)) := h.choose_spec.2.2.1 (e i)
  have frame (i : Fin (d+s+1)) := h.choose_spec.2.1 (e i)
  have first : e 0 = 0 := Fin.ext rfl
  have dom (i) : (h.slots i).core.realDomain = (h.slots 0).core.realDomain := (frame i).2.2
  refine ⟨listed_cast (by omega) _ h.cores h.listed,?_,?_,dom⟩
  · have old : (oldList Y B fs ok (e 0)).Positive := evaluatedList_context_positive pos _
    intro sign
    exact ((slots 0).leading sign 0 (old sign)).1
  · intro i
    have eq : (h.slots i).core.backgroundAtlas = (h.slots 0).core.backgroundAtlas :=
      (frame i).1
    refine ⟨eq,?_,(frame i).2.1,(slots i).lift.trans (slots 0).lift.symm,
      (dom i).subset,fun r => ⟨r,r.refines_refl,fun t => ?_⟩⟩
    · funext sign j l
      rw [(h.slots i).core.background_raw_identity,(h.slots 0).core.background_raw_identity,eq]
    · exact Eventually.of_forall fun a => (dom i).symm.subset (t.point_admissible a)

#print axioms RawLibrary.ready

end Hilbert16.CleanRoom.Stage
