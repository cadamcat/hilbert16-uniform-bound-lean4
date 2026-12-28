import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.ScheduledOldPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledTransitionParents
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedGrowthShapes
import Hilbert16.CleanRoom.Calculus.SolvedLabelSets
import Hilbert16.CleanRoom.Calculus.SolvedMemberChoices
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # The orders for growth of solved labels

Each finite set of main and background labels asks for a finite set of
old raw functions and a finite order of their derivatives. The order
is fixed by the growth shape, before any family. The shared preparation
of a working request uses an order sufficient for all smaller shapes.
Source: `03-separation.tex:91–112`; `04-calculus.tex:95–109,288–304`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {old : Fin v → FrameAtom Ko}
  {C' : PacketCore G.Lift F n b} {X : SolvedMembers G old C'} {e : Fin v}

namespace MemberSetting

variable (M : MemberSetting X e)

/-- The labels of the main atlas for a growth request. -/
def growthMainLabels (X : SolvedMembers G old C') (e : Fin v) (Q : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  mainLabelsOf X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e)
    X.tag X.direction ItemDomainLists.empty Q

/-- The labels of the background atlases for a growth request. -/
def growthBackLabels (X : SolvedMembers G old C') (e : Fin v) (Q : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  backLabelsOf X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e)
    X.tag X.direction ItemDomainLists.empty Q

/-- One order serves both the main and all background labels. -/
def growthOrder (Q : PacketRequest m n k b) : ℕ :=
  max ((M.labelItems.choose_spec.2 (growthMainLabels X e Q) (Q.derivatives.sup List.length)).choose)
    (Finset.univ.sup fun l => ((M.backItems l).choose_spec.2 (growthBackLabels X e Q) (Q.derivatives.sup List.length)).choose)

theorem growthOrder_main (Q : PacketRequest m n k b) :
    LabelsGrow (old e).core.toPacketAtlas (X.clean e) (X.positive e) G M.c₀
      (growthMainLabels X e Q) ((growthMainLabels X e Q).biUnion M.τm) (Q.derivatives.sup List.length) (M.growthOrder Q) :=
  ((M.labelItems.choose_spec.2 _ _).choose_spec).mono Finset.Subset.rfl (le_max_left _ _)

theorem growthOrder_background (Q : PacketRequest m n k b) (l : Fin m) :
    LabelsGrow ((old e).core.backgroundAtlas l) true (fun _ => (old e).core.background_positive l)
      G M.c₀ (growthBackLabels X e Q) ((growthBackLabels X e Q).biUnion (M.τb l))
      (Q.derivatives.sup List.length) (M.growthOrder Q) :=
  (((M.backItems l).choose_spec.2 _ _).choose_spec).mono Finset.Subset.rfl
    ((Finset.le_sup (f := fun l => ((M.backItems l).choose_spec.2 (growthBackLabels X e Q)
      (Q.derivatives.sup List.length)).choose) (Finset.mem_univ l)).trans (le_max_right _ _))

theorem exists_growthOrder_below (W : PacketRequest m n k b) :
    ∃ B, ∀ Q, DemandsIn Q W → M.growthOrder (growthItems Q).shapeRep ≤ B :=
  exists_growthOrder_bound W M.growthOrder

end MemberSetting

#print axioms MemberSetting.growthOrder_main
#print axioms MemberSetting.growthOrder_background
#print axioms MemberSetting.exists_growthOrder_below

end Hilbert16.CleanRoom.Series
