import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.CutoffLosses
import Hilbert16.CleanRoom.Calculus.MarkEvaluation
import Hilbert16.CleanRoom.Calculus.MemberPoints
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.NodePays
import Hilbert16.CleanRoom.Calculus.NodeServed
import Hilbert16.CleanRoom.Calculus.OldEstimates
import Hilbert16.CleanRoom.Calculus.PointBounds
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.CleanRoom.Calculus.ScheduledOldPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledTransitionParents
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.ServedTransitions
import Hilbert16.CleanRoom.Calculus.SheetMemberEstimates
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBandBounds
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedLabelSets
import Hilbert16.CleanRoom.Calculus.SolvedMemberAsks
import Hilbert16.CleanRoom.Calculus.SolvedMemberBounds
import Hilbert16.CleanRoom.Calculus.SolvedMemberItems
import Hilbert16.CleanRoom.Calculus.SolvedMemberNodes
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
import Hilbert16.CleanRoom.Calculus.SolvedOldDemand
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.PrefixSupport
/-! # What one solved member fixes before its items

A solved member is fixed with its constants: the gain below the closure values of the owning seeds, the constant of the rates, and
the least exponents of the children of the equations at its nodes. Before its items it fixes the old items which pay its joins and its
transitions, the old items which cover its labels and those of its backgrounds, the budgets of the nodes and the further old items they
read. Its old items are these, and its kept items at the old members are those which they ask.
Source: `03-separation.tex:91–147,1107–1115`; `04-calculus.tex:46–77,95–127,280–306,494–537,889–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko} {C' : PacketCore G.Lift F n b}

/-- The constants of one solved member: a gain below the closure values of the owning seeds, a constant of the rates, and exponents at
the nodes of the member, above the gain and at most one, below which the children of the equations at the zero prefix vanish. Its old
core has the logarithms and the background atlases of the context. -/
structure MemberSetting (X : SolvedMembers G old C') (e : Fin v) where
  gain : ℝ
  c₀ : ℝ
  gain0 : 0 < gain
  c0 : 0 < c₀
  low : ∀ sign (j : Fin m), ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g
  logs : (old e).core.logarithm = S.context.logarithm
  backAtlas : ∀ l, (old e).core.backgroundAtlas l = S.context.backgroundAtlas l
  p : MemberNode m → ℝ
  lt : ∀ i, gain < p i
  p1 : ∀ i, p i ≤ 1
  least : ∀ (i : MemberNode m) r, ∀ a ∈ kids (contextSymbols S) (SheetService.memberAtlas (old e).core i.1)
    (SheetService.memberClean (X.clean e) i.1) i.2.1 i.2.2 (.equation r) 0 (max 0 1 + 1), a = 0 ∨ p i ≤ a

namespace MemberSetting

variable {X : SolvedMembers G old C'} {e : Fin v} (M : MemberSetting X e)

/-- The estimates of the member, with its kept old items first. -/
def estimates := exists_sheet_member_estimates_lists X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e)
  X.tag X.direction M.logs M.backAtlas M.gain0 M.c0 M.low

/-- The formal demands shared by the band and window replies. -/
def demands := sheetMemberDemandPlan X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e)
  X.tag X.direction M.logs M.gain0 M.c0 M.low

/-- The old items which pay the joins of the member. -/
def keptJ : Finset (OldItem m q) := M.demands.choose

/-- The old items which pay one transition of the member. -/
def kept : TransitionRequest m → Finset (OldItem m q) := M.demands.choose_spec.choose

def estimatesAt := sheet_member_estimates_at_lists X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e)
  X.tag X.direction M.logs M.backAtlas M.gain0 M.c0 M.low

theorem kept_ceil (t : TransitionRequest m) : M.kept t = M.kept (ceilOf t) := M.demands.choose_spec.choose_spec.1.2 t

theorem kept_prefixes : MemberTransitionPrefixes M.kept := M.demands.choose_spec.choose_spec.1.1

/-- The old items which cover each label of the main atlas, with its growth. -/
def labelItems := exists_transition_label_items (G := G) (old e).core.toPacketAtlas (X.clean e) (X.positive e) M.c0 M.kept_prefixes

/-- The old items which cover each label of one background atlas, with its growth. -/
def backItems (l : Fin m) := exists_label_items (G := G) ((old e).core.backgroundAtlas l) true
  (fun _ => (old e).core.background_positive l) M.c0

def τm : Bool × PacketLabel m → Finset (OldItem m q) := M.labelItems.choose

def τb (l : Fin m) : Bool × PacketLabel m → Finset (OldItem m q) := (M.backItems l).choose

/-- The nodes of all bands of the member, at the isomorphism of the sheets. -/
def nodes (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) := exists_member_nodes (G := G) (old e).core (X.clean e) J M.c0 M.gain0 M.lt M.p1
  M.least

/-- The formal budgets, fixed before the choice of a sheet service. -/
def nodeSource (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) := memberNodeSource (G := G) (old e).core (X.clean e) J M.c0 M.gain0 M.lt M.p1
  M.least

/-- Read the node payments at these formal budgets. -/
def nodesAt (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) := member_nodes_at (G := G) (old e).core (X.clean e) J M.c0 M.gain0 M.lt M.p1
  M.least

/-- The budgets of the nodes. -/
def β (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) : MemberNode m → OldItem m q → ℝ := (M.nodeSource J).choose

/-- The further old items which the nodes read for some old items. -/
def extras (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) : Bool × Fin m → Finset (OldItem m q) → Finset (OldItem m q) := let plan := M.nodeSource J
  memberNodeExtras (S := S) (old e).core (X.clean e) plan.choose_spec.choose plan.choose_spec.choose_spec.choose_spec.choose

open Classical in
/-- The old items fixed for every member: the zero labels of the main source and of the equations. -/
def fixed : Finset (OldItem m q) := insert (.raw .main 0) (Finset.univ.image fun r : Fin q => OldItem.raw (.equation r) 0)

/-- The old items of the member and of each of its items. -/
def oldItems (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) : OldItemsOf m q :=
  memberOldItems X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e) M.keptJ M.kept M.τm M.τb (M.extras J)
    fixed

/-- The kept items of the member at the old members: those which its old items ask, with the symbols at a context member. -/
def memberKept (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) (equation : Fin q → Fin v) (ctx : Fin v)
    (symbolSet : Finset (OldItem m q) → List (Bool × Fin m) → ItemSet m) (free : ∀ T, (symbolSet T []).transitions = [])
    (band : ∀ T (t : TransitionRequest m), ∀ t' ∈ (symbolSet T [(t.sign, t.band)]).transitions, t'.band = t.band) : MemberKept m v :=
  MemberKept.ofOld (contextSymbols S) (old e).core (X.clean e) e equation ctx symbolSet (nodeBudgets (M.β J)) (M.oldItems J) free band

variable {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {Wi : PacketRequest m n k b}

theorem joins_subset (owner : Bool × Fin m) : M.keptJ ∪ M.extras J owner M.keptJ ⊆ (M.oldItems J).all Wi := by
  classical
  intro o ho
  refine mem_all_base X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e)
    (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
  rcases Finset.mem_union.mp ho with fixed | extra
  · exact Finset.mem_union_left _ fixed
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨owner, Finset.mem_univ _, extra⟩)

theorem transition_subset {tr : TransitionRequest m} (htr : tr ∈ Wi.transitions) :
    M.kept tr ∪ M.extras J (tr.sign, tr.band) (M.kept tr) ⊆ (M.oldItems J).all Wi := fun _ ho =>
  mem_all_transition X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e) htr
    (kept_subset_transition X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e) M.kept_ceil tr ho)

theorem main_zero : OldItem.raw .main 0 ∈ (M.oldItems J).all Wi := by
  classical
  exact mem_all_base X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e)
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))

theorem equation_zero (r : Fin q) : OldItem.raw (.equation r) 0 ∈ (M.oldItems J).all Wi := by
  classical
  exact mem_all_base X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e)
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩))))

theorem labels_subset {c Wi : PacketRequest m n k b} (lists : ItemDomainLists m n b) :
    (mainLabelsOf X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e) X.tag X.direction lists
      (c.withItems Wi)).biUnion M.τm ⊆ (M.oldItems J).all Wi :=
  Finset.biUnion_subset.mpr fun _ hy => cover_main X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e)
    (keptJ := M.keptJ) (kept := M.kept) (τm := M.τm) (τb := M.τb) (extras := M.extras J) (fixed := fixed) X.tag X.direction lists hy

theorem back_labels_subset {c Wi : PacketRequest m n k b} (lists : ItemDomainLists m n b) (l : Fin m) :
    (backLabelsOf X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e) X.tag X.direction lists
      (c.withItems Wi)).biUnion (M.τb l) ⊆ (M.oldItems J).all Wi := by
  classical
  refine Finset.biUnion_subset.mpr fun y hy => Finset.Subset.trans ?_ (cover_back X.room X.path (old e).core (X.clean e) (X.positive e)
    (X.inside e) (X.marks e) (keptJ := M.keptJ) (kept := M.kept) (τm := M.τm) (τb := M.τb) (extras := M.extras J) (fixed := fixed)
    X.tag X.direction lists hy)
  exact Finset.subset_biUnion_of_mem (fun l => M.τb l y) (Finset.mem_univ l)

theorem cover {c : PacketRequest m n k b} (lists : ItemDomainLists m n b) {y : Bool × PacketLabel m}
    (hy : y ∈ mainLabelsOf X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e) X.tag X.direction lists
      (c.withItems Wi)) :
    coverItems (contextSymbols S) (old e).core.toPacketAtlas (X.clean e) (X.positive e) y.1 y.2 ⊆ (M.oldItems J).all Wi :=
  (M.labelItems.choose_spec.1 y).1.trans (cover_main X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e)
    X.tag X.direction lists hy)

theorem cover_background {c : PacketRequest m n k b} (lists : ItemDomainLists m n b) (l : Fin m) {y : Bool × PacketLabel m}
    (hy : y ∈ backLabelsOf X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e) X.tag X.direction lists
      (c.withItems Wi)) :
    coverItems (contextSymbols S) ((old e).core.backgroundAtlas l) true (fun _ => (old e).core.background_positive l) y.1 y.2 ⊆
      (M.oldItems J).all Wi := by
  classical
  refine ((M.backItems l).choose_spec.1 y).1.trans (Finset.Subset.trans ?_ (cover_back X.room X.path (old e).core (X.clean e)
    (X.positive e) (X.inside e) (X.marks e) X.tag X.direction lists hy))
  exact Finset.subset_biUnion_of_mem (fun l => M.τb l y) (Finset.mem_univ l)

end MemberSetting

#print axioms MemberSetting.cover_background

end Hilbert16.CleanRoom.Series
