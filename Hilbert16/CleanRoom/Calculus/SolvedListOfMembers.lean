import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.CalculatedArrays
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedFrameAnswers
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RawGraph
/-! # The solved list from its members

The solved members of an old list, with the estimates of their served requests and the columns of the old answers, give
the answered requests of their list over a served chart of the solved frame (`exists_solvedAnswers`). Read over the
first listed member, whose frame is the solved frame, these answers are the answered clause of the law of the finite list
of the members. The other clauses are the service of the solved chart with rooms below one ceiling of the angles, the
marks and the readings of the members at the marks, one coherence order and their trees pruned at their zero prefixes;
with a regime of the first member and its cofinal room the members form a solved list, which has the law of a list. The service of the solved
chart is where the lead of the old laws enters: the old angular estimates are read on served families near their starts.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,210–241,663–673,795–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}

variable {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} (A₀ : ListAnswers (V.restrict frameCut) old g)
  {G : LiftedImplicitGraph S R B} {C' : PacketCore G.Lift F n b} (X : SolvedMembers G old C') (V' : ServedChart C')
  (branch : Space (n + k) → Space q)

/-- The first listed member has the frame of the solved members when its real room lies in theirs. -/
theorem SolvedMembers.sameFrame [NeZero v] (lists : Fin v → ItemDomainLists m n b)
    (domain : (X.atom lists 0).core.realDomain ⊆ C'.realDomain) : SameFrame C' (X.atom lists 0).core :=
  ⟨(X.atom lists 0).backgroundAtlas_frame.symm, (X.atom lists 0).background_frame.symm,
    (X.atom lists 0).logarithm_frame.symm, (X.atom lists 0).realLift_frame.symm,
    (X.atom lists 0).freeDomain_frame.symm, domain⟩

/-- The solved list of an old list from its solved members. The answered requests come from the estimates of the
members and the columns of the old answers. The service of the solved chart, where the lead of the old laws enters, and
the rooms of the solved chart below one ceiling of the angles are premises; so are, for the listed members, their marks,
their readings at the marks, one coherence order, their trees pruned at their zero prefixes, the regime of the first
member, its cofinal room and the inclusion of its real room in the solved frame.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,210–241,663–673,795–1105`. -/
theorem SolvedMembers.solvedList [NeZero v] {near : Set (ComplexSpace n)} (opened : IsOpen near)
    (contains : (fun j => (b j : ℂ)) ∈ near) {g' : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}
    (estimates : SolvedEstimates A₀ X V' branch near g' kept) (columns : SolvedColumns A₀ V' branch)
    (shape : ∀ e P Q, P.SameGrowthShape Q → g' e P = g' e Q)
    {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
    (slots : ∀ e, PulledSlot G (raw e) (X.core e))
    (arrays : ∀ e, (raw e).Positive → CalculatedScalar G (raw e) (X.core e))
    (backgrounds : CalculatedBackgrounds G (X.core 0))
    (service : RoomService V' near) (one : OneCeilingRooms V' near) (order : ℕ)
    (background_marks : ∀ l, TerminalMarksFree (C'.backgroundAtlas l))
    (domain : ∀ lists : Fin v → ItemDomainLists m n b, (X.atom lists 0).core.realDomain ⊆ C'.realDomain)
    (marks : ∀ (lists : Fin v → ItemDomainLists m n b) e, TerminalMarksFree (X.atom lists e).core.toPacketAtlas)
    (reads : ∀ lists : Fin v → ItemDomainLists m n b,
      ReadsAtMarks ((X.sameFrame lists (domain lists)).chart V').carrier V'.mark (X.atom lists 0).core ∧
        ∀ e, ReadsAtMarks ((X.sameFrame lists (domain lists)).chart V').carrier V'.mark (X.atom lists e).core)
    (coherent : ∀ (lists : Fin v → ItemDomainLists m n b) e,
      ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (X.atom lists e).core R,
        PacketCoherence (X.atom lists e).core order plan)
    (pruned : ∀ (lists : Fin v → ItemDomainLists m n b) e, ZeroPrefixPruned (X.atom lists e).core)
    (regime : ∀ lists : Fin v → ItemDomainLists m n b, Nonempty (PacketRegimeWitness (X.atom lists 0).core))
    (cofinal : ∀ lists : Fin v → ItemDomainLists m n b, RoomCofinal S.context (X.atom lists 0).core) :
    Nonempty (SolvedList G raw) := by
  obtain ⟨lists, ⟨answers⟩⟩ := exists_solvedAnswers A₀ X V' branch opened contains estimates columns
  let h := X.sameFrame lists (domain lists)
  have same (e : Fin v) : (X.atom lists e).core.realDomain = (X.atom lists 0).core.realDomain := rfl
  exact ⟨{
    core := fun e => (X.atom lists e).core
    slots := fun e => listedCore_slot (slots e) X.tag X.direction (lists e)
    atlas := fun e => (X.atom lists e).backgroundAtlas_frame.trans (X.atom lists 0).backgroundAtlas_frame.symm
    background := fun e => (X.atom lists e).background_frame.trans (X.atom lists 0).background_frame.symm
    logarithm := fun e => (X.atom lists e).logarithm_frame.trans (X.atom lists 0).logarithm_frame.symm
    domain := same
    free := fun e => (X.atom lists e).freeDomain_frame.trans (X.atom lists 0).freeDomain_frame.symm
    regime := regime lists
    arrays := fun e positive => listedCore_calculated (arrays e positive) X.tag X.direction (lists e)
    backgrounds := listedCore_backgrounds backgrounds X.tag X.direction (lists 0)
    chart := h.chart V'
    near := near
    order := order
    law :=
      { service := ⟨service.neighbourhood, service.slow, service.rooms⟩
        background_marks := fun l => by
          rw [← h.backgroundAtlas]
          exact background_marks l
        marks := marks lists
        reads := reads lists
        coherent := coherent lists
        answered := ⟨g', shape, ⟨h.listAnswers answers⟩⟩
        inside := fun e => (same e).subset
        zero_pruned := pruned lists }
    one := one
    cofinal := cofinal lists }⟩

#print axioms SolvedMembers.sameFrame
#print axioms SolvedMembers.solvedList

end Hilbert16.CleanRoom.Series
