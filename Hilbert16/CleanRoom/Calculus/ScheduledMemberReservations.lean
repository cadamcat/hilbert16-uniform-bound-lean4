import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.ScheduledEarlierFactors
import Hilbert16.CleanRoom.Calculus.ScheduledFactorCoverage
import Hilbert16.CleanRoom.Calculus.ScheduledMemberEntry
import Hilbert16.CleanRoom.Calculus.ScheduledMemberPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledOldPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledProjectedParents
import Hilbert16.CleanRoom.Calculus.ScheduledReservationUnion
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolPayment
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolReserve
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolSets
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedListConstants
import Hilbert16.CleanRoom.Calculus.SolvedMemberAsks
import Hilbert16.CleanRoom.Calculus.SolvedMemberChoices
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
import Hilbert16.CleanRoom.Calculus.SolvedOldDemand
import Hilbert16.CleanRoom.Calculus.SolvedTailRequests
import Hilbert16.CleanRoom.Calculus.TerminalBounds
/-! # The prepared old requests of the implicit solution

The original member estimates still use the same demanded words,
orders and transitions. For each listed label the old context also
reserves the finite parent demands of its symbols. Their projections
suffice for any fresh request at a later band.
Source: `03-separation.tex:132–147,191–205,1207–1255`,
`04-calculus.tex:95–109,356–402,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {Co : PacketCore Tag F (n + q) (Fin.append b u)} {old : Fin v → FrameAtom Co}
  {C' : PacketCore G.Lift F n b} {X : SolvedMembers G old C'} {e x : Fin v}

namespace MemberSetting

variable (M : MemberSetting X e) (equations : Fin q → Fin v) (ctx : Fin v)
  {N : ℕ} {c : Space N} {W : PacketRequest m n k b} {Q : PacketRequest m N k c} {r : ℕ}

local notation "terms" => M.oldItems (limitJacobian P)
local notation "original" => M.solvedKept equations ctx

def parentReserve (y : Bool × PacketLabel m) : ItemSet m :=
  symbolParentSet (contextSymbols S) (old e).core (X.clean e) ((terms).base ∪ (terms).label y) y.2.1.val

def reservedKept : MemberKept m v :=
  (original).reserveContext ctx (symbolRootSet (contextSymbols S) (old e).core (X.clean e)) M.parentReserve

theorem reservedHolds (h : (original).Holds W x Q) : (M.reservedKept equations ctx).Holds W x Q :=
  h.reserveContext _ _ _

theorem reservedEntry (keeps : SymbolKeepsEntry (contextSymbols S))
    (pos : 0 < r) (paid : (M.reservedKept equations ctx).ReservedAt x W Q) :
    (M.reservedKept equations ctx).AtEntry x W Q r := by
  have full : ((original).reserveContext ctx (symbolRootSet (contextSymbols S) (old e).core (X.clean e)) M.parentReserve).ReservedAt x W Q := paid
  have fixed (same : x = ctx) : (symbolRootSet (contextSymbols S) (old e).core (X.clean e)).In Q :=
    ItemSet.In.reservation (I := (original).base x) (x := x) (ctx := ctx) full.base same rfl rfl
  have ancestor (same : x = ctx) (z) (mem : z ∈ W.labels) (eq : z.2.1.val = r) :
      (symbolParentSet (contextSymbols S) (old e).core (X.clean e) ((terms).base ∪ (terms).label z) r).In Q := by
    rw [← eq]
    exact ItemSet.In.reservation (I := (original).label x z) (J := M.parentReserve z)
      (x := x) (ctx := ctx) (full.label z mem) same rfl rfl
  refine MemberKept.AtEntry.reserveContext (K := original) ?_ ?_
  · refine MemberKept.atEntry_of_projections (symbols := contextSymbols S) (C := (old e).core)
      (clean := X.clean e) (e := e) (equation := equations) (ctx := ctx)
      (symbolSet := M.paidSymbolSet (limitJacobian P)) (β := nodeBudgets (M.β (limitJacobian P)))
      (O := terms) (free := M.paidSymbolSet_free _) (band := M.paidSymbolSet_band _)
      full.original (M.announcesPrefixes _) (fun _ => rfl) ?_
    intro small same z mem eq T projects bands later
    exact tailSymbolSet_payment keeps (fixed same) (ancestor same z mem eq) pos small projects later _
  · intro same y deeper earlier
    obtain ⟨z, mem, eq, ext⟩ := earlier
    have projects := (M.announcesPrefixes (limitJacobian P)).of_label ext
    rw [eq] at projects
    exact symbolParentSet_payment keeps (fixed same) (ancestor same z mem eq) pos
      (deeper.trans_le (Nat.le_of_lt_succ y.2.1.isLt)) projects deeper

#print axioms reservedHolds
#print axioms reservedEntry

end MemberSetting

end Hilbert16.CleanRoom.Series
