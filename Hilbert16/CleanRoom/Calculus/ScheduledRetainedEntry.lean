import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.MatchingPrefixCuts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedEntry
import Hilbert16.CleanRoom.Calculus.ScheduledRequestTransfer
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolGuard
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolReserve
import Hilbert16.CleanRoom.Calculus.ScheduledZeroReserve
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.Calculus.SolvedMemberChoices
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The retained symbol law at the actual solved request

The implicit construction uses the derivative slots of the unknown
ordinary coordinates. For those slots the demand is the one of the
retained tail at the zero prefix. Its preparation law suffices for
the entire extension of the old list.
Source: `03-separation.tex:132–147,191–205,1207–1255`,
`04-calculus.tex:95–109,141–158,356–402,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OwningSymbols
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {Co : PacketCore Tag F (n + q) (Fin.append b u)} {old : Fin v → FrameAtom Co}
  {C' : PacketCore G.Lift F n b} {X : SolvedMembers G old C'}

local notation "Request" => PacketRequest m (n + q) k (Fin.append b u)

theorem symbolPreparation_of_retained
    (producer : ∀ (j : Fin m) (i : Fin q) (im : Bool) (L Q : Request)
        (left : PrefixTailRequest j 0 L) (right : PrefixTailRequest j 0 Q),
      L.domainUses = [] → Q.domainUses = [] → HeldDemandsKept L Q → HeldEntryPrefixes L Q →
      let T := retainedOwningTail S.context S.contextData j (unknownDerivativeSlot n k i im)
      HeldItemsCovered (withSymbolZeros S.context (T.demand L left)) (T.demand Q right) ∧
        HeldEntryPrefixes (withSymbolZeros S.context (T.demand L left)) (T.demand Q right)) :
    SymbolPreparationKeeps (contextSymbols S) :=
  fun j i im L Q left right => producer j i im L Q (TailRequest.toPrefix left) (TailRequest.toPrefix right)

theorem solvedOldRequest_held
    (M : ∀ e, MemberSetting X e) (equations : Fin q → Fin v) (ctx : Fin v)
    (producer : SymbolPreparationKeeps (contextSymbols S))
    {OldAnswer : Type} {oldWorking : OldAnswer → ListRequest m (n + q) k v (Fin.append b u)}
    {oldOn : OldAnswer → Set (Fin v) → Prop} {central : Bool} {near : Set (ComplexSpace n)}
    (a : RootSolvedAnswerPlanFor X oldWorking oldOn central near
      (KeptItems.ofMembers fun e => (M e).entryKept equations ctx))
    {part : Set (Fin v)} {items : Fin v → PacketRequest m n k b}
    (active : part ⊆ a.part)
    (held : ∀ e ∈ part, HeldItemsCovered (a.working.member e) (items e))
    (prefixes : ∀ e ∈ part, HeldEntryPrefixes (a.working.member e) (items e)) :
    let kept := KeptItems.ofMembers fun e => (M e).entryKept equations ctx
    let members := X.withOperandRoot central
    let lists := solvedLists members kept
    let requested := fun e => closeChildren (members.atom lists e).core (items e)
    ∀ need : Fin v → Request, (∀ x, kept.Holds requested part x (need x)) →
    ∀ x, let previous := (oldWorking a.old).member x
         let next := kept.laterItems (oldWorking a.old) requested part need x
         HeldItemsCovered previous next ∧ HeldEntryPrefixes previous next := by
  intro kept members lists requested need holds x
  exact a.heldRequest (solvedOldRequest_entry M equations ctx producer) active held prefixes holds x

#print axioms symbolPreparation_of_retained
#print axioms solvedOldRequest_held

end Hilbert16.CleanRoom.Series
