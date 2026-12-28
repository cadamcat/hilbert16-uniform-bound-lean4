import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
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
import Hilbert16.CleanRoom.Calculus.MatchingPrefixCuts
import Hilbert16.CleanRoom.Calculus.ScheduledCloseChildren
import Hilbert16.CleanRoom.Calculus.ScheduledListReservations
import Hilbert16.CleanRoom.Calculus.ScheduledRequestTransfer
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolGuard
import Hilbert16.CleanRoom.Calculus.ScheduledZeroReserve
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.Calculus.SolvedMemberChoices
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
/-! # The prepared requests of the old list at the implicit step

At every held join preserve both the earlier coverage and the
signed entering prefixes, including the zero prefixes of background
children. The demand on each old occurrence is the actual union
of the estimates, the finite reservations and the preceding items.
Source: `03-separation.tex:132–147,191–205,1207–1255`,
`04-calculus.tex:95–109,141–158,280–304,356–402,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {Co : PacketCore Tag F (n + q) (Fin.append b u)} {old : Fin v → FrameAtom Co}
  {C' : PacketCore G.Lift F n b} {X : SolvedMembers G old C'}
  {O : ListRequest m (n + q) k v (Fin.append b u)} {W : ListRequest m n k v b}
  {items : Fin v → PacketRequest m n k b} {part : Set (Fin v)}
  {kept : KeptItems m v} {need : Fin v → PacketRequest m (n + q) k (Fin.append b u)}

theorem KeptItems.PreservesEntry.closedDemand {T : Type} {Y : Fin v → PacketCore T F n b}
    (preserve : kept.PreservesEntry k b) (joins : O.controls.retainedJoins = W.controls.retainedJoins)
    (before : ∀ x I, kept.Asked W.items part x I → I.In (O.items x))
    (closed : ∀ e ∈ part, ClosedItems (Y e) (W.items e))
    (held : ∀ e ∈ part, HeldItemsCovered (W.member e) (items e))
    (prefixes : ∀ e ∈ part, HeldEntryPrefixes (W.member e) (items e))
    (holds : ∀ x, kept.Holds (fun e => closeChildren (Y e) (items e)) part x (need x)) (x : Fin v) :
    let next := kept.laterItems O (fun e => closeChildren (Y e) (items e)) part need x
    HeldItemsCovered (O.member x) next ∧ HeldEntryPrefixes (O.member x) next := by
  have pay (e) (he : e ∈ part) := entry_closeChildren (C := Y e) (R := W.member e)
    ⟨(closed e he).main, (closed e he).background⟩ (held e he) (prefixes e he)
  exact preserve.oldDemand joins before (fun e he => (pay e he).1) (fun e he => (pay e he).2) holds x

theorem solvedOldRequest_entry
    (M : ∀ e, MemberSetting X e) (equations : Fin q → Fin v) (ctx : Fin v)
    (producer : SymbolPreparationKeeps (contextSymbols S)) :
    let family := KeptItems.ofMembers fun e => (M e).entryKept equations ctx
    family.PreservesEntry k b :=
  KeptItems.preservesEntry_of_members M equations ctx producer.entry

theorem RootSolvedAnswerPlanFor.heldRequest {OldAnswer : Type}
    {oldWorking : OldAnswer → ListRequest m (n + q) k v (Fin.append b u)}
    {oldOn : OldAnswer → Set (Fin v) → Prop} {central : Bool} {near : Set (ComplexSpace n)}
    (a : RootSolvedAnswerPlanFor X oldWorking oldOn central near kept)
    (preserve : kept.PreservesEntry k b) (active : part ⊆ a.part)
    (held : ∀ e ∈ part, HeldItemsCovered (a.working.member e) (items e))
    (prefixes : ∀ e ∈ part, HeldEntryPrefixes (a.working.member e) (items e)) :
    let members := X.withOperandRoot central
    let lists := solvedLists members kept
    let requested := fun e => closeChildren (members.atom lists e).core (items e)
    (∀ x, kept.Holds requested part x (need x)) →
    ∀ x, let old := (oldWorking a.old).member x
         let next := kept.laterItems (oldWorking a.old) requested part need x
         HeldItemsCovered old next ∧ HeldEntryPrefixes old next := by
  intro members lists requested holds x
  refine preserve.closedDemand (Y := fun e => (members.atom lists e).core) a.joins ?_
    (fun e he => a.closed e (active he)) held prefixes holds x
  intro y I asking
  apply a.asked y I
  cases asking with
  | base => exact .base
  | transition he mem => exact .transition (active he) mem
  | label he mem => exact .label (active he) mem
  | use he mem => exact .use (active he) mem

#print axioms RootSolvedAnswerPlanFor.heldRequest
#print axioms KeptItems.PreservesEntry.closedDemand
#print axioms solvedOldRequest_entry

end Hilbert16.CleanRoom.Series
