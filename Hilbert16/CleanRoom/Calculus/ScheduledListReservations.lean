import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ScheduledFactorCoverage
import Hilbert16.CleanRoom.Calculus.ScheduledSelectedEntry
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolPayment
import Hilbert16.CleanRoom.Calculus.ScheduledZeroReserve
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedMemberChoices
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
/-! # The finite list of old factor reservations

Every active occurrence can use the base and earlier labels of the
same old request. Its fresh terms therefore fit the entering band
and all of its earlier transitions are already present.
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
  {C' : PacketCore G.Lift F n b} {X : SolvedMembers G old C'}

/-- The statement about a fixed list used when passing to its next
selected answer. It is independent of the order of the later jets. -/
def KeptItems.PreservesEntry (kept : KeptItems m v) (k : ℕ) (b : Space n) : Prop :=
  ∀ {N : ℕ} {c : Space N} {W items : Fin v → PacketRequest m n k b}
    {x : Fin v} {part : Set (Fin v)} {Q : PacketRequest m N k c} {r : ℕ}, 0 < r →
    (∀ I, kept.Asked W part x I → I.In Q) →
    (∀ e ∈ part, (entryItems (items e)).AtEntry (W e) r) →
    (∀ e ∈ part, ∀ t ∈ (items e).transitions, t.band.val < r → t ∈ (W e).transitions) →
    ∀ I, kept.Asked items part x I →
      I.AtEntry Q r ∧ ∀ t ∈ I.transitions, t.band.val < r → t ∈ Q.transitions

theorem KeptItems.preservesEntry_of_members
    (M : ∀ e, MemberSetting X e) (equations : Fin q → Fin v) (ctx : Fin v)
    (keeps : SymbolKeepsEntry (contextSymbols S)) :
    (KeptItems.ofMembers fun e => (M e).entryKept equations ctx).PreservesEntry k b := by
  intro N c W items x part Q r pos before enter prior I asked
  exact KeptItems.selectedEntry before (fun e _ => (M e).entryPayment equations ctx keeps pos)
    enter prior asked

#print axioms KeptItems.preservesEntry_of_members

end Hilbert16.CleanRoom.Series
