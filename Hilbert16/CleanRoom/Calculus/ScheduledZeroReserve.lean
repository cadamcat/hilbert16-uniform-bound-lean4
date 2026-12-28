import Hilbert16.Blueprint.Controls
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
import Hilbert16.CleanRoom.Calculus.ScheduledMemberEntry
import Hilbert16.CleanRoom.Calculus.ScheduledMemberReservations
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolPayment
import Hilbert16.CleanRoom.Calculus.ScheduledZeroEntries
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedListConstants
import Hilbert16.CleanRoom.Calculus.SolvedMemberChoices
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
/-! # The finite base of the implicit solution at zero prefixes

The base contains the demands of every signed zero label. All of
them are fixed before the orders and they add no transition. A use
entering through a zero prefix therefore has the same payment as
a use entering through an explicitly listed prefix.
Source: `03-separation.tex:132–147,191–205`,
`04-calculus.tex:95–109,141–158,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {m n k v N : ℕ} {b : Space n} {c : Space N} {W : PacketRequest m n k b}
  {Q : PacketRequest m N k c} {r : ℕ} {K : MemberKept m v} {x : Fin v}

open Classical in
def MemberKept.withZeros (K : MemberKept m v) : MemberKept m v :=
  { K with
    base x :=
      { labels := (K.base x).labels ∪ (zeroLabels m).biUnion fun z => (K.label x z).labels
        uses := (K.base x).uses ++ (zeroLabels m).toList.flatMap fun z => (K.label x z).uses
        transitions := (K.base x).transitions
        radii := (K.base x).radii ++ (zeroLabels m).toList.flatMap fun z => (K.label x z).radii
        radii_pos := fun ρ mem => by
          rcases List.mem_append.mp mem with base | label
          · exact (K.base x).radii_pos ρ base
          · obtain ⟨z, _, used⟩ := List.mem_flatMap.mp label
            exact (K.label x z).radii_pos ρ used } }

theorem MemberKept.Holds.withZeros (h : K.Holds W x Q) : K.withZeros.Holds W x Q := by
  refine ⟨fun y mem => ?_, fun w mem => ?_, h.transitions, h.normalizations, ?_⟩
  · exact (h.labels y mem).imp_left (Finset.mem_union_left _)
  · exact (h.uses w mem).imp_left (List.mem_append_left _)
  · intro U mem
    obtain ⟨ρ, seen, rfl⟩ := h.requirements U mem
    exact ⟨ρ, seen.imp_left (List.mem_append_left _), rfl⟩

theorem MemberKept.ReservedAt.zeros (h : K.withZeros.ReservedAt x W Q) :
    K.ReservedAt x (withZeroLabels W) Q := by
  classical
  refine ⟨⟨fun _ mem => h.base.labels (Finset.mem_union_left _ mem),
    fun _ mem => h.base.uses _ (List.mem_append_left _ mem), h.base.transitions,
    fun _ mem => h.base.radii _ (List.mem_append_left _ mem)⟩, ?_⟩
  intro z hz
  rcases Finset.mem_union.mp hz with read | zero
  · exact h.label z read
  · have list := Finset.mem_toList.mpr zero
    refine ⟨fun _ mem => h.base.labels (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, zero, mem⟩)),
      fun _ mem => h.base.uses _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨z, list, mem⟩)),
      ?_, fun _ mem => h.base.radii _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨z, list, mem⟩))⟩
    simp [K.label_free]

theorem MemberKept.AtEntry.withZeros (h : K.AtEntry x W Q r) : K.withZeros.AtEntry x W Q r :=
  ⟨h.label, h.use, h.transition⟩

variable {Tag : Type} {q : ℕ} {F : FlagSignature m k} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {Co : PacketCore Tag F (n + q) (Fin.append b u)} {old : Fin v → FrameAtom Co}
  {C' : PacketCore G.Lift F n b} {X : SolvedMembers G old C'} {e : Fin v}

namespace MemberSetting

variable (M : MemberSetting X e) (equations : Fin q → Fin v) (ctx : Fin v)

def entryKept := (M.reservedKept equations ctx).withZeros

theorem entryHolds (h : (M.solvedKept equations ctx).Holds W x Q) :
    (M.entryKept equations ctx).Holds W x Q :=
  (M.reservedHolds equations ctx h).withZeros

theorem entryPayment (keeps : SymbolKeepsEntry (contextSymbols S)) (pos : 0 < r)
    (paid : (M.entryKept equations ctx).ReservedAt x W Q) :
    (M.entryKept equations ctx).AtEntry x (withZeroLabels W) Q r :=
  (M.reservedEntry equations ctx keeps pos
    (MemberKept.ReservedAt.zeros (K := M.reservedKept equations ctx) paid)).withZeros

#print axioms entryHolds
#print axioms entryPayment

end MemberSetting

end Hilbert16.CleanRoom.Series
