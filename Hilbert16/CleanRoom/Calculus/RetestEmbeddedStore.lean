import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedMoves
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.RetestStoredSeries
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.WrittenSlot
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Matched stores in an enlarged scalar recipe

A matched store appends the same raised expression to both histories.
All previously assigned names retain their positions. An earlier
unmatched store cannot acquire the new final retained name.
Source: `04-calculus.tex:223–241,1107–1137`, `05-elimination.tex:254–269`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open private Hilbert16.CleanRoom.Retention.storeBoth from Hilbert16.CleanRoom.Calculus.RetestStoredSeries
open private Hilbert16.CleanRoom.Retention.newOnset from Hilbert16.CleanRoom.Calculus.RetestStoredSeries
open private Hilbert16.CleanRoom.Retention.storeBoth_slot_cast from Hilbert16.CleanRoom.Calculus.RetestStoredSeries
open private Hilbert16.CleanRoom.Retention.storeBoth_slot_last from Hilbert16.CleanRoom.Calculus.RetestStoredSeries

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D) {sub : ℕ → ℕ}
  (f : PacketFormula (E.d + 1) E.n E.m E.k)
  (admitted : Stage.wellFormed E.slots E.anchors f)
  (old : (E.history.packet f).isSome) (pos : ((E.history.packet f).get old).Positive)
  (store : Stage.canStore E.slots E.anchors f old)
  (new : (D.history.packet (p.raise f)).isSome)

set_option backward.isDefEq.respectTransparency false in
/-- The actual matched store continues the original recipe with any
previous extra quiet scalar names. The new retained name is appended
at the end of both lists, with the actual selected store clocks. -/
theorem storeBoth_general (chronology : p.Chronological sub)
    (formula : ∀ sign, (((D.history.packet (p.raise f)).get new).core.tree.array sign).toHahnSeries =
      p.reindexSeries (((E.history.packet f).get old).core.tree.array sign).toHahnSeries)
    {tail : ℕ → ℕ} (strict : StrictMono tail)
    (clock : ∀ᶠ a in atTop, sub (a + p.newOnset chronology.1 f old pos new) = tail a + (Stage.store_tail E.slots E.anchors f old E.history.ready store).choose) :
    (p.storeBoth chronology.1 f admitted old pos store new).Chronological tail := by
  let out := p.storeBoth chronology.1 f admitted old pos store new
  let e : ℕ → ℕ := fun a => a + (Stage.store_tail E.slots E.anchors f old E.history.ready store).choose
  let d : ℕ → ℕ := fun a => a + p.newOnset chronology.1 f old pos new
  have late : Tendsto d atTop atTop :=
    (show StrictMono d from fun _ _ h => Nat.add_lt_add_right h _).tendsto_atTop
  have castVal (i : Fin (E.d+1)) : (out.slot i.castSucc).val = (p.slot i).val :=
    congrArg Fin.val (p.storeBoth_slot_cast chronology.1 f admitted old pos store new i)
  have lastVal : (out.slot (Fin.last (E.d+1))).val = D.d+1 :=
    congrArg Fin.val (p.storeBoth_slot_last chronology.1 f admitted old pos store new)
  have embedded : p.EmbeddedSteps sub := by
    rcases chronology.2.2 with plain | extended
    · exact (show p.chronological sub from ⟨chronology.1,chronology.2.1,plain⟩).embedded
    · exact extended
  refine ⟨p.storeBoth_sameStage chronology.1 f admitted old pos store new formula strict clock,
    chronology.2.1,Or.inr ?_⟩
  let oldStep := fun x : Position source (E.n + E.k) =>
    (⟨x.before, x.instruction, x.input ∘ id, x.index ∘ e⟩ : Position source (E.n + E.k))
  let newStep := fun x : Position source (D.n + D.k) =>
    (⟨x.before, x.instruction, x.input ∘ id, x.index ∘ d⟩ : Position source (D.n + D.k))
  unfold EmbeddedSteps
  change PairedPaths _ _ (E.path.map oldStep ++ [⟨E,.absorb f,id,e⟩])
    (D.path.map newStep ++ [⟨D,.absorb (p.raise f),id,d⟩])
  apply PairedPaths.append
  · refine embedded.map_of_mem oldStep newStep ?_ ?_
    · intro I hi J hj receipt
      obtain ⟨g,seq,stage,insert,step,slots,name,indices,maps⟩ := receipt
      refine ⟨g,seq,stage,insert,step,?_,?_,?_,?_⟩
      · intro i
        obtain ⟨j,eq,val⟩ := slots i
        exact ⟨j.castSucc,eq,(castVal j).trans val⟩
      · cases action : I.instruction with
        | absorb expression =>
          simp only [action] at name
          obtain ⟨j,eq,val⟩ := name
          exact ⟨j.castSucc,eq,(castVal j).trans val⟩
        | affine => trivial
        | passive => trivial
        | restrict => trivial
        | solve => trivial
        | narrow => trivial
        | select => trivial
        | adjust => trivial
      · filter_upwards [late.eventually indices,clock] with a align sameClock
        change sub (d a) = e (tail a) at sameClock
        change seq (J.index (d a)) = I.index (e (tail a))
        rw [← sameClock]
        exact align
      · exact late.eventually maps
    · intro J hj quietReceipt
      rcases quietReceipt with quietReceipt | adj
      swap
      · exact .inr adj
      refine .inl ⟨quietReceipt.1,?_⟩
      cases action : J.instruction with
      | @absorb count n m k expression =>
        have fresh : count ∉ range (fun i => (p.slot i).val) := by
          simpa [action] using quietReceipt.2
        rintro ⟨i,eq⟩
        change Fin (E.d+1+1) at i
        induction i using Fin.lastCases with
        | cast i => exact fresh ⟨i,(castVal i).symm.trans eq⟩
        | last =>
          have wrote : J.instruction.writesSlot = some count := by rw [action]; rfl
          obtain ⟨own,next,_⟩ := D.write_at_position J hj count wrote
          have bound := (D.atStep_earlier (J.before.path.length+1)).d_le
          rw [next,← own] at bound
          have equality := lastVal.symm.trans eq
          omega
      | affine => trivial
      | passive => trivial
      | restrict => trivial
      | solve => trivial
      | narrow => trivial
      | select => trivial
      | adjust => trivial
  · refine .pair ?_ .nil
    refine ⟨p,sub,chronology.1,⟨HEq.rfl,HEq.rfl,chronology.2.1,rfl⟩,Or.inl ⟨f,rfl,rfl⟩,
      ?_,?_,clock,Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl⟩
    · intro i
      exact ⟨i.castSucc,rfl,castVal i⟩
    · exact ⟨Fin.last (E.d+1),rfl,lastVal⟩

#print axioms storeBoth_general

end Hilbert16.CleanRoom.Retention
