import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestEmbeddedStore
import Hilbert16.CleanRoom.Calculus.RetestPairedMoves
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Calculus.RetestStoredSeries
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.WrittenSlot
/-! # The retained maps after a matched store

Source: `04-calculus.tex:223–241,1107–1137`, `05-elimination.tex:254–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology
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
/-- The matched store appends the two actual new names and carries
all earlier input identities to every admitted free regime of the output. -/
theorem EmbeddedFreeSteps.storeBoth (same : p.SameStage sub) (passive : p.Passive)
    (steps : p.EmbeddedFreeSteps sub) {tail : ℕ → ℕ}
    (clock : ∀ᶠ a in atTop, sub (a + p.newOnset same f old pos new) =
      tail a + (Stage.store_tail E.slots E.anchors f old E.history.ready store).choose) :
    (p.storeBoth same f admitted old pos store new).EmbeddedFreeSteps tail := by
  let out := p.storeBoth same f admitted old pos store new
  let restriction := Stage.store_restriction E.slots E.anchors f old E.history.ready store
  let e : ℕ → ℕ := fun a => a + (Stage.store_tail E.slots E.anchors f old E.history.ready store).choose
  let d : ℕ → ℕ := fun a => a + p.newOnset same f old pos new
  have late : Tendsto d atTop atTop :=
    (show StrictMono d from fun _ _ h => Nat.add_lt_add_right h _).tendsto_atTop
  have castVal (i : Fin (E.d+1)) : (out.slot i.castSucc).val = (p.slot i).val :=
    congrArg Fin.val (p.storeBoth_slot_cast same f admitted old pos store new i)
  have lastVal : (out.slot (Fin.last (E.d+1))).val = D.d+1 :=
    congrArg Fin.val (p.storeBoth_slot_last same f admitted old pos store new)
  let built := same.retested_positive f old pos new
  let Y := (D.history.absorb (p.raise f) (same.admissible f admitted) new built.1 built.2.1).endpoint
  have actual : Y.path = Position.append D D.path (.absorb (p.raise f)) id d := by cases D; rfl
  obtain ⟨toY,input,_⟩ := Endpoint.at_last_step actual
  let oldStep := fun x : Position source (E.n + E.k) =>
    (⟨x.before, x.instruction, x.input ∘ id, x.index ∘ e⟩ : Position source (E.n + E.k))
  let newStep := fun x : Position source (D.n + D.k) =>
    (⟨x.before, x.instruction, x.input ∘ id, x.index ∘ d⟩ : Position source (D.n + D.k))
  unfold EmbeddedFreeSteps
  change PairedPaths _ _ (E.path.map oldStep ++ [⟨E,.absorb f,id,e⟩])
    (D.path.map newStep ++ [⟨D,.absorb (p.raise f),id,d⟩])
  apply PairedPaths.append
  · refine steps.map_of_mem oldStep newStep ?_ ?_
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
      · intro B
        have pull := maps.on_earlier toY B
        rw [input] at pull
        filter_upwards [pull,out.project_admitted_free B] with a compare inside free
        have oldInside : p.project (B.point a) ∈ E.field.core.realDomain :=
          restriction.real_subset (inside free)
        have oldFree : p.FreeAdmitted (B.point a) :=
          ((E.field.core.real_domain_product _).mp oldInside).2
        exact compare oldFree
    · intro J hj quietReceipt
      refine ⟨quietReceipt.1,?_⟩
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
    refine ⟨p,sub,same,⟨HEq.rfl,HEq.rfl,passive,rfl⟩,Or.inl ⟨f,rfl,rfl⟩,
      ?_,?_,clock,fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl⟩
    · intro i
      exact ⟨i.castSucc,rfl,castVal i⟩
    · exact ⟨Fin.last (E.d+1),rfl,lastVal⟩

#print axioms EmbeddedFreeSteps.storeBoth

end Hilbert16.CleanRoom.Retention
