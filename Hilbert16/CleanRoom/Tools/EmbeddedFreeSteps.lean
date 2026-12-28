import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
/-! # The embedded history on admitted free regimes

Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:43–48,256–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)

def EmbeddedFreeStep (sub : ℕ → ℕ) (old : Position source (E.n+E.k))
    (new : Position source (D.n+D.k)) : Prop :=
  ∃ (g : Retention old.before new.before) (s : ℕ → ℕ), g.SameStage s ∧ p.sameInsertion g ∧
    g.step old.instruction new.instruction ∧
    (∀ i : Fin (old.before.d+1), ∃ j : Fin (E.d+1),
      j.val=i.val ∧ (p.slot j).val=(g.slot i).val) ∧
    (match old.instruction with
     | .absorb _ => ∃ j : Fin (E.d+1), j.val=old.before.d+1 ∧ (p.slot j).val=new.before.d+1
     | _ => True) ∧
    (∀ᶠ a in atTop, s (new.index a) = old.index (sub a)) ∧
    p.AlongFree (fun x => g.project (new.input x) = old.input (p.project x))

/-- The retained position maps hold along every admitted free regime.
This comparison can be pulled back to a later solved chart. -/
def EmbeddedFreeSteps (sub : ℕ → ℕ) : Prop :=
  PairedPaths (p.EmbeddedFreeStep sub)
    (fun new => p.quietWithNames new.instruction) E.path D.path

theorem EmbeddedFreeSteps.at_anchors {p : Retention E D} {sub : ℕ → ℕ}
    (steps : p.EmbeddedFreeSteps sub) (stage : p.SameStage sub) : p.EmbeddedSteps sub := by
  have admitted : ∀ᶠ a in atTop, p.FreeAdmitted (D.anchors.point a) := stage.2.1.mono fun a h => by
    unfold FreeAdmitted
    rw [h]
    exact ((E.field.core.real_domain_product _).mp (E.anchors.admissible (sub a))).2
  unfold EmbeddedSteps
  rw [← List.map_id E.path,← List.map_id D.path]
  apply PairedPaths.map steps id id
  · intro old new h
    obtain ⟨g,s,stage,keep,step,slots,store,clock,map⟩ := h
    refine ⟨g,s,stage,keep,step,slots,store,clock,?_⟩
    filter_upwards [map D.anchors,admitted] with a reading ha
    exact reading ha
  · intro _ quiet
    exact .inl quiet

/-- The same for a pairing whose extra operations may also be corrections. -/
theorem EmbeddedFreeSteps.at_anchors_adjust {p : Retention E D} {sub : ℕ → ℕ}
    (steps : PairedPaths (p.EmbeddedFreeStep sub)
      (fun new => p.quietWithNames new.instruction ∨ new.instruction = .adjust) E.path D.path)
    (stage : p.SameStage sub) : p.EmbeddedSteps sub := by
  have admitted : ∀ᶠ a in atTop, p.FreeAdmitted (D.anchors.point a) := stage.2.1.mono fun a h => by
    unfold FreeAdmitted
    rw [h]
    exact ((E.field.core.real_domain_product _).mp (E.anchors.admissible (sub a))).2
  unfold EmbeddedSteps
  rw [← List.map_id E.path,← List.map_id D.path]
  apply PairedPaths.map steps id id
  · intro old new h
    obtain ⟨g,s,stage,keep,step,slots,store,clock,map⟩ := h
    refine ⟨g,s,stage,keep,step,slots,store,clock,?_⟩
    filter_upwards [map D.anchors,admitted] with a reading ha
    exact reading ha
  · intro _ quiet
    exact quiet

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A matched operation which leaves the slot list unchanged extends
the retained history, using its actual maps and clocks. -/
theorem EmbeddedFreeSteps.append_nonstore {p : Retention E D} {sub : ℕ → ℕ}
    (prefixSteps : p.EmbeddedFreeSteps sub) (stage : p.SameStage sub)
    {U V : Endpoint source} {out : Retention U V} {s : ℕ → ℕ}
    (insertion : out.sameInsertion p) (count : E.d = U.d)
    (names : ∀ i : Fin (E.d+1), (out.slot (Fin.cast (congrArg (·+1) count) i)).val = (p.slot i).val)
    (old : E.Earlier U) (new : D.Earlier V) {a b : Instruction}
    (left : U.path = Position.append E E.path a (E.inputAt U old) (E.indexAt U old))
    (right : V.path = Position.append D D.path b (D.inputAt V new) (D.indexAt V new))
    (operation : p.step a b) (noName : a.scalarStores = 0)
    (clock : ∀ j, sub (D.indexAt V new j) = E.indexAt U old (s j))
    (maps : p.AdjacentMaps out) : out.EmbeddedFreeSteps s := by
  let preOld (q : Position source (E.n+E.k)) : Position source (U.n+U.k) :=
    ⟨q.before,q.instruction,q.input ∘ E.inputAt U old,q.index ∘ E.indexAt U old⟩
  let preNew (q : Position source (D.n+D.k)) : Position source (V.n+V.k) :=
    ⟨q.before,q.instruction,q.input ∘ D.inputAt V new,q.index ∘ D.indexAt V new⟩
  have pre : PairedPaths (out.EmbeddedFreeStep s) (fun q => out.quietWithNames q.instruction)
      (E.path.map preOld) (D.path.map preNew) := by
    apply PairedPaths.map prefixSteps preOld preNew
    · intro prev next h
      obtain ⟨g,t,same,keep,step,slots,store,index,read⟩ := h
      refine ⟨g,t,same,⟨keep.1.trans insertion.1,keep.2.1.trans insertion.2.1,keep.2.2.1,
        keep.2.2.2.trans insertion.2.2.2⟩,step,?_,?_,?_,?_⟩
      · intro i
        obtain ⟨j,jval,jname⟩ := slots i
        exact ⟨Fin.cast (congrArg (·+1) count) j,jval,(names j).trans jname⟩
      · change match prev.instruction with
          | .absorb _ => ∃ j : Fin (U.d+1), j.val=prev.before.d+1 ∧ (out.slot j).val=next.before.d+1
          | _ => True
        generalize typed : prev.instruction = instr at store ⊢
        cases instr <;> try trivial
        obtain ⟨j,jval,jname⟩ := store
        exact ⟨Fin.cast (congrArg (·+1) count) j,jval,(names j).trans jname⟩
      · filter_upwards [(Endpoint.indexAt_strictMono new).tendsto_atTop.eventually index] with j hj
        change t (next.index (D.indexAt V new j)) = prev.index (E.indexAt U old (s j))
        rw [← clock j]
        exact hj
      · intro B
        filter_upwards [maps old new B,out.project_admitted_free B,read.on_earlier new B] with j map admitted earlier free
        have oldInside := old.inside _ (admitted free)
        have retained : p.FreeAdmitted (D.inputAt V new (B.point j)) := by
          unfold FreeAdmitted
          rw [(map free).self_of_nhds]
          exact ((E.field.core.real_domain_product _).mp oldInside).2
        have cont := (new.analytic_input (B.point j) (B.admissible j)).continuousAt
        filter_upwards [map free,cont.tendsto.eventually (earlier retained)] with x last first
        change g.project (next.input (D.inputAt V new x)) = prev.input (E.inputAt U old (out.project x))
        rw [first,last]
    · intro q h
      change out.quietWithNames q.instruction
      refine ⟨h.1,?_⟩
      have nameQuiet := h.2
      generalize typed : q.instruction = instr at nameQuiet ⊢
      cases instr <;> try trivial
      intro ⟨j,hj⟩
      let j' := Fin.cast (congrArg (·+1) count.symm) j
      have same : Fin.cast (congrArg (·+1) count) j' = j := Fin.ext rfl
      have image := congrArg (fun y => (out.slot y).val) same
      exact nameQuiet ⟨j',(names j').symm.trans (image.trans hj)⟩
  have last : out.EmbeddedFreeStep s
      ⟨E,a,E.inputAt U old,E.indexAt U old⟩ ⟨D,b,D.inputAt V new,D.indexAt V new⟩ := by
    refine ⟨p,sub,stage,insertion,operation,?_,?_,Eventually.of_forall clock,maps old new⟩
    · intro i
      exact ⟨Fin.cast (congrArg (·+1) count) i,rfl,names i⟩
    · cases a <;> simp [Instruction.scalarStores] at noName ⊢
  unfold EmbeddedFreeSteps
  rw [left,right]
  exact pre.append (.pair last .nil)

#print axioms EmbeddedFreeSteps.at_anchors
#print axioms EmbeddedFreeSteps.at_anchors_adjust
#print axioms EmbeddedFreeSteps.append_nonstore

end Hilbert16.CleanRoom.Retention
