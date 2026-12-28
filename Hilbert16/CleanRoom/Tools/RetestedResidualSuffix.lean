import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedFreeInsertionSegment
import Hilbert16.CleanRoom.Tools.CompletedRetestFreeChanges
import Hilbert16.CleanRoom.Tools.FreeInsertionChanges
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestedResidualGrouping
import Hilbert16.Retest.PrefixSupport
/-! # The grouped segment with its residual positions retained

The active replay is taken at its actual matched ancestor. Its
new free input is available as an exogenous coordinate throughout
that whole replay. Source: `04-calculus.tex:1121–1133`,
`05-elimination.tex:233–269,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The active grouped list retains each residual's coordinate. -/
theorem Change.replay_free_insertion_list_with_parameters {m k M K : ℕ} (f : Fin k ↪o Fin K)
    (cs : List (Change m k)) (js : List Instruction)
    (matched : List.Forall₂ (LiftedInstruction source 0 M K) (cs.flatMap Change.instructions) js) :
    ∃ ds : List (Change M K), ds.flatMap Change.instructions = js ∧
      List.Forall₂ (fun c d => FreeRetestedChange source c d ∧ RetestedResidual f c d ∧
        RetestedPromotionParameters f c d) cs ds := by
  induction cs generalizing js with
  | nil => exact ⟨[],(List.forall₂_nil_left_iff.mp matched).symm,.nil⟩
  | cons c cs ih =>
    let len := c.instructions.length
    have head := List.forall₂_take len matched
    have tail := List.forall₂_drop len matched
    simp only [List.flatMap_cons] at head tail
    rw [List.take_append_of_le_length (by rfl),List.take_of_length_le (by rfl)] at head
    rw [List.drop_append_of_le_length (by rfl),List.drop_of_length_le (by rfl),List.nil_append] at tail
    change List.Forall₂ (LiftedInstruction source 0 M K) (cs.flatMap Change.instructions) (js.drop len) at tail
    obtain ⟨d,hd,pair,residual,parameters⟩ := c.replay_free_insertion_with_parameters f _ head
    obtain ⟨ds,hds,pairs⟩ := ih _ tail
    refine ⟨d::ds,?_,.cons ⟨pair,residual,parameters⟩ pairs⟩
    rw [List.flatMap_cons,hd,hds]
    exact List.take_append_drop _ _

/-- The active grouped list retains each residual's coordinate. -/
theorem Change.replay_free_insertion_list_with_residuals {m k M K : ℕ} (f : Fin k ↪o Fin K)
    (cs : List (Change m k)) (js : List Instruction)
    (matched : List.Forall₂ (LiftedInstruction source 0 M K) (cs.flatMap Change.instructions) js) :
    ∃ ds : List (Change M K), ds.flatMap Change.instructions = js ∧
      List.Forall₂ (fun c d => FreeRetestedChange source c d ∧ RetestedResidual f c d) cs ds := by
  obtain ⟨ds,build,paired⟩ := replay_free_insertion_list_with_parameters f cs js matched
  exact ⟨ds,build,paired.imp (fun _ _ h => ⟨h.1,h.2.1⟩)⟩

/-- Any free input in the complement of the old free block is
independent of every earlier promoted residual. -/
theorem RetestedResidual.preserves_fresh {m k M K : ℕ} {f : Fin k ↪o Fin K}
    {cs : List (Change m k)} {ds : List (Change M K)} (pairs : List.Forall₂ (RetestedResidual f) cs ds)
    (j : Fin K) (fresh : j ∉ range f) :
    ∀ {l : ℕ} {b : Space l} {q : Promotion l M K},
      Shape.promotion b q ∈ ds.filterMap Change.shape → q.residual ≠ .free j := by
  intro l b q member residue
  obtain ⟨d,inList,shape⟩ := List.mem_filterMap.mp member
  obtain ⟨i,hi,read⟩ := List.mem_iff_getElem.mp inList
  have hcs : i < cs.length := pairs.length_eq.symm ▸ hi
  have test : RetestedResidual f (cs[i]'hcs) d := by
    rw [← read]
    exact (List.forall₂_iff_get.mp pairs).2 i hcs hi
  generalize cs[i]'hcs = c at test
  cases d with
  | promotion count base p v =>
    have he : Shape.promotion base p = Shape.promotion b q := Option.some.inj shape
    cases he
    exact fresh (test.free_in_range rfl residue)
  | _ => simp [Change.shape] at shape

namespace Retention

variable {X I E J K : Endpoint source} {p : Retention E K} {q : Retention I J} {s u : ℕ → ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The completed segment with its residuals in the actual old
free block has the exact composed clock of its original recipe. -/
theorem chronological.free_insertion_segment_with_parameters (chron : p.chronological s) (B : Segment X I E)
    (later : J.Earlier K)
    (boundary : J.path.length + E.path.length = K.path.length + I.path.length)
    (ordinary : K.n = E.n) (stage : q.SameStage u)
    (start : (B.retention.compose q).LiteralStart (B.clock ∘ u)) :
    ∃ C : Segment X J K, C.retention = B.retention.compose q ∧ C.earlier = later ∧
      List.Forall₂ (FreeRetestedChange source) B.changes C.changes ∧
      List.Forall₂ (RetestedResidual q.free) B.changes C.changes ∧
      (∀ j ∉ range q.free, ∀ {l : ℕ} {b : Space l} {r : Promotion l J.m J.k},
        Shape.promotion b r ∈ C.shape → r.residual ≠ .free j) ∧
      (∀ᶠ i in atTop, C.index i = B.index (s i)) ∧
      List.Forall₂ (RetestedPromotionParameters q.free) B.changes C.changes := by
  let flags : K.m = J.m := later.current.choose
  let free : J.k = K.k := (Endpoint.inputAt_free later).choose
  have matched : List.Forall₂ (LiftedInstruction source 0 J.m J.k)
      (B.changes.flatMap Change.instructions) (K.instructions.drop J.path.length) := by
    have read := chron.lifted_suffix B boundary
    rwa [ordinary,Nat.sub_self,flags,← free] at read
  obtain ⟨cs,build,paired⟩ := Change.replay_free_insertion_list_with_parameters q.free B.changes _ matched
  have expands : J.instructions ++ cs.flatMap Change.instructions = K.instructions := by
    rw [build,← later.instructions_eq,List.take_append_drop]
  let C : Segment X J K :=
    { retention := B.retention.compose q
      clock := B.clock ∘ u
      initial := start.starts
      earlier := later
      sameFlag := flags.symm
      sameFree := free
      changes := cs
      expands := expands }
  have exactResiduals := paired.imp fun _ _ h => h.2.1
  refine ⟨C,rfl,rfl,paired.imp (fun _ _ h => h.1),exactResiduals,?_,?_,paired.imp (fun _ _ h => h.2.2)⟩
  · intro j fresh l b r mem
    exact RetestedResidual.preserves_fresh exactResiduals j fresh mem
  · have time := Retention.SameStage.ancestor_clock stage chron.1 B.earlier later
    exact time.mono fun i eq => congrArg B.clock eq

/-- The completed segment with its residuals in the actual old
free block has the exact composed clock of its original recipe. -/
theorem chronological.free_insertion_segment_with_residuals (chron : p.chronological s) (B : Segment X I E)
    (later : J.Earlier K)
    (boundary : J.path.length + E.path.length = K.path.length + I.path.length)
    (ordinary : K.n = E.n) (stage : q.SameStage u)
    (start : (B.retention.compose q).LiteralStart (B.clock ∘ u)) :
    ∃ C : Segment X J K, C.retention = B.retention.compose q ∧ C.earlier = later ∧
      List.Forall₂ (FreeRetestedChange source) B.changes C.changes ∧
      List.Forall₂ (RetestedResidual q.free) B.changes C.changes ∧
      (∀ j ∉ range q.free, ∀ {l : ℕ} {b : Space l} {r : Promotion l J.m J.k},
        Shape.promotion b r ∈ C.shape → r.residual ≠ .free j) ∧
      ∀ᶠ i in atTop, C.index i = B.index (s i) := by
  obtain ⟨C,ret,atJ,pairs,residuals,fresh,clock,_⟩ :=
    chron.free_insertion_segment_with_parameters B later boundary ordinary stage start
  exact ⟨C,ret,atJ,pairs,residuals,fresh,clock⟩

end Retention

#print axioms Change.replay_free_insertion_list_with_parameters
#print axioms Change.replay_free_insertion_list_with_residuals
#print axioms RetestedResidual.preserves_fresh
#print axioms Retention.chronological.free_insertion_segment_with_parameters
#print axioms Retention.chronological.free_insertion_segment_with_residuals

end Hilbert16.CleanRoom
