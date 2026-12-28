import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundaryInputs
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.PromotionValid
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedReferenceValidChange
import Hilbert16.CleanRoom.Tools.CompletedStageChainTransfer
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionThicknessAdmission
import Hilbert16.CleanRoom.Tools.RestrictionThicknessEquation
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestedBoundaryExponent
import Hilbert16.CleanRoom.Tools.RetestedCorrectionAdmission
import Hilbert16.CleanRoom.Tools.RetestedFirstReference
import Hilbert16.CleanRoom.Tools.RetestedFreeOrigins
import Hilbert16.CleanRoom.Tools.RetestedGroupedPromotionAdmission
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RetestedInitialTestsOnCut
import Hilbert16.CleanRoom.Tools.RetestedLogSensitivity
import Hilbert16.CleanRoom.Tools.RetestedResidualChain
import Hilbert16.CleanRoom.Tools.RetestedThicknessAtBoundary
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # Admission of the changes replayed with added ordinary inputs

Each replayed change is tested on its own stage of the retest. A thickness and
a promotion read their stored width at the paired store, so the regular width
of the old stage is raised to the new one. A promotion consumes the same input
as before: a free input keeps its trace, and a bounded input keeps its trace
shifted past the added block. At the first structural change the residual chain
and the logarithmic sensitivities are those of the old stage, raised.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:100–175,233–269,295–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-! ## Boundaries and widths -/

private theorem LiftedRetestedChange.prefix_lengths {e M K M' K' : ℕ}
    {cs : List (Change M K)} {ds : List (Change M' K')}
    (pairs : List.Forall₂ (LiftedRetestedChange source e) cs ds) (i : ℕ) :
    ((cs.take i).flatMap Change.instructions).length = ((ds.take i).flatMap Change.instructions).length ∧
      ((cs.take i).filterMap Change.shape).length = ((ds.take i).filterMap Change.shape).length := by
  induction pairs generalizing i with
  | nil => simp
  | @cons c d cs ds paired pairedTail ih =>
    cases i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i =>
      obtain ⟨actual,structural⟩ := ih i
      refine ⟨?_,?_⟩
      · simp only [List.take_succ_cons,List.flatMap_cons,List.length_append,paired.1.length_eq,actual]
      · have heads := paired.2.1
        cases hc : c.shape <;> cases hd : d.shape <;>
          simp [hc,hd,structural] at heads ⊢

variable {X I E J K : Endpoint source}

/-- The replayed list has the same structural index at every change, and the
boundaries differ by the length difference of the two starts. -/
theorem Segment.lifted_record_boundary (B : Segment X I E) (C : Segment X J K) {e : ℕ}
    (pairs : List.Forall₂ (LiftedRetestedChange source e) B.changes C.changes) (i : ℕ) :
    B.boundary i + J.path.length = C.boundary i + I.path.length ∧
      B.structuralIndex i = C.structuralIndex i := by
  obtain ⟨actual,structural⟩ := LiftedRetestedChange.prefix_lengths pairs i
  refine ⟨?_,structural⟩
  simp only [Segment.boundary,Endpoint.instructions,List.length_map,actual]
  omega

private theorem Segment.lifted_instruction_at_boundary (B : Segment X I E) {i : ℕ} {c : Change I.m I.k}
    (read : B.changes[i]? = some c) {instr : Instruction} (head : c.instructions[0]? = some instr) :
    E.instructions[B.boundary i]? = some instr := by
  have length := (List.getElem?_eq_some_iff.mp head).1
  rw [B.instruction_inside read le_rfl (by rw [B.boundary_succ read]; omega),Nat.sub_self]
  exact head

/-- A bounded background which does not reach an old input does not reach its
position on the new chart. -/
def Retention.EdgeBackgrounds {U V : Endpoint source} (g : Retention U V) : Prop :=
  ∀ k ∉ range U.F.freeNode, ∀ ξ : Fin (U.n+U.k),
    noBackgroundEdge U.anchors.point U.field.core.realDomain ξ
      (fun x => U.field.core.realBackgroundFunction x k) →
    noBackgroundEdge V.anchors.point V.field.core.realDomain (g.position ξ)
      (fun x => V.field.core.realBackgroundFunction x (g.node k))

/-- At the first store of each change of a block whose replay also starts with
a store, a comparison of the two stages which keeps the stage, has the
insertion of `p`, raises the stored width, and has the property `extra`. -/
def Retention.BoundaryWidthsWith (p : Retention E K) (B : Segment X I E) (C : Segment X J K)
    (extra : ∀ i, Retention (B.stage i) (C.stage i) → Prop) : Prop :=
  ∀ {i : ℕ} {c : Change I.m I.k} {c' : Change J.m J.k},
    B.changes[i]? = some c → C.changes[i]? = some c' →
    ∀ (w : StageWidth (B.stage i)) {d n M K' : ℕ} (v : Width d n M K'),
      c.instructions[0]? = some (.absorb w.formula) → c'.instructions[0]? = some (.absorb v.formula) →
      ∃ (g : Retention (B.stage i) (C.stage i)) (s : ℕ → ℕ),
        g.SameStage s ∧ p.sameInsertion g ∧ HEq (g.raiseWidth w) v ∧ extra i g

namespace Retention.StageReceipts

variable {p : Retention E K}

set_option backward.isDefEq.respectTransparency false in
/-- The stage retention at a paired first store raises the stored width. -/
theorem lifted_boundary_width {skip : ℕ} (receipt : p.StageReceipts skip)
    (B : Segment X I E) (C : Segment X J K) (offset : J.path.length = I.path.length + skip) {e : ℕ}
    (pairs : List.Forall₂ (LiftedRetestedChange source e) B.changes C.changes)
    {i : ℕ} {c : Change I.m I.k} {c' : Change J.m J.k}
    (old : B.changes[i]? = some c) (new : C.changes[i]? = some c')
    (w : StageWidth (B.stage i))
    {d n M K' : ℕ} (v : Width d n M K')
    (head : c.instructions[0]? = some (.absorb w.formula))
    (head' : c'.instructions[0]? = some (.absorb v.formula)) :
    ∃ (g : Retention (B.stage i) (C.stage i)) (s : ℕ → ℕ),
      g.SameStage s ∧ p.sameInsertion g ∧ HEq (g.raiseWidth w) v := by
  have boundary := (B.lifted_record_boundary C pairs i).1
  have same : B.boundary i + skip = C.boundary i := by omega
  have oldStore := B.lifted_instruction_at_boundary old head
  have newStore := C.lifted_instruction_at_boundary new head'
  have inside : B.boundary i < E.path.length := by
    simpa only [Endpoint.instructions,List.length_map] using (List.getElem?_eq_some_iff.mp oldStore).1
  unfold Segment.stage
  rw [← same] at newStore ⊢
  exact receipt.matched_width_at_store inside w v oldStore newStore

/-- The stage receipts give the widths at the boundaries of the block. -/
theorem boundaryWidths {skip : ℕ} (receipt : p.StageReceipts skip)
    (B : Segment X I E) (C : Segment X J K) (offset : J.path.length = I.path.length + skip) {e : ℕ}
    (pairs : List.Forall₂ (LiftedRetestedChange source e) B.changes C.changes)
    {extra : ∀ i, Retention (B.stage i) (C.stage i) → Prop}
    (hextra : ∀ i (g : Retention (B.stage i) (C.stage i)) (s : ℕ → ℕ), g.SameStage s → p.sameInsertion g →
      extra i g) :
    p.BoundaryWidthsWith B C extra := by
  intro i c c' old new w d n M K' v head head'
  obtain ⟨g,s,same,ins,raised⟩ := receipt.lifted_boundary_width B C offset pairs old new w v head head'
  exact ⟨g,s,same,ins,raised,hextra i g s same ins⟩

end Retention.StageReceipts

namespace Retention.BoundaryWidthsWith

variable {p : Retention E K}

set_option backward.isDefEq.respectTransparency false in
/-- A thickness of the replayed list is admitted: its width is the raised
regular width of the old stage. -/
theorem lifted_nonpromotion_admission {B : Segment X I E} {C : Segment X J K}
    {extra : ∀ i, Retention (B.stage i) (C.stage i) → Prop} (widths : p.BoundaryWidthsWith B C extra) {e : ℕ}
    (pairs : List.Forall₂ (LiftedRetestedChange source e) B.changes C.changes)
    {i : ℕ} {c : Change I.m I.k} {c' : Change J.m J.k}
    (old : B.changes[i]? = some c) (new : C.changes[i]? = some c')
    (valid : B.validChange i c) (kind : c'.StructuralOrThickness) : C.validChange i c' := by
  cases c' <;> try exact True.intro
  case scaling => exact False.elim kind
  case promotion => exact False.elim kind
  case thickness b u v =>
    obtain ⟨ho,ro⟩ := List.getElem?_eq_some_iff.mp old
    obtain ⟨hn,rn⟩ := List.getElem?_eq_some_iff.mp new
    have paired := (List.forall₂_iff_get.mp pairs).2 i ho hn
    have left : B.changes.get ⟨i,ho⟩ = c := ro
    have right : C.changes.get ⟨i,hn⟩ = .thickness b u v := rn
    rw [left,right] at paired
    have nonstructural : ¬ c.Structural := fun test => paired.2.2.2.1.mp test
    have transfer {d N M K : ℕ} (width : Width d N M K)
        (head : c.instructions[0]? = some (.absorb width.formula))
        (w : StageWidth (B.stage i)) (same : HEq w width) (reg : w.Regular (B.stage i)) :
        C.validChange i (.thickness b u v) := by
      obtain ⟨g,s,stage,_,raised,_⟩ := widths old new w v.width
        (B.head_at_own_width old width head w same) rfl
      exact ⟨g.raiseWidth w,raised,stage.raise_width_regular w reg⟩
    cases c <;> try exact False.elim (nonstructural trivial)
    case promotion => exact False.elim (Bool.noConfusion (show true = false from paired.2.2.1))
    case thickness a z t =>
      obtain ⟨w,same,reg⟩ := valid
      exact transfer t.width rfl w same reg
    case scaling d a z ν strict l positive correction =>
      rename_i N
      obtain ⟨_,w,same,reg,_⟩ := valid
      let raw : Width d (N+1) I.m I.k := ⟨ν,strict,.const 1⟩
      exact transfer (raw.corrected correction) rfl w same reg

private def liftedCorrection {d n m k : ℕ} (unit : PacketFormula d n m k) : Option (PacketFormula d n m k) :=
  match unit with
  | .mul _ f => some f
  | _ => none

private theorem lifted_read_correction {d l M K : ℕ} (v : Promotion l M K)
    (c : Option (PacketFormula d (l+1) M K)) :
    liftedCorrection (v.width.corrected c).unit = c := by
  cases c <;> rfl

private theorem lifted_read_raised {U V : Endpoint source} (g : Retention U V) (v : StageWidth U) :
    liftedCorrection (g.raiseWidth v).unit = (liftedCorrection v.unit).map g.raise := by
  change liftedCorrection (g.raise v.unit) = (liftedCorrection v.unit).map g.raise
  generalize v.unit = unit
  cases unit <;> rfl

private theorem lifted_correction_of_same {U : Endpoint source} (w : StageWidth U) {d N M K : ℕ}
    (v : Width d N M K) (dims : d = U.d+1 ∧ N = U.n ∧ M = U.m ∧ K = U.k)
    (same : HEq w v) :
    (Correction U (liftedCorrection w.unit) ↔ Correction U (liftedCorrection v.unit)) ∧
      (liftedCorrection w.unit).isSome = (liftedCorrection v.unit).isSome := by
  obtain ⟨hd,hN,hM,hK⟩ := dims
  subst d N M K
  rw [eq_of_heq same]
  exact ⟨Iff.rfl,rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The correction of a replayed promotion is the raised correction; it keeps
its unit limiting germs. -/
theorem lifted_promotion_correction {B : Segment X I E} {C : Segment X J K}
    {extra : ∀ i, Retention (B.stage i) (C.stage i) → Prop} (widths : p.BoundaryWidthsWith B C extra) {e : ℕ}
    (pairs : List.Forall₂ (LiftedRetestedChange source e) B.changes C.changes)
    (calculus : Packages.FormulaPacketClosure source)
    {i d l d' l' : ℕ} {a : Space l} {a' : Space l'}
    {v : Promotion l I.m I.k} {v' : Promotion l' J.m J.k}
    {c : Option (PacketFormula d (l+1) I.m I.k)} {c' : Option (PacketFormula d' (l'+1) J.m J.k)}
    (old : B.changes[i]? = some (.promotion d a v c))
    (new : C.changes[i]? = some (.promotion d' a' v' c'))
    (w : StageWidth (B.stage i)) (width : HEq w (v.width.corrected c))
    (test : Correction (B.stage i) c) :
    Correction (C.stage i) c' ∧ c.isSome = c'.isSome := by
  have sourceDims := B.width_store_dimensions old (v.width.corrected c) rfl
  have targetDims := C.width_store_dimensions new (v'.width.corrected c') rfl
  have head := B.head_at_own_width old (v.width.corrected c) rfl w width
  obtain ⟨g,s,same,_,raised,_⟩ := widths old new _ _ head rfl
  have ⟨oldTest,oldPresent⟩ := lifted_correction_of_same w (v.width.corrected c) sourceDims width
  have ⟨newTest,newPresent⟩ := lifted_correction_of_same (g.raiseWidth w) (v'.width.corrected c') targetDims raised
  rw [lifted_read_correction v c] at oldTest oldPresent
  rw [lifted_read_correction v' c',lifted_read_raised g w] at newTest newPresent
  refine ⟨newTest.mp (same.raise_correction calculus _ (oldTest.mpr test)),?_⟩
  rw [Option.isSome_map] at newPresent
  exact oldPresent.symm.trans newPresent

end Retention.BoundaryWidthsWith

/-! ## The consumed input -/

private theorem Shape.lifted_source_of_free {M K : ℕ} (a : Shape M K) {u : InputPlace} {i : ℕ}
    (h : a.keeps u (.free i)) : u = .free i := by
  cases a <;> simp only [Shape.keeps] at h
  case affine =>
    rcases h with ⟨j,rfl,eq⟩ | ⟨a,b,eq,h,_,_⟩
    · exact eq.symm
    · cases h
  case promotion => exact h.2.2
  all_goals exact h.2

private theorem lifted_free_source {M K : ℕ} (cs : List (Shape M K)) {u : InputPlace} {i : ℕ}
    (h : Follows Shape.keeps cs u (.free i)) : u = .free i := by
  induction cs generalizing u with
  | nil => exact h
  | cons c cs ih =>
    obtain ⟨v,a,b⟩ := h
    rw [ih b] at a
    exact c.lifted_source_of_free a

private def Change.liftedFreeUnused {M K : ℕ} (i : ℕ) : Change M K → Prop
  | .promotion _ _ p _ => .free i ≠ InputPlace.residual p.residual
  | _ => True

private theorem Change.lifted_preserves_free_iff {M K : ℕ} (cs : List (Change M K)) (i : ℕ) :
    Change.preserves cs (.free i) (.free i) ↔ ∀ c ∈ cs, c.liftedFreeUnused i := by
  induction cs with
  | nil => simp [Change.preserves,Follows]
  | cons c cs ih =>
    have step {a : Shape M K} (head : c.shape = some a) :
        Change.preserves (c :: cs) (.free i) (.free i) ↔
          a.keeps (.free i) (.free i) ∧ Change.preserves cs (.free i) (.free i) := by
      simp only [Change.preserves,List.filterMap_cons,head,Follows]
      constructor
      · rintro ⟨u,h,t⟩
        obtain rfl := lifted_free_source (cs.filterMap Change.shape) t
        exact ⟨h,t⟩
      · exact fun ⟨h,t⟩ => ⟨_,h,t⟩
    have cons : (∀ c' ∈ c :: cs, c'.liftedFreeUnused i) ↔
        c.liftedFreeUnused i ∧ ∀ c' ∈ cs, c'.liftedFreeUnused i := by
      simp only [List.mem_cons, forall_eq_or_imp]
    rw [cons,← ih]
    cases c
    all_goals try (change Change.preserves cs (.free i) (.free i) ↔ True ∧ _; simp)
    case affine =>
      rw [step rfl]
      exact ⟨fun h => ⟨trivial,h.2⟩,fun h => ⟨Or.inl ⟨i,rfl,rfl⟩,h.2⟩⟩
    all_goals rw [step rfl] <;> simp [Shape.keeps,InputPlace.retained,Change.liftedFreeUnused]

private theorem LiftedResidual.freeUnused {e M K M' K' : ℕ} (f : Fin K ↪o Fin K')
    {c : Change M K} {d : Change M' K'} (h : LiftedResidual e f c d) (i : Fin K)
    (unused : c.liftedFreeUnused i.val) : d.liftedFreeUnused (f i).val := by
  cases d <;> try exact True.intro
  case promotion d b q v =>
    cases c <;> try exact False.elim h
    case promotion c b' p u =>
      unfold Change.liftedFreeUnused at unused ⊢
      dsimp only at unused ⊢
      cases hp : p.residual <;> cases hq : q.residual <;>
        simp only [LiftedResidual,Residual.Shifted,hp,hq] at h <;> try exact h.elim
      · simp [InputPlace.residual]
      · simp only [hp,hq,InputPlace.residual] at unused ⊢
        rw [← h]
        intro eq
        apply unused
        exact congrArg (fun j : Fin K => InputPlace.free j.val)
          (f.injective (Fin.ext (InputPlace.free.inj eq)))

private theorem LiftedResidual.addedUnused {e M K M' K' : ℕ} (f : Fin K ↪o Fin K')
    {c : Change M K} {d : Change M' K'} (h : LiftedResidual e f c d) (i : Fin K')
    (fresh : i ∉ range f) : d.liftedFreeUnused i.val := by
  cases d <;> try exact True.intro
  case promotion d b q v =>
    cases c <;> try exact False.elim h
    case promotion c b' p u =>
      unfold Change.liftedFreeUnused
      dsimp only
      cases hp : p.residual <;> cases hq : q.residual <;>
        simp only [LiftedResidual,Residual.Shifted,hp,hq] at h <;> try exact h.elim
      · simp [InputPlace.residual]
      · rename_i a a'
        simp only [InputPlace.residual,ne_eq,InputPlace.free.injEq]
        intro eq
        exact fresh ⟨a,h.trans (Fin.ext eq).symm⟩

/-- A free input outside the free embedding is consumed by no replayed
promotion. -/
theorem LiftedResidual.preserves_added_free {e M K M' K' : ℕ} {f : Fin K ↪o Fin K'}
    {cs : List (Change M K)} {ds : List (Change M' K')}
    (pairs : List.Forall₂ (LiftedResidual e f) cs ds) (i : Fin K') (fresh : i ∉ range f) :
    Change.preserves ds (.free i.val) (.free i.val) := by
  apply (Change.lifted_preserves_free_iff ds i.val).mpr
  intro d mem
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
  have j' : j < cs.length := pairs.length_eq.symm ▸ hj
  exact ((List.forall₂_iff_get.mp pairs).2 j j' hj).addedUnused f i fresh

/-- An old free input which no old promotion consumes is consumed by no
replayed promotion. -/
theorem LiftedResidual.preserves_retained_free {e M K M' K' : ℕ} {f : Fin K ↪o Fin K'}
    {cs : List (Change M K)} {ds : List (Change M' K')}
    (pairs : List.Forall₂ (LiftedResidual e f) cs ds) (i : Fin K)
    (trace : Change.preserves cs (.free i.val) (.free i.val)) :
    Change.preserves ds (.free (f i).val) (.free (f i).val) := by
  apply (Change.lifted_preserves_free_iff ds (f i).val).mpr
  intro d mem
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
  have j' : j < cs.length := pairs.length_eq.symm ▸ hj
  exact ((List.forall₂_iff_get.mp pairs).2 j j' hj).freeUnused f i
    ((Change.lifted_preserves_free_iff cs i.val).mp trace _ (List.getElem_mem j'))

private theorem Shape.lifted_source_of_ordinary {M K : ℕ} (a : Shape M K) {u : InputPlace} {i : ℕ}
    (h : a.keeps u (.ordinary i)) : ∃ j, u = .ordinary j := by
  cases a <;> simp only [Shape.keeps] at h
  case affine =>
    rcases h with ⟨j,_,eq⟩ | ⟨_,_,eq,_,_,_⟩
    · cases eq
    · exact ⟨_,eq⟩
  case promotion => exact ⟨i,h.2.2⟩
  all_goals exact ⟨i,h.2⟩

private theorem lifted_follows_source_of_ordinary {M K : ℕ} (cs : List (Shape M K))
    {u : InputPlace} {i : ℕ} (h : Follows Shape.keeps cs u (.ordinary i)) :
    ∃ j, u = .ordinary j := by
  induction cs generalizing u with
  | nil => exact ⟨i,h⟩
  | cons c cs ih =>
    obtain ⟨v,a,b⟩ := h
    obtain ⟨j,rfl⟩ := ih b
    exact c.lifted_source_of_ordinary a

/-- If each replayed change keeps the old ordinary rows, shifted past the added
block, then so does the replayed list. -/
theorem Change.preserves_shifted_ordinary {e M K M' K' : ℕ} {cs : List (Change M K)}
    {ds : List (Change M' K')}
    (pairs : List.Forall₂ (fun c d => ∀ i j,
      Follows Shape.keeps c.shape.toList (.ordinary i) (.ordinary j) →
        Follows Shape.keeps d.shape.toList (.ordinary (e+i)) (.ordinary (e+j))) cs ds)
    {i j : ℕ} (old : Change.preserves cs (.ordinary i) (.ordinary j)) :
    Change.preserves ds (.ordinary (e+i)) (.ordinary (e+j)) := by
  induction pairs generalizing i with
  | nil =>
    change InputPlace.ordinary i = .ordinary j at old
    change InputPlace.ordinary (e+i) = .ordinary (e+j)
    obtain rfl : i = j := InputPlace.ordinary.inj old
    rfl
  | @cons c d cs ds head tail ih =>
    have left : (c :: cs).filterMap Change.shape = c.shape.toList ++ cs.filterMap Change.shape := by
      cases h : c.shape <;> simp [h]
    have right : (d :: ds).filterMap Change.shape = d.shape.toList ++ ds.filterMap Change.shape := by
      cases h : d.shape <;> simp [h]
    rw [Change.preserves,left,follows_append] at old
    obtain ⟨w,step,rest⟩ := old
    obtain ⟨u,rfl⟩ := lifted_follows_source_of_ordinary _ rest
    rw [Change.preserves,right,follows_append]
    exact ⟨_,head _ _ step,ih rest⟩

/-! ## Ordinary rows shifted past the added block -/

private inductive LiftStep where
  | unchanged
  | store
  | affine
  | passive
  | solve (arity : ℕ)
  | restrict (arity : ℕ)
  deriving DecidableEq

private def Instruction.liftStep : Instruction → LiftStep
  | .absorb _ => .store
  | .affine .. => .affine
  | .passive _ => .passive
  | .solve (n := l) .. => .solve l
  | .restrict l => .restrict l
  | _ => .unchanged

private def LiftStep.shift (e : ℕ) : LiftStep → LiftStep
  | .solve l => .solve (e+l)
  | .restrict l => .restrict (e+l)
  | s => s

private theorem LiftedInstruction.shift_step {e M K : ℕ} {i j : Instruction}
    (pair : LiftedInstruction source e M K i j) : j.liftStep = i.liftStep.shift e := by
  obtain ⟨U,V,U',V',q,pass,size,hm,hk,step,_,_⟩ := pair
  have le : U.n ≤ V.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q.ordinary
  rcases step with ⟨_,rfl,rfl⟩ | ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,rfl,rfl⟩ |
    ⟨l,L,old,new,rfl,rfl,_⟩ | ⟨l,L,q,c,c',root,idx,old,new,rfl,rfl,_⟩ |
    ⟨_,_,_,_,rfl,rfl,_,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> try rfl
  all_goals have same : L = e + l := by omega
  all_goals simp only [Instruction.liftStep,LiftStep.shift,same]

private theorem LiftedInstruction.shift_steps {e M K : ℕ} {is js : List Instruction}
    (pairs : List.Forall₂ (LiftedInstruction source e M K) is js) :
    js.map Instruction.liftStep = (is.map Instruction.liftStep).map (LiftStep.shift e) := by
  induction pairs with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons,h.shift_step,ih]

private def LiftStep.solveArity : LiftStep → Option ℕ
  | .solve l => some l
  | _ => none

private def stepBound : List LiftStep → Option ℕ
  | [.restrict l] => some l
  | .passive :: tail | .store :: .store :: tail => tail.getLast?.bind LiftStep.solveArity
  | .store :: .passive :: tail => (tail.getLast?.bind LiftStep.solveArity).map Nat.pred
  | _ => none

private def Change.liftBound {M K : ℕ} (a : Change M K) : Option ℕ :=
  stepBound (a.instructions.map Instruction.liftStep)

private def Change.liftRetains {M K : ℕ} (a : Change M K) (j : ℕ) : Prop :=
  match a with
  | .promotion _ _ p _ => .ordinary j ≠ InputPlace.residual p.residual
  | _ => True

private theorem Change.keeps_at_liftBound {M K l i j : ℕ} (c : Change M K)
    (h : c.liftBound = some l) :
    Follows Shape.keeps c.shape.toList (.ordinary i) (.ordinary j) ↔
      i < l ∧ c.liftRetains i ∧ i = j := by
  cases c <;> simp [Change.liftBound, Change.instructions, Instruction.liftStep,
    Replacement.regular, Replacement.system, Replacement.withFresh, Replacement.thickness,
    Replacement.promotion, stepBound, LiftStep.solveArity] at h
  all_goals subst l
  all_goals simp [Change.shape, follows_single, Shape.keeps, InputPlace.retained, Change.liftRetains]

private theorem Change.liftBound_shift {M K M' K' e l : ℕ} (c : Change M K) (d : Change M' K')
    (steps : d.instructions.map Instruction.liftStep =
      (c.instructions.map Instruction.liftStep).map (LiftStep.shift e))
    (h : c.liftBound = some l) : d.liftBound = some (e+l) := by
  unfold Change.liftBound at h ⊢
  rw [steps]
  cases c <;> simp [Change.instructions, Instruction.liftStep, Replacement.regular, Replacement.system,
    Replacement.withFresh, Replacement.thickness, Replacement.promotion, stepBound, LiftStep.solveArity,
    LiftStep.shift] at h ⊢ <;> omega

/-- A retained row of a replayed affine change, shifted past the added block. -/
theorem InputPlace.affine_shifted_of_retained {e l L i j : ℕ} {a b : Space l} {a' b' : Space L}
    {f : Space l ≃L[ℝ] Space l} {g : Space L ≃L[ℝ] Space L} {σ : Fin l ↪ Fin L}
    (shift : ∀ t, (σ t).val = e + t.val) (rows : RetainedAffine σ a b f a' b' g)
    (old : InputPlace.affine a b f (.ordinary i) (.ordinary j)) :
    InputPlace.affine a' b' g (.ordinary (e+i)) (.ordinary (e+j)) := by
  rcases old with ⟨_,contradiction,_⟩ | ⟨u,v,hi,hj,base,row⟩
  · cases contradiction
  obtain rfl : i = u.val := InputPlace.ordinary.inj hi
  obtain rfl : j = v.val := InputPlace.ordinary.inj hj
  have image := InputPlace.affine_row a' b' g (u := σ u) (v := σ v)
    ((rows.1 u).1.trans (base.trans (rows.1 v).2.symm)) (fun x => by
      rw [rows.2.1]
      exact DFunLike.congr_fun row (x ∘ σ))
  simpa only [shift] using image

set_option backward.isDefEq.respectTransparency false in
private theorem LiftedInstruction.shifted_affine_ordinary {e M K l L i j : ℕ}
    {a b : Space l} {a' b' : Space L} {f : Space l ≃L[ℝ] Space l} {g : Space L ≃L[ℝ] Space L}
    (pair : LiftedInstruction source e M K (.affine a b f) (.affine a' b' g))
    (old : InputPlace.affine a b f (.ordinary i) (.ordinary j)) :
    InputPlace.affine a' b' g (.ordinary (e+i)) (.ordinary (e+j)) := by
  obtain ⟨U,V,U',V',q,pass,size,hm,hk,step,_,_⟩ := pair
  rcases step with ⟨_,bad,_⟩ | ⟨u,F,v,G,readU,readV,ret⟩ | ⟨_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_,_⟩ |
    ⟨_,_,_,_,bad,_,_,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  obtain ⟨hl,ha,hb,hf⟩ := Instruction.affine.inj readU
  obtain ⟨hL,ha',hb',hg⟩ := Instruction.affine.inj readV
  rcases U with ⟨TU,MU,KU,NU,dU,GU,bU,YU,BU,HU⟩
  rcases V with ⟨TV,MV,KV,NV,dV,GV,bV,YV,BV,HV⟩
  change l = NU at hl
  change L = NV at hL
  subst NU NV
  have ea : a = bU := eq_of_heq ha
  have eb : b = u := eq_of_heq hb
  have ef : f = F := eq_of_heq hf
  have ea' : a' = bV := eq_of_heq ha'
  have eb' : b' = v := eq_of_heq hb'
  have eg : g = G := eq_of_heq hg
  have rows : RetainedAffine q.ordinary a b f a' b' g := by
    simpa only [ea,eb,ef,ea',eb',eg] using ret
  have shift (x : Fin l) : (q.ordinary x).val = e + x.val := by
    simpa only [size] using pass.1 x
  exact InputPlace.affine_shifted_of_retained shift rows old

set_option backward.isDefEq.respectTransparency false in
/-- A replayed change keeps every ordinary row of the old change, shifted past
the added block. -/
theorem LiftedRetestedChange.keeps_shifted {e M K M' K' : ℕ} {f : Fin K ↪o Fin K'}
    {c : Change M K} {d : Change M' K'} (pair : LiftedRetestedChange source e c d)
    (residual : LiftedResidual e f c d) (i j : ℕ)
    (old : Follows Shape.keeps c.shape.toList (.ordinary i) (.ordinary j)) :
    Follows Shape.keeps d.shape.toList (.ordinary (e+i)) (.ordinary (e+j)) := by
  have steps := LiftedInstruction.shift_steps pair.1
  by_cases neutral : c.shape = none
  · have other : d.shape = none := by
      have shape := pair.2.1
      cases h : d.shape <;> simp_all
    simp only [neutral,Option.toList_none,Follows] at old
    simp only [other,Option.toList_none,Follows]
    rw [InputPlace.ordinary.inj old]
  cases h : c.liftBound with
  | some l =>
    obtain ⟨inRange,notUsed,rfl⟩ := (c.keeps_at_liftBound h).mp old
    refine (d.keeps_at_liftBound (c.liftBound_shift d steps h)).mpr ⟨by omega,?_,rfl⟩
    cases d <;> try exact True.intro
    case promotion d₀ b q v =>
      cases c <;> try exact False.elim residual
      case promotion c₀ b' p u =>
        change InputPlace.ordinary (e+i) ≠ InputPlace.residual q.residual
        change InputPlace.ordinary i ≠ InputPlace.residual p.residual at notUsed
        cases hp : p.residual <;> cases hq : q.residual <;>
          simp only [LiftedResidual,Residual.Shifted,hp,hq] at residual <;> try exact residual.elim
        · rename_i r r'
          simp only [hp,InputPlace.residual] at notUsed
          simp only [InputPlace.residual,ne_eq,InputPlace.ordinary.injEq]
          intro eq
          apply notUsed
          rw [show i = r.val by omega]
        · simp [InputPlace.residual]
  | none =>
    cases c <;> simp [Change.shape,Change.liftBound,Change.instructions,Replacement.regular,
      Replacement.system,Replacement.thickness,Replacement.withFresh,Replacement.promotion,
      Instruction.liftStep,stepBound,LiftStep.solveArity] at h neutral
    case affine a b f' =>
      cases d <;> simp [Change.instructions,Replacement.regular,Replacement.system,
        Replacement.thickness,Replacement.withFresh,Replacement.promotion,Instruction.liftStep,
        LiftStep.shift] at steps
      case affine a' b' g =>
        have affinePair : LiftedInstruction source e M' K' (.affine a b f') (.affine a' b' g) := by
          have literal := pair.1
          change List.Forall₂ (LiftedInstruction source e M' K') [.affine a b f'] [.affine a' b' g] at literal
          cases literal with
          | cons step _ => exact step
        have oldRow : InputPlace.affine a b f' (.ordinary i) (.ordinary j) := by
          simpa only [Change.shape,Option.toList_some,follows_single,Shape.keeps] using old
        simpa only [Change.shape,Option.toList_some,follows_single,Shape.keeps] using
          affinePair.shifted_affine_ordinary oldRow

/-! ## The input consumed by a replayed promotion -/

/-- The pairs of a replayed list, as produced by `replayed_segment`. -/
def LiftedReplay (source : RootCertificate P A) (e : ℕ) {m k M K : ℕ} (f : Fin k ↪o Fin K)
    (c : Change m k) (d : Change M K) : Prop :=
  LiftedRetestedChange source e c d ∧ LiftedResidual e f c d ∧ LiftedPromotion f c d

namespace Segment

/-- A bounded residual of the old list is traced, shifted, through the replayed list. -/
theorem lifted_bounded_origin (B : Segment X I E) (C : Segment X J K) (q : Retention I J) {e : ℕ}
    (start : C.retention = B.retention.compose q) (positions : ∀ i, (q.ordinary i).val = e + i.val)
    (pairs : List.Forall₂ (LiftedReplay source e q.free) B.changes C.changes)
    (t i : ℕ) (origin : ∃ j ∉ range B.retention.position,
      Change.preserves (B.changes.take t) (InputPlace.ofIndex j) (.ordinary i)) :
    ∃ j ∉ range C.retention.position,
      Change.preserves (C.changes.take t) (InputPlace.ofIndex j) (.ordinary (e+i)) := by
  have rows : List.Forall₂ (fun c d => ∀ i j,
      Follows Shape.keeps c.shape.toList (.ordinary i) (.ordinary j) →
        Follows Shape.keeps d.shape.toList (.ordinary (e+i)) (.ordinary (e+j))) B.changes C.changes :=
    pairs.imp fun _ _ h => h.1.keeps_shifted h.2.1
  obtain ⟨j,fresh,trace⟩ := origin
  induction j using Fin.addCases with
  | left j =>
    rw [InputPlace.ofIndex_left] at trace
    refine ⟨Fin.castAdd J.k (q.ordinary j),?_,?_⟩
    · have place : q.position (Fin.castAdd I.k j) = Fin.castAdd J.k (q.ordinary j) := by
        simp [Retention.position]
      rw [← place,start,Retention.compose_position]
      rintro ⟨a,ha⟩
      exact fresh ⟨a,q.position_injective ha⟩
    · rw [InputPlace.ofIndex_left,positions]
      exact Change.preserves_shifted_ordinary (List.forall₂_take t rows) trace
  | right j =>
    rw [InputPlace.ofIndex_right] at trace
    obtain ⟨_,contradiction⟩ := lifted_follows_source_of_ordinary _ trace
    cases contradiction

/-- A free residual of the old list is traced through the replayed list. -/
theorem lifted_free_origin (B : Segment X I E) (C : Segment X J K) (q : Retention I J) {e : ℕ}
    (start : C.retention = B.retention.compose q)
    (pairs : List.Forall₂ (LiftedReplay source e q.free) B.changes C.changes)
    (t : ℕ) (i : Fin I.k)
    (origin : ∃ j ∉ range B.retention.position,
      Change.preserves (B.changes.take t) (InputPlace.ofIndex j) (.free i.val)) :
    ∃ j ∉ range C.retention.position,
      Change.preserves (C.changes.take t) (InputPlace.ofIndex j) (.free (q.free i).val) := by
  obtain ⟨j,fresh,trace⟩ := origin
  have shape := lifted_free_source ((B.changes.take t).filterMap Change.shape) trace
  have read : j = Fin.natAdd I.n i := by
    induction j using Fin.addCases with
    | left j => simp at shape
    | right j =>
      rw [InputPlace.ofIndex_right] at shape
      exact congrArg (Fin.natAdd I.n) (Fin.ext (InputPlace.free.inj shape))
  subst j
  refine ⟨Fin.natAdd J.n (q.free i),?_,?_⟩
  · have place : q.position (Fin.natAdd I.n i) = Fin.natAdd J.n (q.free i) := by
      simp [Retention.position]
    rw [← place,start,Retention.compose_position]
    rintro ⟨a,ha⟩
    exact fresh ⟨a,q.position_injective ha⟩
  · rw [InputPlace.ofIndex_right]
    rw [InputPlace.ofIndex_right] at trace
    exact LiftedResidual.preserves_retained_free (List.forall₂_take t (pairs.imp fun _ _ h => h.2.1)) i trace

set_option backward.isDefEq.respectTransparency false in
/-- The input consumed by a replayed promotion is an added input of its start,
traced through the replayed changes before it. -/
theorem lifted_promotion_origin (B : Segment X I E) (C : Segment X J K) (q : Retention I J) {e : ℕ}
    (start : C.retention = B.retention.compose q) (positions : ∀ i, (q.ordinary i).val = e + i.val)
    (pairs : List.Forall₂ (LiftedReplay source e q.free) B.changes C.changes)
    (valid : ∀ i c, B.changes[i]? = some c → B.validChange i c)
    {i d l d' l' : ℕ} {a : Space l} {a' : Space l'}
    {v : Promotion l I.m I.k} {v' : Promotion l' J.m J.k}
    {c : Option (PacketFormula d (l+1) I.m I.k)} {c' : Option (PacketFormula d' (l'+1) J.m J.k)}
    (old : B.changes[i]? = some (.promotion d a v c))
    (new : C.changes[i]? = some (.promotion d' a' v' c')) :
    ∃ j ∉ range C.retention.position,
      Change.preserves (C.changes.take i) (InputPlace.ofIndex j) (InputPlace.residual v'.residual) := by
  obtain ⟨ho,ro⟩ := List.getElem?_eq_some_iff.mp old
  obtain ⟨hn,rn⟩ := List.getElem?_eq_some_iff.mp new
  have left : B.changes.get ⟨i,ho⟩ = .promotion d a v c := ro
  have right : C.changes.get ⟨i,hn⟩ = .promotion d' a' v' c' := rn
  have metadata := ((List.forall₂_iff_get.mp pairs).2 i ho hn).2.1
  rw [left,right] at metadata
  have sourceOrigin := B.positions_of_valid valid old
  cases hv : v.residual <;> cases hv' : v'.residual <;>
    simp only [LiftedResidual,Residual.Shifted,hv,hv'] at metadata <;> try exact metadata.elim
  · simp only [hv,InputPlace.residual] at sourceOrigin
    simp only [InputPlace.residual,metadata]
    exact B.lifted_bounded_origin C q start positions pairs i _ sourceOrigin
  · simp only [hv,InputPlace.residual] at sourceOrigin
    simp only [InputPlace.residual,← metadata]
    exact B.lifted_free_origin C q start pairs i _ sourceOrigin

end Segment

/-! ## The tests at the first structural change -/

private theorem lifted_fin_heq {N M : ℕ} (size : N = M) {i : Fin N} {j : Fin M}
    (val : i.val = j.val) : HEq i j := by
  subst M
  exact heq_of_eq (Fin.ext val)

/-- The direct and feedback inputs of a replayed promotion are the positions of
the old ones. -/
theorem Retention.lifted_promotion_slots {U V : Endpoint source} (g : Retention U V) {e : ℕ}
    (ordinary : V.n = e + U.n) (positions : ∀ i, (g.ordinary i).val = e + i.val)
    {l l' M M' K K' : ℕ} (v : Promotion l M K) (v' : Promotion l' M' K')
    (nU : l+1 = U.n) (nV : l'+1 = V.n) (kU : K = U.k) (kV : K' = V.k)
    {f : Fin K ↪o Fin K'} (free : HEq g.free f)
    (residual : Residual.Shifted e f v.residual v'.residual) :
    ∃ (ξ z : Fin (U.n+U.k)),
      HEq ξ v.directSlot ∧ HEq z (Fin.castAdd K (Fin.last l)) ∧
      HEq (g.position ξ) v'.directSlot ∧ HEq (g.position z) (Fin.castAdd K' (Fin.last l')) := by
  subst K K'
  have sameL : l' = e + l := by omega
  subst l'
  have ef : g.free = f := eq_of_heq free
  let z := Fin.castAdd U.k (Fin.cast nU (Fin.last l))
  have hz : HEq z (Fin.castAdd U.k (Fin.last l)) := lifted_fin_heq (by omega) rfl
  have hz' : HEq (g.position z) (Fin.castAdd V.k (Fin.last (e+l))) := by
    apply lifted_fin_heq (by omega)
    simp only [z,Retention.position,Fin.addCases_left,Fin.val_castAdd,positions,Fin.val_cast,Fin.val_last]
  cases hv : v.residual <;> cases hv' : v'.residual <;>
    simp only [hv,hv',Residual.Shifted] at residual <;> try exact False.elim residual
  · rename_i i j
    let ξ := Fin.castAdd U.k (Fin.cast nU i.castSucc)
    refine ⟨ξ,z,?_,hz,?_,hz'⟩
    · apply lifted_fin_heq (by omega)
      simp [ξ,Promotion.directSlot,hv]
    · apply lifted_fin_heq (by omega)
      simp only [ξ,Retention.position,Fin.addCases_left,Fin.val_castAdd,positions,Fin.val_cast,
        Fin.val_castSucc,Promotion.directSlot,hv']
      omega
  · rename_i i j
    let ξ := Fin.natAdd U.n i
    refine ⟨ξ,z,?_,hz,?_,hz'⟩
    · apply lifted_fin_heq (by omega)
      simp [ξ,Promotion.directSlot,hv] <;> omega
    · apply lifted_fin_heq (by omega)
      simp [ξ,Retention.position,Promotion.directSlot,hv',ef,residual,nV]

/-- The bounded backgrounds which a bounded residual does not reach on the old
stage are not reached by its position on the paired stage. -/
def Retention.StageBackgrounds {E K : Endpoint source} (p : Retention E K) {X I J : Endpoint source}
    (B : Segment X I E) (C : Segment X J K) : Prop :=
  ∀ (i : ℕ) (g : Retention (B.stage i) (C.stage i)) (s : ℕ → ℕ), g.SameStage s → p.sameInsertion g →
    ∀ k ∉ range (B.stage i).F.freeNode, ∀ ξ : Fin ((B.stage i).n+(B.stage i).k),
      noBackgroundEdge (B.stage i).anchors.point (B.stage i).field.core.realDomain ξ
        (fun x => (B.stage i).field.core.realBackgroundFunction x k) →
      noBackgroundEdge (C.stage i).anchors.point (C.stage i).field.core.realDomain (g.position ξ)
        (fun x => (C.stage i).field.core.realBackgroundFunction x (g.node k))

namespace Retention.BoundaryWidthsWith

variable {p : Retention E K}

set_option backward.isDefEq.respectTransparency false in
/-- The residual chain and the two logarithmic sensitivities of a replayed
promotion at the first structural change are those of the old stage, raised. -/
theorem lifted_promotion_reference {B : Segment X I E} {C : Segment X J K}
    (widths : p.BoundaryWidthsWith B C (fun _ g => g.EdgeBackgrounds))
    (q : Retention I J) (insertion : p.sameInsertion q)
    (start : C.retention = B.retention.compose q)
    (pairs : List.Forall₂ (LiftedReplay source (K.n-E.n) q.free) B.changes C.changes)
    (calculus : Packages.FormulaPacketClosure source)
    {i d l d' l' : ℕ} {a : Space l} {a' : Space l'}
    {v : Promotion l I.m I.k} {v' : Promotion l' J.m J.k}
    {c : Option (PacketFormula d (l+1) I.m I.k)} {c' : Option (PacketFormula d' (l'+1) J.m J.k)}
    (old : B.changes[i]? = some (.promotion d a v c))
    (new : C.changes[i]? = some (.promotion d' a' v' c'))
    (ok : B.validChange i (.promotion d a v c)) :
    C.ReferenceAdmission i (.promotion d' a' v' c') := by
  have changes := pairs.imp fun _ _ h => h.1
  obtain ⟨ho,ro⟩ := List.getElem?_eq_some_iff.mp old
  obtain ⟨hn,rn⟩ := List.getElem?_eq_some_iff.mp new
  have here := (List.forall₂_iff_get.mp pairs).2 i ho hn
  have left : B.changes.get ⟨i,ho⟩ = .promotion d a v c := ro
  have right : C.changes.get ⟨i,hn⟩ = .promotion d' a' v' c' := rn
  rw [left,right] at here
  obtain ⟨_,residual,placed,_,_⟩ := here
  intro w' ξ' z' width' direct' feedback' _ first'
  have first := (B.lifted_record_boundary C changes i).2.trans first'
  obtain ⟨correction,w,ξ,z,width,direct,feedback,_,oldTests,_,_,_⟩ := ok
  obtain ⟨chain,sensitivity⟩ := oldTests first
  have head := B.head_at_own_width old (v.width.corrected c) rfl w width
  obtain ⟨g,s,same,keep,literal,edge⟩ := widths old new _ _ head rfl
  have node := keep.1.trans insertion.1.symm
  have exponent := matched_promotion_exponent B C i q g node old new w width literal
  have free := keep.2.1.trans insertion.2.1.symm
  obtain ⟨_,nU,_,kU⟩ := B.width_store_dimensions old (v.width.corrected c) rfl
  obtain ⟨_,nV,_,kV⟩ := C.width_store_dimensions new (v'.width.corrected c') rfl
  have count := keep.2.2.2
  have lower : (B.stage i).n ≤ (C.stage i).n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding g.ordinary
  have arity : (C.stage i).n = (K.n-E.n) + (B.stage i).n := by omega
  have positions (j : Fin ((B.stage i).n)) : (g.ordinary j).val = (K.n-E.n) + j.val := by
    simpa only [count] using keep.2.2.1.1 j
  have matched : Residual.Shifted (K.n-E.n) q.free v.residual v'.residual := residual
  obtain ⟨x,y,hx,hy,hx',hy'⟩ := g.lifted_promotion_slots arity positions v v' nU nV kU kV free matched
  have dx : x = ξ := eq_of_heq (hx.trans direct.symm)
  have dy : y = z := eq_of_heq (hy.trans feedback.symm)
  have dx' : g.position ξ = ξ' :=
    eq_of_heq ((heq_of_eq (congrArg g.position dx.symm)).trans (hx'.trans direct'.symm))
  have dy' : g.position z = z' :=
    eq_of_heq ((heq_of_eq (congrArg g.position dy.symm)).trans (hy'.trans feedback'.symm))
  have widthEq : g.raiseWidth w = w' := eq_of_heq (literal.trans width'.symm)
  obtain ⟨_,presence⟩ := widths.lifted_promotion_correction changes calculus old new w width correction
  refine ⟨?_,?_⟩
  · have oldFrame := (B.earlier_stage i).frame
    have newFrame := (C.earlier_stage i).frame
    have absent : ∀ j, v.residual = .bounded j →
        ∀ k, Factors.used I.F v.exponent k →
          let u := Fin.cast (congrArg (fun t : Σ m k : ℕ, FlagSignature m k => t.1) oldFrame) k
          noBackgroundEdge (B.stage i).anchors.point (B.stage i).field.core.realDomain ξ
            (fun x => (B.stage i).field.core.realBackgroundFunction x u) →
          noBackgroundEdge (C.stage i).anchors.point (C.stage i).field.core.realDomain (g.position ξ)
            (fun x => (C.stage i).field.core.realBackgroundFunction x (g.node u)) := by
      intro j bounded k used
      apply edge _ _ ξ
      exact dependent_on_frame oldFrame used.1
    have rebuilt := g.reindexed_residual_chain_on_frames q oldFrame newFrame node free placed exponent
      same B.retention w ξ chain (fun _ => absent)
    rwa [← start,widthEq,dx'] at rebuilt
  · have transported := same.raise_width_sensitivity w sensitivity
    rw [dx',dy',widthEq,presence] at transported
    exact transported

set_option backward.isDefEq.respectTransparency false in
/-- Every change of the replayed list is admitted on its own stage.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:100–175,233–269,295–332`. -/
theorem lifted_admission {B : Segment X I E} {C : Segment X J K}
    (widths : p.BoundaryWidthsWith B C (fun _ g => g.EdgeBackgrounds))
    (q : Retention I J) (insertion : p.sameInsertion q) (start : C.retention = B.retention.compose q)
    (pairs : List.Forall₂ (LiftedReplay source (K.n-E.n) q.free) B.changes C.changes)
    (valid : ∀ i c, B.changes[i]? = some c → B.validChange i c)
    (calculus : Packages.FormulaPacketClosure source) :
    ∀ i c, C.changes[i]? = some c → C.validChange i c := by
  have changes := pairs.imp fun _ _ h => h.1
  have positions (j : Fin I.n) : (q.ordinary j).val = (K.n-E.n) + j.val := by
    rw [insertion.2.2.1.1 j,insertion.2.2.2]
  intro i c' new
  have hn := (List.getElem?_eq_some_iff.mp new).1
  have ho : i < B.changes.length := pairs.length_eq.symm ▸ hn
  obtain ⟨c,old⟩ : ∃ c, B.changes[i]? = some c := ⟨_,List.getElem?_eq_getElem ho⟩
  have pair : LiftedReplay source (K.n-E.n) q.free c c' := by
    have left : B.changes.get ⟨i,ho⟩ = c := (List.getElem?_eq_some_iff.mp old).2
    have right : C.changes.get ⟨i,hn⟩ = c' := (List.getElem?_eq_some_iff.mp new).2
    have read := (List.forall₂_iff_get.mp pairs).2 i ho hn
    rwa [left,right] at read
  rcases pair.1.2.2.2.2.1 with kind | promoted
  · exact widths.lifted_nonpromotion_admission changes old new (valid i _ old) kind
  cases c' <;> try exact Bool.noConfusion (show false = true from promoted)
  case promotion d' a' v' c'' =>
    cases c <;> try exact Bool.noConfusion (show false = true from pair.1.2.2.1)
    case promotion d a v cOld =>
      have ok := valid i _ old
      obtain ⟨oldCorrection,w,_,_,width,_,_,regular,_,_⟩ := ok
      obtain ⟨correction,_⟩ := widths.lifted_promotion_correction changes calculus
        old new w width oldCorrection
      have reference := widths.lifted_promotion_reference q insertion start pairs calculus
        old new (valid i _ old)
      let width' := v'.width.corrected c''
      have head : (Change.promotion d a v cOld).instructions[0]? = some (.absorb w.formula) :=
        B.head_at_own_width old (v.width.corrected cOld) rfl w width
      obtain ⟨g,s,same,_,raised,_⟩ := widths old new w width' head rfl
      have reg' := same.raise_width_regular w regular
      obtain ⟨_,hn',_,hk'⟩ := C.width_store_dimensions new width' rfl
      obtain ⟨ξ',z',hx,hz,place⟩ := v'.slots_of_dimensions hn' hk'
      obtain ⟨j,fresh,trace⟩ := B.lifted_promotion_origin C q start positions pairs (valid) old new
      refine ⟨correction,g.raiseWidth w,ξ',z',raised,hx,hz,reg',
        reference (g.raiseWidth w) ξ' z' raised hx hz reg',j,fresh,?_⟩
      rw [place]
      exact trace

end Retention.BoundaryWidthsWith

namespace Retention.StageReceipts

variable {p : Retention E K}

/-- Every change of the replayed list is admitted on its own stage, from the
receipts of the whole paths.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:100–175,233–269,295–332`. -/
theorem lifted_admission {skip : ℕ} (receipt : p.StageReceipts skip)
    (B : Segment X I E) (C : Segment X J K) (offset : J.path.length = I.path.length + skip)
    (q : Retention I J) (insertion : p.sameInsertion q) (start : C.retention = B.retention.compose q)
    (pairs : List.Forall₂ (LiftedReplay source (K.n-E.n) q.free) B.changes C.changes)
    (valid : ∀ i c, B.changes[i]? = some c → B.validChange i c)
    (calculus : Packages.FormulaPacketClosure source) (backgrounds : p.StageBackgrounds B C) :
    ∀ i c, C.changes[i]? = some c → C.validChange i c :=
  Retention.BoundaryWidthsWith.lifted_admission
    (receipt.boundaryWidths B C offset (pairs.imp fun _ _ h => h.1)
      (extra := fun _ g => g.EdgeBackgrounds) (fun i g s same ins => backgrounds i g s same ins))
    q insertion start pairs valid calculus

end Retention.StageReceipts

#print axioms Segment.lifted_record_boundary
#print axioms Retention.StageReceipts.lifted_boundary_width
#print axioms Retention.StageReceipts.boundaryWidths
#print axioms Retention.BoundaryWidthsWith.lifted_nonpromotion_admission
#print axioms Retention.BoundaryWidthsWith.lifted_promotion_correction
#print axioms LiftedResidual.preserves_retained_free
#print axioms Change.preserves_shifted_ordinary
#print axioms InputPlace.affine_shifted_of_retained
#print axioms LiftedRetestedChange.keeps_shifted
#print axioms Segment.lifted_bounded_origin
#print axioms Segment.lifted_free_origin
#print axioms Segment.lifted_promotion_origin
#print axioms Retention.lifted_promotion_slots
#print axioms Retention.BoundaryWidthsWith.lifted_promotion_reference
#print axioms Retention.BoundaryWidthsWith.lifted_admission
#print axioms Retention.StageReceipts.lifted_admission
#print axioms LiftedResidual.preserves_added_free

end Hilbert16.CleanRoom
