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
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AlignedReplay
import Hilbert16.CleanRoom.Tools.ClosedBlocks
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompletedReferenceValidChange
import Hilbert16.CleanRoom.Tools.CompletedStageChainTransfer
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionThicknessEquation
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestedBoundaryExponent
import Hilbert16.CleanRoom.Tools.RetestedCorrectionAdmission
import Hilbert16.CleanRoom.Tools.RetestedGroupedPromotionAdmission
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RetestedInitialTestsOnCut
import Hilbert16.CleanRoom.Tools.RetestedLogSensitivity
import Hilbert16.CleanRoom.Tools.RetestedResidualChain
import Hilbert16.CleanRoom.Tools.RetestedThicknessAtBoundary
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # Admission of a prefix replayed change by change

Each change of a list replayed on a closed start is admitted on its own stage.
A quiet change needs no test. The partner of an old change is tested at the
stage comparison of their first operations: a thickness and a promotion read
the raised width there, the structural index is that of the old change since
quiet changes have no shape, and a promotion consumes the input traced, shifted
past the added block, through the partners before it.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:100–175,233–269,295–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A quiet change has no shape. -/
theorem Change.shape_of_quiet {M K : ℕ} {c : Change M K} (h : c.Quiet) : c.shape = none := by
  cases c <;> first | rfl | exact False.elim h

/-- A quiet change is admitted on every stage. -/
theorem Segment.validChange_of_quiet {X I E : Endpoint source} (C : Segment X I E) (i : ℕ)
    {c : Change I.m I.k} (h : c.Quiet) : C.validChange i c := by
  cases c <;> first | trivial | exact False.elim h

private theorem width_heq_of_store' {d n m k d' n' m' k' : ℕ}
    (w : Width d n m k) (v : Width d' n' m' k')
    (eq : Instruction.absorb w.formula = .absorb v.formula) : HEq w v := by
  obtain ⟨hd,hn,hm,hk,formula⟩ := Instruction.absorb.inj eq
  subst d' n' m' k'
  obtain ⟨γ,hγ,u⟩ := w
  obtain ⟨η,hη,v⟩ := v
  have same : u = v ∧ γ = η := by
    simpa [Width.formula] using eq_of_heq formula
  obtain ⟨rfl,rfl⟩ := same
  rfl

private theorem Shape.source_of_ordinary' {M K : ℕ} (a : Shape M K) {u : InputPlace} {i : ℕ}
    (h : a.keeps u (.ordinary i)) : ∃ j, u = .ordinary j := by
  cases a <;> simp only [Shape.keeps] at h
  case affine =>
    rcases h with ⟨j,_,eq⟩ | ⟨_,_,eq,_,_,_⟩
    · cases eq
    · exact ⟨_,eq⟩
  case promotion => exact ⟨i,h.2.2⟩
  all_goals exact ⟨i,h.2⟩

private theorem follows_source_of_ordinary' {M K : ℕ} (cs : List (Shape M K))
    {u : InputPlace} {i : ℕ} (h : Follows Shape.keeps cs u (.ordinary i)) :
    ∃ j, u = .ordinary j := by
  induction cs generalizing u with
  | nil => exact ⟨i,h⟩
  | cons c cs ih =>
    obtain ⟨v,a,b⟩ := h
    obtain ⟨j,rfl⟩ := ih b
    exact c.source_of_ordinary' a

private theorem Shape.source_of_free' {M K : ℕ} (a : Shape M K) {u : InputPlace} {i : ℕ}
    (h : a.keeps u (.free i)) : u = .free i := by
  cases a <;> simp only [Shape.keeps] at h
  case affine =>
    rcases h with ⟨j,rfl,eq⟩ | ⟨a,b,eq,h,_,_⟩
    · exact eq.symm
    · cases h
  case promotion => exact h.2.2
  all_goals exact h.2

private theorem free_source' {M K : ℕ} (cs : List (Shape M K)) {u : InputPlace} {i : ℕ}
    (h : Follows Shape.keeps cs u (.free i)) : u = .free i := by
  induction cs generalizing u with
  | nil => exact h
  | cons c cs ih =>
    obtain ⟨v,a,b⟩ := h
    rw [ih b] at a
    exact c.source_of_free' a

namespace Segment

variable {X I E J K : Endpoint source}

/-- A bounded residual of the old prefix is traced, shifted, through the
partners of its changes. -/
theorem bounded_origin_list (B : Segment X I E) (C : Segment X J K) (q : Retention I J) {e : ℕ}
    (start : C.retention = B.retention.compose q) (positions : ∀ i, (q.ordinary i).val = e + i.val)
    {t : ℕ} {zs : List (Change J.m J.k)}
    (pre : List.Forall₂ (LiftedReplay source e q.free) (B.changes.take t) zs)
    (i : ℕ) (origin : ∃ j ∉ range B.retention.position,
      Change.preserves (B.changes.take t) (InputPlace.ofIndex j) (.ordinary i)) :
    ∃ j ∉ range C.retention.position,
      Change.preserves zs (InputPlace.ofIndex j) (.ordinary (e+i)) := by
  have rows : List.Forall₂ (fun c d => ∀ i j,
      Follows Shape.keeps c.shape.toList (.ordinary i) (.ordinary j) →
        Follows Shape.keeps d.shape.toList (.ordinary (e+i)) (.ordinary (e+j))) (B.changes.take t) zs :=
    pre.imp fun _ _ h => h.1.keeps_shifted h.2.1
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
      exact Change.preserves_shifted_ordinary rows trace
  | right j =>
    rw [InputPlace.ofIndex_right] at trace
    obtain ⟨_,contradiction⟩ := follows_source_of_ordinary' _ trace
    cases contradiction

/-- A free residual of the old prefix is traced through the partners of its
changes. -/
theorem free_origin_list (B : Segment X I E) (C : Segment X J K) (q : Retention I J) {e : ℕ}
    (start : C.retention = B.retention.compose q)
    {t : ℕ} {zs : List (Change J.m J.k)}
    (pre : List.Forall₂ (LiftedReplay source e q.free) (B.changes.take t) zs) (i : Fin I.k)
    (origin : ∃ j ∉ range B.retention.position,
      Change.preserves (B.changes.take t) (InputPlace.ofIndex j) (.free i.val)) :
    ∃ j ∉ range C.retention.position,
      Change.preserves zs (InputPlace.ofIndex j) (.free (q.free i).val) := by
  obtain ⟨j,fresh,trace⟩ := origin
  have shape := free_source' ((B.changes.take t).filterMap Change.shape) trace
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
    exact LiftedResidual.preserves_retained_free (pre.imp fun _ _ h => h.2.1) i trace

set_option backward.isDefEq.respectTransparency false in
/-- The input consumed by a replayed promotion is an added input of its start,
traced through the partners of the old changes before it. -/
theorem promotion_origin_list (B : Segment X I E) (C : Segment X J K) (q : Retention I J) {e : ℕ}
    (start : C.retention = B.retention.compose q) (positions : ∀ i, (q.ordinary i).val = e + i.val)
    (valid : ∀ i c, B.changes[i]? = some c → B.validChange i c)
    {zs : List (Change J.m J.k)} {i d l d' l' : ℕ} {a : Space l} {a' : Space l'}
    {v : Promotion l I.m I.k} {v' : Promotion l' J.m J.k}
    {c : Option (PacketFormula d (l+1) I.m I.k)} {c' : Option (PacketFormula d' (l'+1) J.m J.k)}
    (pre : List.Forall₂ (LiftedReplay source e q.free) (B.changes.take i) zs)
    (old : B.changes[i]? = some (.promotion d a v c))
    (pair : LiftedReplay source e q.free (.promotion d a v c) (.promotion d' a' v' c')) :
    ∃ j ∉ range C.retention.position,
      Change.preserves zs (InputPlace.ofIndex j) (InputPlace.residual v'.residual) := by
  have metadata := pair.2.1
  have sourceOrigin := B.positions_of_valid valid old
  cases hv : v.residual <;> cases hv' : v'.residual <;>
    simp only [LiftedResidual,Residual.Shifted,hv,hv'] at metadata <;> try exact metadata.elim
  · simp only [hv,InputPlace.residual] at sourceOrigin
    simp only [InputPlace.residual,metadata]
    exact bounded_origin_list B C q start positions pre _ sourceOrigin
  · simp only [hv,InputPlace.residual] at sourceOrigin
    simp only [InputPlace.residual,← metadata]
    exact free_origin_list B C q start pre _ sourceOrigin

end Segment

namespace Retention

/-- A store paired with a store raises the stored width. -/
theorem step_absorb_raise {U V : Endpoint source} (g : Retention U V) (w : StageWidth U)
    {d n' m' k' : ℕ} (v : Width d n' m' k') (step : g.step (.absorb w.formula) (.absorb v.formula)) :
    HEq (g.raiseWidth w) v := by
  rcases step with ⟨f,eq,read⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  have hf : w.formula = f := eq_of_heq (Instruction.absorb.inj eq).2.2.2.2
  subst f
  exact width_heq_of_store' _ _ ((congrArg Instruction.absorb (g.raise_width_formula w)).symm.trans read.symm)

/-- The bounded backgrounds which a bounded residual does not reach on an old
stage are not reached by its position on the stage of the partner. -/
def StageBackgroundsAlong {E K : Endpoint source} (p : Retention E K) {X I J : Endpoint source}
    (B : Segment X I E) (C : Segment X J K) (σ : ℕ → ℕ) : Prop :=
  ∀ (i : ℕ) (g : Retention (B.stage i) (C.stage (σ i))) (s : ℕ → ℕ), g.Closed s → g.SameStage s →
    p.sameInsertion g →
    ∀ k ∉ range (B.stage i).F.freeNode, ∀ ξ : Fin ((B.stage i).n+(B.stage i).k),
      noBackgroundEdge (B.stage i).anchors.point (B.stage i).field.core.realDomain ξ
        (fun x => (B.stage i).field.core.realBackgroundFunction x k) →
      noBackgroundEdge (C.stage (σ i)).anchors.point (C.stage (σ i)).field.core.realDomain (g.position ξ)
        (fun x => (C.stage (σ i)).field.core.realBackgroundFunction x (g.node k))

private def liftedCorrection' {d n m k : ℕ} (unit : PacketFormula d n m k) :
    Option (PacketFormula d n m k) :=
  match unit with
  | .mul _ f => some f
  | _ => none

private theorem read_correction' {d l M K : ℕ} (v : Promotion l M K)
    (c : Option (PacketFormula d (l+1) M K)) :
    liftedCorrection' (v.width.corrected c).unit = c := by
  cases c <;> rfl

private theorem read_raised' {U V : Endpoint source} (g : Retention U V) (v : StageWidth U) :
    liftedCorrection' (g.raiseWidth v).unit = (liftedCorrection' v.unit).map g.raise := by
  change liftedCorrection' (g.raise v.unit) = (liftedCorrection' v.unit).map g.raise
  generalize v.unit = unit
  cases unit <;> rfl

private theorem correction_of_same' {U : Endpoint source} (w : StageWidth U) {d N M K : ℕ}
    (v : Width d N M K) (dims : d = U.d+1 ∧ N = U.n ∧ M = U.m ∧ K = U.k)
    (same : HEq w v) :
    (Correction U (liftedCorrection' w.unit) ↔ Correction U (liftedCorrection' v.unit)) ∧
      (liftedCorrection' w.unit).isSome = (liftedCorrection' v.unit).isSome := by
  obtain ⟨hd,hN,hM,hK⟩ := dims
  subst d N M K
  rw [eq_of_heq same]
  exact ⟨Iff.rfl,rfl⟩

variable {X I E J K : Endpoint source} {p : Retention E K} {s : ℕ → ℕ} {q : Retention I J}
  {B : Segment X I E} {C : Segment X J K} {σ : ℕ → ℕ}

/-- The comparison of the stages at a pair of operations of an old change and
its partner. -/
theorem ReplayedAlong.receipt (rep : p.ReplayedAlong s q B C σ) {i : ℕ} (hi : i < B.changes.length)
    {r : ℕ} (hr : r < B.changes[i].instructions.length) :
    ∃ (g : Retention (E.atStep (B.boundary i + r)) (K.atStep (C.boundary (σ i) + r))) (t : ℕ → ℕ),
      g.SameStage t ∧ p.sameInsertion g ∧
      (∀ a b, E.instructions[B.boundary i + r]? = some a →
        K.instructions[C.boundary (σ i) + r]? = some b → g.step a b) ∧ g.Closed t := by
  obtain ⟨_, _, rel, _, _⟩ := rep
  obtain ⟨_, _, atR⟩ := rel i hi
  obtain ⟨x, y, hx, hy, g, t, cl, _, st, _⟩ := atR r hr
  have ex : E.atStep (B.boundary i + r) = x.before := by simp [Endpoint.atStep, hx]
  have ey : K.atStep (C.boundary (σ i) + r) = y.before := by simp [Endpoint.atStep, hy]
  have ix : E.instructions[B.boundary i + r]? = some x.instruction := by
    rw [Endpoint.instructions, List.getElem?_map, hx]
    rfl
  have iy : K.instructions[C.boundary (σ i) + r]? = some y.instruction := by
    rw [Endpoint.instructions, List.getElem?_map, hy]
    rfl
  rw [ex, ey]
  refine ⟨g, t, st.1, st.2.1, fun a b ha hb => ?_, cl⟩
  rw [ix] at ha
  rw [iy] at hb
  cases ha
  cases hb
  exact st.2.2.1

set_option backward.isDefEq.respectTransparency false in
/-- The stage comparison at the first stores of an old change and its partner
raises the stored width. -/
theorem ReplayedAlong.head_width (rep : p.ReplayedAlong s q B C σ) {i : ℕ}
    {c : Change I.m I.k} {c' : Change J.m J.k}
    (old : B.changes[i]? = some c) (new : C.changes[σ i]? = some c')
    (w : StageWidth (B.stage i)) {d n' M' K' : ℕ} (v : Width d n' M' K')
    (head : c.instructions[0]? = some (.absorb w.formula))
    (head' : c'.instructions[0]? = some (.absorb v.formula)) :
    ∃ (g : Retention (B.stage i) (C.stage (σ i))) (t : ℕ → ℕ),
      g.SameStage t ∧ p.sameInsertion g ∧ HEq (g.raiseWidth w) v ∧ g.Closed t := by
  obtain ⟨hi, ro⟩ := List.getElem?_eq_some_iff.mp old
  have pos : 0 < c.instructions.length := (List.getElem?_eq_some_iff.mp head).1
  have pos' : 0 < c'.instructions.length := (List.getElem?_eq_some_iff.mp head').1
  have hr : 0 < B.changes[i].instructions.length := by rw [ro]; exact pos
  obtain ⟨g, t, same, ins, step, cl⟩ := rep.receipt hi hr
  have oldStore : E.instructions[B.boundary i + 0]? = some (.absorb w.formula) := by
    rw [Nat.add_zero, B.instruction_inside old le_rfl (by rw [B.boundary_succ old]; omega), Nat.sub_self]
    exact head
  have newStore : K.instructions[C.boundary (σ i) + 0]? = some (.absorb v.formula) := by
    rw [Nat.add_zero, C.instruction_inside new le_rfl (by rw [C.boundary_succ new]; omega), Nat.sub_self]
    exact head'
  exact ⟨g, t, same, ins, step_absorb_raise g w v (step _ _ oldStore newStore), cl⟩

/-- The partner of an old change has the same structural index. -/
theorem ReplayedAlong.structural (rep : p.ReplayedAlong s q B C σ) {i : ℕ} (hi : i ≤ B.changes.length) :
    B.structuralIndex i = C.structuralIndex (σ i) :=
  (rep.2.2.2.1 i hi).filterMap_length Change.shape Change.shape (fun _ _ h => h.1.2.1)
    (fun _ h => Change.shape_of_quiet h)

/-- The partners of the old changes before an old change read the traces of the
replayed changes before its partner. -/
theorem ReplayedAlong.partners (rep : p.ReplayedAlong s q B C σ) {i : ℕ} (hi : i ≤ B.changes.length) :
    ∃ zs : List (Change J.m J.k),
      List.Forall₂ (LiftedReplay source (K.n-E.n) q.free) (B.changes.take i) zs ∧
      ∀ u v, Change.preserves (C.changes.take (σ i)) u v ↔ Change.preserves zs u v := by
  obtain ⟨zs, fa, eq⟩ := (rep.2.2.2.1 i hi).subsequence
  refine ⟨zs, fa, fun u v => ?_⟩
  unfold Change.preserves
  rw [eq Change.shape fun _ h => Change.shape_of_quiet h]

set_option backward.isDefEq.respectTransparency false in
/-- A thickness partner is admitted: its width is the raised regular width of
the old stage. -/
theorem ReplayedAlong.nonpromotion_admission (rep : p.ReplayedAlong s q B C σ) {i : ℕ}
    {c : Change I.m I.k} {c' : Change J.m J.k}
    (old : B.changes[i]? = some c) (new : C.changes[σ i]? = some c')
    (valid : B.validChange i c) (paired : LiftedReplay source (K.n-E.n) q.free c c')
    (kind : c'.StructuralOrThickness) : C.validChange (σ i) c' := by
  cases c' <;> try exact True.intro
  case scaling => exact False.elim kind
  case promotion => exact False.elim kind
  case thickness b u v =>
    have nonstructural : ¬ c.Structural := fun test => paired.1.2.2.2.1.mp test
    have transfer {d N M K : ℕ} (width : Width d N M K)
        (head : c.instructions[0]? = some (.absorb width.formula))
        (w : StageWidth (B.stage i)) (same : HEq w width) (reg : w.Regular (B.stage i)) :
        C.validChange (σ i) (.thickness b u v) := by
      obtain ⟨g,_,stage,_,raised,_⟩ := rep.head_width old new w v.width
        (B.head_at_own_width old width head w same) rfl
      exact ⟨g.raiseWidth w,raised,stage.raise_width_regular w reg⟩
    cases c <;> try exact False.elim (nonstructural trivial)
    case promotion => exact False.elim (Bool.noConfusion (show true = false from paired.1.2.2.1))
    case thickness a z t =>
      obtain ⟨w,same,reg⟩ := valid
      exact transfer t.width rfl w same reg
    case scaling d a z ν strict l positive correction =>
      rename_i N
      obtain ⟨_,w,same,reg,_⟩ := valid
      let raw : Width d (N+1) I.m I.k := ⟨ν,strict,.const 1⟩
      exact transfer (raw.corrected correction) rfl w same reg

set_option backward.isDefEq.respectTransparency false in
/-- The correction of a replayed promotion is the raised correction; it keeps
its unit limiting germs. -/
theorem ReplayedAlong.promotion_correction (rep : p.ReplayedAlong s q B C σ)
    (calculus : Packages.FormulaPacketClosure source)
    {i d l d' l' : ℕ} {a : Space l} {a' : Space l'}
    {v : Promotion l I.m I.k} {v' : Promotion l' J.m J.k}
    {c : Option (PacketFormula d (l+1) I.m I.k)} {c' : Option (PacketFormula d' (l'+1) J.m J.k)}
    (old : B.changes[i]? = some (.promotion d a v c))
    (new : C.changes[σ i]? = some (.promotion d' a' v' c'))
    (w : StageWidth (B.stage i)) (width : HEq w (v.width.corrected c))
    (test : Correction (B.stage i) c) :
    Correction (C.stage (σ i)) c' ∧ c.isSome = c'.isSome := by
  have sourceDims := B.width_store_dimensions old (v.width.corrected c) rfl
  have targetDims := C.width_store_dimensions new (v'.width.corrected c') rfl
  have head := B.head_at_own_width old (v.width.corrected c) rfl w width
  obtain ⟨g,_,same,_,raised,_⟩ := rep.head_width old new _ _ head rfl
  have ⟨oldTest,oldPresent⟩ := correction_of_same' w (v.width.corrected c) sourceDims width
  have ⟨newTest,newPresent⟩ :=
    correction_of_same' (g.raiseWidth w) (v'.width.corrected c') targetDims raised
  rw [read_correction' v c] at oldTest oldPresent
  rw [read_correction' v' c',read_raised' g w] at newTest newPresent
  refine ⟨newTest.mp (same.raise_correction calculus _ (oldTest.mpr test)),?_⟩
  rw [Option.isSome_map] at newPresent
  exact oldPresent.symm.trans newPresent

set_option backward.isDefEq.respectTransparency false in
/-- The residual chain and the two logarithmic sensitivities of a replayed
promotion at the first structural change are those of the old stage, raised. -/
theorem ReplayedAlong.promotion_reference (rep : p.ReplayedAlong s q B C σ) {i : ℕ}
    (hi : i ≤ B.changes.length) (insertion : p.sameInsertion q)
    (start : C.retention = B.retention.compose q)
    (calculus : Packages.FormulaPacketClosure source) (backgrounds : p.StageBackgroundsAlong B C σ)
    {d l d' l' : ℕ} {a : Space l} {a' : Space l'}
    {v : Promotion l I.m I.k} {v' : Promotion l' J.m J.k}
    {c : Option (PacketFormula d (l+1) I.m I.k)} {c' : Option (PacketFormula d' (l'+1) J.m J.k)}
    (old : B.changes[i]? = some (.promotion d a v c))
    (new : C.changes[σ i]? = some (.promotion d' a' v' c'))
    (pair : LiftedReplay source (K.n-E.n) q.free (.promotion d a v c) (.promotion d' a' v' c'))
    (ok : B.validChange i (.promotion d a v c)) :
    C.ReferenceAdmission (σ i) (.promotion d' a' v' c') := by
  obtain ⟨_,residual,placed,_,_⟩ := pair
  intro w' ξ' z' width' direct' feedback' _ first'
  have first := (rep.structural hi).trans first'
  obtain ⟨correction,w,ξ,z,width,direct,feedback,_,oldTests,_,_,_⟩ := ok
  obtain ⟨chain,sensitivity⟩ := oldTests first
  have head := B.head_at_own_width old (v.width.corrected c) rfl w width
  obtain ⟨g,t,same,keep,literal,cl⟩ := rep.head_width old new _ _ head rfl
  have node := keep.1.trans insertion.1.symm
  have exponent := matched_promotion_exponent_at B C i (σ i) q g node old new w width literal
  have free := keep.2.1.trans insertion.2.1.symm
  obtain ⟨_,nU,_,kU⟩ := B.width_store_dimensions old (v.width.corrected c) rfl
  obtain ⟨_,nV,_,kV⟩ := C.width_store_dimensions new (v'.width.corrected c') rfl
  have count := keep.2.2.2
  have lower : (B.stage i).n ≤ (C.stage (σ i)).n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding g.ordinary
  have arity : (C.stage (σ i)).n = (K.n-E.n) + (B.stage i).n := by omega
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
  obtain ⟨_,presence⟩ := rep.promotion_correction calculus old new w width correction
  refine ⟨?_,?_⟩
  · have oldFrame := (B.earlier_stage i).frame
    have newFrame := (C.earlier_stage (σ i)).frame
    have absent : ∀ j, v.residual = .bounded j →
        ∀ k, Factors.used I.F v.exponent k →
          let u := Fin.cast (congrArg (fun t : Σ m k : ℕ, FlagSignature m k => t.1) oldFrame) k
          noBackgroundEdge (B.stage i).anchors.point (B.stage i).field.core.realDomain ξ
            (fun x => (B.stage i).field.core.realBackgroundFunction x u) →
          noBackgroundEdge (C.stage (σ i)).anchors.point (C.stage (σ i)).field.core.realDomain
            (g.position ξ) (fun x => (C.stage (σ i)).field.core.realBackgroundFunction x (g.node u)) := by
      intro j bounded k used
      apply backgrounds i g t cl same keep _ _ ξ
      exact dependent_on_frame oldFrame used.1
    have rebuilt := g.reindexed_residual_chain_on_frames q oldFrame newFrame node free placed exponent
      same B.retention w ξ chain (fun _ => absent)
    rwa [← start,widthEq,dx'] at rebuilt
  · have transported := same.raise_width_sensitivity w sensitivity
    rw [dx',dy',widthEq,presence] at transported
    exact transported

set_option backward.isDefEq.respectTransparency false in
/-- Every change of a list replayed on a closed start is admitted on its own
stage. Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:100–175,233–269,295–332`. -/
theorem ReplayedAlong.admission (rep : p.ReplayedAlong s q B C σ)
    (insertion : p.sameInsertion q) (start : C.retention = B.retention.compose q)
    (valid : ∀ i c, B.changes[i]? = some c → B.validChange i c)
    (calculus : Packages.FormulaPacketClosure source) (backgrounds : p.StageBackgroundsAlong B C σ) :
    ∀ j c, C.changes[j]? = some c → C.validChange j c := by
  have positions (l : Fin I.n) : (q.ordinary l).val = (K.n-E.n) + l.val := by
    rw [insertion.2.2.1.1 l,insertion.2.2.2]
  intro j c' new
  by_cases partner : ∃ i < B.changes.length, σ i = j
  · obtain ⟨i, hi, rfl⟩ := partner
    obtain ⟨_, pair₀, _⟩ := rep.2.2.1 i hi
    obtain ⟨c, old⟩ : ∃ c, B.changes[i]? = some c := ⟨_, List.getElem?_eq_getElem hi⟩
    have pair : LiftedReplay source (K.n-E.n) q.free c c' := by
      have l : B.changes[i] = c := (List.getElem?_eq_some_iff.mp old).2
      have r : C.changes[σ i] = c' := (List.getElem?_eq_some_iff.mp new).2
      rw [← l, ← r]
      exact pair₀
    rcases pair.1.2.2.2.2.1 with kind | promoted
    · exact rep.nonpromotion_admission old new (valid i _ old) pair kind
    cases c' <;> try exact Bool.noConfusion (show false = true from promoted)
    case promotion d' a' v' c'' =>
      cases c <;> try exact Bool.noConfusion (show false = true from pair.1.2.2.1)
      case promotion d a v cOld =>
        have ok := valid i _ old
        obtain ⟨oldCorrection,w,_,_,width,_,_,regular,_,_⟩ := ok
        obtain ⟨correction,_⟩ := rep.promotion_correction calculus old new w width oldCorrection
        have reference := rep.promotion_reference hi.le insertion start calculus backgrounds old new pair
          (valid i _ old)
        let width' := v'.width.corrected c''
        have head : (Change.promotion d a v cOld).instructions[0]? = some (.absorb w.formula) :=
          B.head_at_own_width old (v.width.corrected cOld) rfl w width
        obtain ⟨g,_,same,_,raised,_⟩ := rep.head_width old new w width' head rfl
        have reg' := same.raise_width_regular w regular
        obtain ⟨_,hn',_,hk'⟩ := C.width_store_dimensions new width' rfl
        obtain ⟨ξ',z',hx,hz,place⟩ := v'.slots_of_dimensions hn' hk'
        obtain ⟨zs, pre, iff⟩ := rep.partners hi.le
        obtain ⟨l,fresh,trace⟩ := Segment.promotion_origin_list B C q start positions valid pre old pair
        refine ⟨correction,g.raiseWidth w,ξ',z',raised,hx,hz,reg',
          reference (g.raiseWidth w) ξ' z' raised hx hz reg',l,fresh,?_⟩
        rw [place, iff]
        exact trace
  · push_neg at partner
    have hj := (List.getElem?_eq_some_iff.mp new).1
    obtain ⟨quiet, _⟩ := rep.2.2.2.2 j hj partner
    have r : C.changes[j] = c' := (List.getElem?_eq_some_iff.mp new).2
    rw [r] at quiet
    exact C.validChange_of_quiet j quiet

/-- Every change of a list replayed on a closed start is admitted on its own
stage, given the backgrounds of the paired stages. -/
theorem ReplayedBy.admission (rep : p.ReplayedBy s q B C) (insertion : p.sameInsertion q)
    (start : C.retention = B.retention.compose q)
    (valid : ∀ i c, B.changes[i]? = some c → B.validChange i c)
    (calculus : Packages.FormulaPacketClosure source)
    (backgrounds : ∀ σ, p.ReplayedAlong s q B C σ → p.StageBackgroundsAlong B C σ) :
    ∀ j c, C.changes[j]? = some c → C.validChange j c := by
  obtain ⟨σ, along⟩ := rep
  exact along.admission insertion start valid calculus (backgrounds σ along)

#print axioms Change.shape_of_quiet
#print axioms Segment.validChange_of_quiet
#print axioms Segment.bounded_origin_list
#print axioms Segment.free_origin_list
#print axioms Segment.promotion_origin_list
#print axioms Retention.step_absorb_raise
#print axioms Retention.ReplayedAlong.receipt
#print axioms Retention.ReplayedAlong.head_width
#print axioms Retention.ReplayedAlong.structural
#print axioms Retention.ReplayedAlong.partners
#print axioms Retention.ReplayedAlong.nonpromotion_admission
#print axioms Retention.ReplayedAlong.promotion_correction
#print axioms Retention.ReplayedAlong.promotion_reference
#print axioms Retention.ReplayedAlong.admission
#print axioms Retention.ReplayedBy.admission

end Retention

end Hilbert16.CleanRoom
