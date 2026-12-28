import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Through
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The three assertions of simultaneous elimination

An active chart is a stage already reached by a finite history. Its
distinguished positive expression is one slot. New charts extend this
actual calculation, possibly after its revalidation on a larger flag.
The numerical floor does not become an input until the active flag
additions and reference values have been chosen.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I V J E : Endpoint source}

/-- Visibility relative to the selected numerical floor, before any
realization on a chart. Source: `05-elimination.tex:593–605`. -/
def Visible (δ : NumericalWidth) (v : ℕ → ℝ) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ᶠ a in atTop, δ.value a ^ K ≤ |v a|

def Endpoint.samples (X : Endpoint source) (i : Fin (X.d + 1)) : ℕ → ℝ :=
  (X.slots i).value ∘ X.anchors.point

/-- An exact restriction may lower the ordinary dimension. The old
free coordinates are retained by the actual map of the suffix. Exact
hits compose when the preceding chart already hits the original input.
Source: `05-elimination.tex:623–626,723–726,1098–1125`. -/
def ExactOutput (X : Endpoint source) (i : Fin (X.d + 1)) : Prop :=
  Reached source fun I => Reached source fun E =>
    ∃ (C : Segment X I E) (hits : C.Hits),
      (∀ j c, C.changes[j]? = some c → C.validChange j c) ∧
      E.n ≤ X.n ∧ (E.slots (C.outputSlot i hits.slots)).core.tree.array.IsZero ∧
      (X.history.Through → E.history.Through) ∧ C.retention.LiteralStart C.clock

/-- The selected coefficient of the division is nonzero at the actual
limiting point. Its real anchor values converge to that value.
Source: `05-elimination.tex:627–635,687–705`. -/
def Endpoint.UnitAt (E : Endpoint source) (i : Fin (E.d + 1)) : Prop :=
  ∃ (nz : ¬ (E.slots i).core.tree.array.IsZero)
    (ok : (E.history.packet (E.division i nz)).isSome),
    let R := (E.history.packet (E.division i nz)).get ok
    R.Positive ∧ ∀ sign,
      let c := Germ.value ((R.core.tree.array sign).coeff 0 : Germ (𝓝 E.b) ℂ)
      c ≠ 0 ∧ Tendsto (fun a => (R.value (E.anchors.point a) : ℂ)) atTop (𝓝 c)

/-- The normalized unit is computed with the leading monomial
of the transported slot. Power bounds are in the size of the
distinguished field at the exact original hit.
Source: `05-elimination.tex:627–635,687–708`. -/
def VisibleOutput (X : Endpoint source) (i : Fin (X.d + 1)) : Prop :=
  Reached source fun I => Reached source fun E =>
    ∃ (C : Segment X I E) (r : ℕ) (L : Layout C 0 r) (ok : L.Regular),
      E.UnitAt (C.outputSlot i ok.1.slots) ∧
      ∀ order : ℕ, ∃ D : PrefixData I,
        L.Controlled D (fun a => min 1 |X.samples i (C.clock a)|) order none

/-- Formula storage and domain restrictions may precede the first
pending coordinate change. At this change the width is the realized
floor pulled back through the completed prefix.
Source: `05-elimination.tex:653–659,870–898,970–982`. -/
def PendingFloor (C : Segment X J E) (w : StageWidth J) (start : ℕ) : Prop :=
  ((C.changes.drop start).filterMap Change.shape = []) ∨
  ∃ (j : ℕ) (d l : ℕ) (b : Space l) (u : Space 1) (floor : ThicknessFloor d l J.m J.k),
    start ≤ j ∧ C.structuralIndex j = C.structuralIndex start ∧
    C.changes[j]? = some (.thickness b u floor) ∧
    ∃ (h : J.Earlier (C.stage j)) (v : StageWidth (C.stage j)),
      HEq v floor.width ∧ EqOn (v.current (C.stage j))
        (w.current J ∘ J.inputAt (C.stage j) h) (C.stage j).field.core.realDomain ∧
      u = 0 ∧ ∃ dim : (C.stage j).n = l + 1,
        Tendsto (fun a =>
          let z := (C.stage j).anchors.point a
          z (Fin.castAdd (C.stage j).k (Fin.cast dim.symm (Fin.last l))) /
            v.current (C.stage j) z ^ floor.power) atTop (𝓝 0)

/-- The actual changes between the completed active block and the
next pending coordinate change may store scalar formulas, select
anchors, and restrict their room. They introduce no structural
shape and do not adjust the references.
Source: `05-elimination.tex:653–659,870–898`. -/
def Segment.QuietPrelude (C : Segment X J E) (start finish : ℕ) : Prop :=
  start ≤ finish ∧ finish ≤ C.changes.length ∧
  ∀ c ∈ (C.changes.drop start).take (finish - start), c.shape = none ∧ c ≠ .adjust

/-- The prelude may be empty at a completed boundary. -/
theorem Segment.QuietPrelude.refl {C : Segment X J E} {start : ℕ}
    (bound : start ≤ C.changes.length) : C.QuietPrelude start start := by
  refine ⟨le_rfl, bound, ?_⟩
  simp

/-- A quiet prelude changes the chronological start of the pending
list without changing any of its structural entries. -/
theorem Segment.QuietPrelude.pending_shapes {C : Segment X J E} {start finish : ℕ}
    (h : C.QuietPrelude start finish) :
    ((C.changes.drop start).filterMap Change.shape) =
      ((C.changes.drop finish).filterMap Change.shape) := by
  let before := (C.changes.drop start).take (finish - start)
  have empty : before.filterMap Change.shape = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro sh mem
    obtain ⟨c, hc, eq⟩ := List.mem_filterMap.mp mem
    rw [(h.2.2 c hc).1] at eq
    contradiction
  have tail : (C.changes.drop start).drop (finish - start) = C.changes.drop finish := by
    rw [List.drop_drop]
    congr 1
    have := h.1
    omega
  have split : before ++ C.changes.drop finish = C.changes.drop start := by
    change (C.changes.drop start).take (finish - start) ++ C.changes.drop finish = _
    rw [← tail, List.take_append_drop]
  rw [← split, List.filterMap_append, empty, List.nil_append]

/-- Keep the completed active part of the list. Its revalidation
uses the same operations on the expanded flag, and that actual
prefix occurs before the pending suffix of the new history. The
completed part ends at the position `start` of the new list: the
length of the block, or one more when the new list first stores the
unit of its width, as a realization may store a width.
Source: `05-elimination.tex:598–605,653–659,803–816,963–982,1009–1015`. -/
def KeepsActive (B : Segment X I V) (plan : List (PendingStep I.m I.k))
    (p : Retention I J) (s : ℕ → ℕ)
    (w : StageWidth J) (C : Segment X J E) (start : ℕ := B.changes.length) : Prop :=
  C.clock = B.clock ∘ s ∧
  (∀ i, C.retention.node i = p.node (B.retention.node i)) ∧
  (∀ i, C.retention.free i = p.free (B.retention.free i)) ∧
  (∀ i, C.retention.ordinary i = p.ordinary (B.retention.ordinary i)) ∧
  (∀ i, C.retention.slot i = p.slot (B.retention.slot i)) ∧
  Reached source fun K =>
    J.Earlier K ∧ K.Earlier E ∧
    ∃ (g : Retention V K) (sub : ℕ → ℕ),
      g.Starts sub ∧ HEq g.node p.node ∧ HEq g.free p.free ∧
      (∀ j : Fin (I.d+1), (g.slot (Fin.castLE (Nat.succ_le_succ B.earlier.d_le) j)).val = (p.slot j).val) ∧
      K = C.stage start ∧
      ∃ finish : ℕ, C.QuietPrelude start finish ∧
        List.Forall₂ (PendingStep.permits p w) plan
          ((C.changes.drop finish).filterMap Change.shape) ∧
        PendingFloor C w finish

/-- The active reference records are chosen at the completed hits.
Source: `05-elimination.tex:388–401,636–649,836–845,1009–1012`. -/
def Segment.ReferenceAligned (B : Segment X I V) : Prop :=
  ∀ᶠ a in atTop, I.inputAt V B.earlier (V.anchors.point a) =
    I.anchors.point (I.indexAt V B.earlier a)

/-- The prescribed exogenous reference values are fixed at the actual
selected hit. Source: `05-elimination.tex:84–98,383–401,836–858`. -/
def Layout.ExogenousAnchorsKept {C : Segment X J E} (L : Layout C e r) : Prop :=
  ∀ᶠ a in atTop, ∀ j, C.atStart (E.anchors.point a) (L.exogenous j) =
    J.anchors.point (J.indexAt E C.earlier a) (L.exogenous j)

/-- The exogenous inputs are precisely the new slots of this
realization. At fixed physical inputs their inverse record derivatives
are power small on a fixed power-sized image neighborhood. The records
are measured against the references at the exact hit of the completed
block, matched by the original input index.
Source: `05-elimination.tex:84–98,636–673,678–679,943–968,1009`. -/
def MeasuredMember (i : Fin (X.d + 1)) (B : Segment X I V)
    (plan : List (PendingStep I.m I.k))
    (refs : Fin r ↪ Fin (I.n + I.k)) (p : Retention I J) (s : ℕ → ℕ)
    (w : StageWidth J) (M order accuracy : ℕ) (D : PrefixData J)
    (C : Segment X J E) (L : Layout C e r) (start : ℕ := B.changes.length) : Prop :=
  let ρ := w.current J ∘ J.anchors.point
  ∃ ok : L.Regular,
    KeepsActive B plan p s w C start ∧
    L.consumes ∧
    (∀ i, L.records i = p.position (refs i)) ∧
    (∀ j, j ∈ range L.exogenous ↔ j ∉ range p.position) ∧
    (∀ x ∈ E.field.core.realDomain,
      let r := w.current J (C.atStart x)
      0 < r ∧ |(E.slots (C.outputSlot i ok.1.slots)).value x| ≤ r ^ M) ∧
    L.Controlled D ρ order (some accuracy) ∧
    L.ExogenousAnchorsKept ∧
    ∃ v : ℕ → ℕ, (∀ᶠ a in atTop, V.index (v a) = E.index a) ∧
      L.RecordError (ρ ∘ J.indexAt E C.earlier)
        (fun a j => I.inputAt V B.earlier (V.anchors.point (v a)) (refs j)) accuracy

/-- Fix the chart, realized width and both the lower and lifted
profiles for one lower call after the inherited floor and before any request
for record accuracy. Source: `05-elimination.tex:878–909,970–982`. -/
structure CenterRequest (c : ActiveCenter source) where
  chart : Endpoint source
  retention : Retention c.augmented chart
  clock : ℕ → ℕ
  initial : retention.Starts clock
  width : StageWidth chart
  regular : width.Regular chart
  fieldTolerance : ℕ
  order : ℕ
  profile : PrefixData chart
  liftedStart : Endpoint source
  liftedProfile : PrefixData liftedStart
  powers : ℕ → ℕ
  trials : ℕ → ℕ

/-- The order and identity of all active centers were selected
before realization. The exponents for these calls are chosen
together, before requesting a member of any of the families.
Source: `05-elimination.tex:649–673,878–909`. -/
inductive CenterRequests : List (ActiveCenter source) → Type 1 where
  | nil : CenterRequests []
  | cons {c : ActiveCenter source} {cs : List (ActiveCenter source)}
      (head : CenterRequest c) (tail : CenterRequests cs) : CenterRequests (c :: cs)

/-- Each outstanding thickness lifts a quantitative member of
the corresponding center family. Its distinguished slot is the
stored even sum, its references were already chosen, and its
record precision can increase to pay the fixed losses. The width
passes to the center by the actual zero section.
Source: `05-elimination.tex:636–673,731–748,870–929,943–982,1009–1015`. -/
def NestedReplay : ∀ {cs : List (ActiveCenter source)}, CenterRequests cs →
    ℕ → ℕ → ℕ → ∀ {X J E : Endpoint source}, Segment X J E → StageWidth J → ℕ → Prop
  | [], .nil, _, _, _, _, _, _, C, w, start => PendingFloor C w start
  | center :: _, .cons request rest, tolerance, order, accuracy, _, J, E, C, w, start =>
    let U := request.chart
    let u := request.width
    let K := request.liftedStart
    Reached source fun Z =>
    Reached source fun ambient =>
      ∃ (before : J.Earlier K) (V : Segment center.physical U Z)
        (e : ℕ) (L : Layout V e center.count) (R : LiftRequest ambient K L)
        (S : Segment ambient K E) (M : Layout S e center.count)
        (precision finish : ℕ),
        C.QuietPrelude start finish ∧ K = C.stage finish ∧ HEq S.changes (C.changes.drop finish) ∧
        2 * center.multiple * tolerance < request.fieldTolerance ∧
        max order 2 + 1 ≤ request.order ∧ accuracy ≤ precision ∧
        MeasuredMember center.slot center.block center.pending center.references
          request.retention request.clock u request.fieldTolerance request.order
          precision request.profile V L ∧
        NestedReplay rest request.fieldTolerance request.order precision V u
          center.block.changes.length ∧
        R.mode.fresh = 1 ∧ R.Calibrated ∧
        Tendsto (fun t => R.physicalWidth (R.referenceIndex t) / R.hitScale t) atTop (𝓝 0) ∧
        EqOn (R.width.current K) (w.current J ∘ J.inputAt K before) K.field.core.realDomain ∧
        EqOn (u.current U) (R.width.current K ∘ K.inputAt U R.augmented.2.2.2.1)
          U.field.core.realDomain ∧
        R.Corrected M R.ambientReferenceWidth (request.profile.powers request.profile.shape.length)
          (request.liftedProfile.powers request.liftedProfile.shape.length) accuracy ∧
        LiftRequest.moderateOutput S R.ambientReferenceWidth ∧
        PrefixInvariant S request.liftedProfile R.ambientReferenceWidth order ∧
        M.Bounds (R.ambientReferenceWidth ∘ K.indexAt E S.earlier) order
          (request.liftedProfile.powers request.liftedProfile.shape.length) none ∧
        R.lowerRecords M R.ambientReferenceWidth
          (request.powers V.shape.length) (request.trials V.shape.length) precision ∧
        R.Comparisons S R.ambientReferenceWidth request.powers request.trials order precision ∧
        R.Tubes S R.ambientReferenceWidth request.powers request.trials order precision ∧
        R.argumentComparisons S R.ambientReferenceWidth request.powers order precision

/-- The final member and the complete list of lower members use
the same quantitative tests. Source: `05-elimination.tex:636–673,943–982`. -/
def CoarseMember (i : Fin (X.d + 1)) (B : Segment X I V)
    (plan : List (PendingStep I.m I.k)) {centers : List (ActiveCenter source)}
    (family : CenterRequests centers) (refs : Fin r ↪ Fin (I.n + I.k))
    (p : Retention I J) (s : ℕ → ℕ) (w : StageWidth J)
    (M order accuracy : ℕ) (D : PrefixData J)
    (C : Segment X J E) (L : Layout C e r) : Prop :=
  MeasuredMember i B plan refs p s w M order accuracy D C L ∧
  NestedReplay family M order accuracy C w B.changes.length ∧ C.retention.LiteralStart C.clock

/-- Choose completed operations and reference records before the
realization, including the choices in each projected center.
One matched realization is logarithmically comparable to the numerical floor.
For every matched realization on the retained reference clock,
choose the chart rooms after the flag and current width. Then choose all bounds and scaling powers before the requested
accuracy. Source: `05-elimination.tex:636–673`. -/
def CoarseOutput (X : Endpoint source) (i : Fin (X.d + 1)) (δ : NumericalWidth) : Prop :=
  Reached source fun I => Reached source fun V =>
    ∃ (B : Segment X I V) (r : ℕ) (refs : Fin r ↪ Fin (I.n + I.k))
      (plan : List (PendingStep I.m I.k)) (centers : List (ActiveCenter source)),
      B.committed i plan centers ∧ References B refs ∧ B.ReferenceAligned ∧
      B.retention.LiteralStart B.clock ∧
      (∃ R : FloorPlan I, R.Realizes B δ ∧ R.Permitted B centers) ∧
      ∀ R : FloorPlan I, R.Realizes B δ → R.Permitted B centers → R.OnChart fun J p s w =>
        ∀ M order : ℕ, ∃ (D : PrefixData J) (family : CenterRequests centers), ∀ accuracy : ℕ,
          Reached source fun E => ∃ (C : Segment X J E) (e : ℕ) (L : Layout C e r),
            CoarseMember i B plan family refs p s w M (max order 2) accuracy D C L

/-- Simultaneous induction in the number of active ordinary inputs.
The distinguished slot and its history are fixed before the mode.
Source: `05-elimination.tex:618–673,676–686`. -/
def EliminationAssertion (source : RootCertificate P A) (dim : ℕ) : Prop :=
  ∀ (X : Endpoint source), X.n = dim → ∀ i : Fin (X.d + 1),
    ((∀ a, X.samples i a = 0) → ExactOutput X i) ∧
    (∀ δ, Visible δ (X.samples i) → VisibleOutput X i) ∧
    (∀ δ, FloorNegligible δ (X.samples i) → CoarseOutput X i δ)

/-- The simultaneous assertions hold at every active ordinary dimension
on charts of the original finite construction.
Source: `05-elimination.tex:618–673,675–1036`. -/
def Packages.EliminationRecursion (origin : RootCertificate P A) : Prop :=
  let source := origin.prepared
  ∀ dim : ℕ, EliminationAssertion source dim

#print axioms Segment.ReferenceAligned
#print axioms Layout.ExogenousAnchorsKept
#print axioms NestedReplay
#print axioms Packages.EliminationRecursion

end Hilbert16.CleanRoom
