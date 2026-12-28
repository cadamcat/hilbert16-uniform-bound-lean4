import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.IncludedRetest
import Hilbert16.CleanRoom.Tools.PromotionPassiveFiberChronology
import Hilbert16.CleanRoom.Tools.PromotionPassiveFiberTransport
import Hilbert16.CleanRoom.Tools.PromotionPassiveFibers
import Hilbert16.CleanRoom.Tools.PromotionPassivePrimitive
import Hilbert16.CleanRoom.Tools.RelativePrimitiveLibrary
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestRightSelection
import Hilbert16.CleanRoom.Transport
/-! # Local fibers along a closed start

The retained scalars and scales of a chart read only the common projection near
the late regime points when the chart is compared with an earlier one by a
strict closed start without quiet stores whose first charts are compared by a
primitive comparison: the paired operations keep the fibers, and so do the
quiet selections and cuts of the new calculation.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,838–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Every comparison of two charts with the insertion of `p` and equal numbers
of names has local fibers. -/
def FibersAt {X D : Endpoint source} (p : Retention X D) (U V : Endpoint source) : Prop :=
  ∀ r : Retention U V, p.sameInsertion r → U.d = V.d → r.LocalFibers

/-- The unchanged comparison has local fibers. -/
theorem identity_localFibers (D : Endpoint source) : (Retention.identity D).LocalFibers := by
  intro W
  refine Eventually.of_forall fun a => ⟨D.field.core.realDomain, D.field.core.realDomain_open,
    W.admissible a, subset_rfl, ?_, ?_⟩
  · intro i x _ y _ same
    rw [selector_apply, selector_apply, identity_project, identity_project] at same
    rw [same]
  · intro i x _ y _ same
    rw [selector_apply, selector_apply, identity_project, identity_project] at same
    rw [same]

/-- The comparison read through a selection of the new anchors. -/
private def unselectRight {U V : Endpoint source} {s : ℕ → ℕ} {hs : StrictMono s}
    (r : Retention U (V.selectAnchors s hs)) : Retention U V where
  node := r.node
  free := r.free
  ordinary := r.ordinary
  slot := r.slot
  zero := r.zero
  base := r.base
  original := r.original
  oldFree := r.oldFree
  freeNode := r.freeNode
  dependent := r.dependent
  coefficients := r.coefficients
  unused := r.unused

/-- The comparison read through a cut of the new chart. -/
private def unnarrowRight {U V : Endpoint source} {O : Set (Space V.n)} {S : Set (Space V.k)}
    {cut : Stage.cuttable V.slots O S} {points : ∀ a, V.anchors.point a ∈ productSet O S}
    (r : Retention U (V.narrowTo O S cut points)) : Retention U V where
  node := r.node
  free := r.free
  ordinary := r.ordinary
  slot := r.slot
  zero := r.zero
  base := r.base
  original := r.original
  oldFree := r.oldFree
  freeNode := r.freeNode
  dependent := r.dependent
  coefficients := r.coefficients
  unused := r.unused

/-- The comparison read through a correction of the new anchors. -/
private def unadjustRight {U V : Endpoint source} {offset : ℕ → Space (V.n+V.k)}
    {small : Tendsto offset atTop (𝓝 0)} {fixed : ∀ a i, offset a (Fin.natAdd V.n (V.oldFree i)) = 0}
    {ok : RegimeAt (V.slots 0).core (fun a => V.anchors.point a + offset a)}
    (r : Retention U (V.adjustCoordinates offset small fixed ok)) : Retention U V where
  node := r.node
  free := r.free
  ordinary := r.ordinary
  slot := r.slot
  zero := r.zero
  base := r.base
  original := r.original
  oldFree := r.oldFree
  freeNode := r.freeNode
  dependent := r.dependent
  coefficients := r.coefficients
  unused := r.unused

set_option backward.isDefEq.respectTransparency false in
/-- A cut of the new chart keeps local fibers. -/
theorem LocalFibers.narrowRight {E D : Endpoint source} {p : Retention E D} (h : p.LocalFibers)
    {U' : Set (Space D.n)} {V' : Set (Space D.k)} (newCut : Stage.cuttable D.slots U' V')
    (newAnchors : ∀ a, D.anchors.point a ∈ productSet U' V') :
    (p.narrowRight newCut newAnchors).LocalFibers := by
  let D' := D.narrowTo U' V' newCut newAnchors
  intro W
  filter_upwards [h.pullback (K := D'.field.core) id (fun x hx => (newCut.choose 0).2.2.2 hx)
    (fun _ _ => rfl) (fun V => ⟨id,strictMono_id,V.ordinary_converges⟩) W] with a ha
  obtain ⟨U,op,hu,inside,fiber⟩ := ha
  refine ⟨U ∩ D'.field.core.realDomain,op.inter D'.field.core.realDomain_open,⟨hu,W.admissible a⟩,
    inter_subset_right,?_⟩
  constructor
  · intro i x hx y hy same
    exact fiber.1 i x hx.1 y hy.1 same
  · intro i x hx y hy same
    have cut := recutField_restriction U' V' (D.slots 0) (newCut.choose 0) (newCut.choose_spec.complex 0)
    change (recutField U' V' (D.slots 0) (newCut.choose 0) (newCut.choose_spec.complex 0)).scale x (p.node i) =
      (recutField U' V' (D.slots 0) (newCut.choose 0) (newCut.choose_spec.complex 0)).scale y (p.node i)
    rw [cut.scale x hx.2,cut.scale y hy.2]
    exact fiber.2 i x hx.1 y hy.1 same

theorem FibersAt.selectRight {X D : Endpoint source} {p : Retention X D} {U V : Endpoint source}
    (h : p.FibersAt U V) (s : ℕ → ℕ) (hs : StrictMono s) : p.FibersAt U (V.selectAnchors s hs) := by
  intro r ins count
  exact h (unselectRight r) ins count

theorem FibersAt.adjustRight {X D : Endpoint source} {p : Retention X D} {U V : Endpoint source}
    (h : p.FibersAt U V) (offset : ℕ → Space (V.n+V.k)) (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd V.n (V.oldFree i)) = 0)
    (ok : RegimeAt (V.slots 0).core (fun a => V.anchors.point a + offset a)) :
    p.FibersAt U (V.adjustCoordinates offset small fixed ok) := by
  intro r ins count
  exact h (unadjustRight r) ins count

private theorem move_not_adjust {n l : ℕ} {b : Space n} {c : Space l} (M : Move b c) :
    M.instruction ≠ .adjust := by
  cases M <;> intro h <;> cases h

/-- The fibers are kept along a correction of the new chart alone. -/
theorem FibersAt.of_adjust_step {X D : Endpoint source} {p : Retention X D} {U V V' : Endpoint source}
    {i : Instruction} (h : p.FibersAt U V) (act : ActualStep V V' i) (hi : i = .adjust) :
    p.FibersAt U V' := by
  revert h
  cases act
  case adjust offset small fixed ok => exact fun h => h.adjustRight offset small fixed ok
  case move _ _ M _ _ => exact (move_not_adjust M hi).elim
  all_goals cases hi

theorem FibersAt.narrowRight {X D : Endpoint source} {p : Retention X D} {U V : Endpoint source}
    (h : p.FibersAt U V) {O : Set (Space V.n)} {S : Set (Space V.k)}
    (cut : Stage.cuttable V.slots O S) (points : ∀ a, V.anchors.point a ∈ productSet O S) :
    p.FibersAt U (V.narrowTo O S cut points) := by
  intro r ins count
  have base : (unnarrowRight r).LocalFibers := h (unnarrowRight r) ins count
  exact base.narrowRight cut points

/-- Local fibers at the first charts from a primitive comparison of them. -/
theorem FibersAt.first {X D : Endpoint source} {p : Retention X D} {g : Retention X.first D.first}
    {u : ℕ → ℕ} (prim : g.Primitive u) (ins : p.sameInsertion g) : p.FibersAt X.first D.first := by
  intro r ins' count
  have same : g.sameInsertion r :=
    ⟨ins'.1.trans ins.1.symm, ins'.2.1.trans ins.2.1.symm, ins'.2.2.1, ins'.2.2.2.trans ins.2.2.2.symm⟩
  rw [← eq_of_sameInsertion ins.2.2.1 same count]
  exact g.primitive_local_fibers prim.1 prim.2.1 prim.2.2.2.1

private theorem earlier_length_le {U X : Endpoint source} (h : U.Earlier X) :
    U.path.length ≤ X.path.length := by
  rcases h with rfl | ⟨q, hq, rfl⟩
  · exact le_rfl
  · exact (X.ordered.length_before hq).le

private theorem eq_of_drop_nil {U X : Endpoint source} (h : U.Earlier X)
    (empty : ([] : List (Position source (X.n+X.k))) = X.path.drop U.path.length) : U = X := by
  have le : X.path.length ≤ U.path.length := List.drop_eq_nil_iff.mp empty.symm
  have eq : U.path.length = X.path.length := le_antisymm (earlier_length_le h) le
  rw [← h.atStep_length, eq, X.atStep_length]

private theorem drop_cons {X : Endpoint source} {k : ℕ} {x : Position source (X.n+X.k)}
    {xs : List (Position source (X.n+X.k))} (h : x :: xs = X.path.drop k) :
    ∃ hk : k < X.path.length, x = X.path[k] ∧ xs = X.path.drop (k+1) := by
  have hk : k < X.path.length := by
    by_contra no
    rw [List.drop_eq_nil_of_le (not_lt.mp no)] at h
    cases h
  rw [List.drop_eq_getElem_cons hk] at h
  obtain ⟨hx, hxs⟩ := List.cons.inj h
  exact ⟨hk, hx, hxs⟩

private theorem before_eq {X U : Endpoint source} (hU : U.Earlier X) (hk : U.path.length < X.path.length) :
    X.path[U.path.length].before = U := by
  have eq : X.atStep U.path.length = X.path[U.path.length].before := by
    simp [Endpoint.atStep, List.getElem?_eq_getElem hk]
  exact eq.symm.trans hU.atStep_length

private theorem step_at {X : Endpoint source} {k : ℕ} (hk : k < X.path.length) :
    ActualStep (X.atStep k) (X.atStep (k+1)) X.path[k].instruction := by
  apply X.each_actual k
  simp [Endpoint.instructions, List.getElem?_eq_getElem hk]

private theorem move_not_quiet {a c : ℕ} {u : Space a} {v : Space c} (M : Move u v) :
    ¬ quiet M.instruction := by
  cases M <;> simp [Move.instruction, quiet]

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Local fibers pass along a strict closed pairing without quiet stores. -/
theorem ClosedPairs.fibers {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    (quiet : p.NoQuietStores) :
    ∀ {front last : Bool} {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))},
    ClosedPairs p s front last xs ys true → ∀ (U V : Endpoint source), U.Earlier X → V.Earlier D →
    xs = X.path.drop U.path.length → ys = D.path.drop V.path.length → p.FibersAt U V → p.FibersAt X D
  | _, _, _, _, .nil => fun U V hU hV ex ey h => by
      obtain rfl := eq_of_drop_nil hU ex
      obtain rfl := eq_of_drop_nil hV ey
      exact h
  | _, _, _, _, .pair (x := x) (y := y) g t closed _ _ _ step names rest => fun U V hU hV ex ey h => by
      obtain ⟨hk, hx, hxs⟩ := drop_cons ex
      obtain ⟨hm, hy, hys⟩ := drop_cons ey
      have left₀ := step_at hk
      have right₀ := step_at hm
      rw [hU.atStep_length, ← hx] at left₀
      rw [hV.atStep_length, ← hy] at right₀
      have bx : x.before = U := (congrArg Position.before hx).trans (before_eq hU hk)
      have byy : y.before = V := (congrArg Position.before hy).trans (before_eq hV hm)
      subst bx
      subst byy
      have count : x.before.d = y.before.d := names rfl
      have gFibers : g.LocalFibers := h g step.2.1 count
      have hU' : (X.atStep (x.before.path.length + 1)).path.length = x.before.path.length + 1 :=
        X.atStep_path_length hk
      have hV' : (D.atStep (y.before.path.length + 1)).path.length = y.before.path.length + 1 :=
        D.atStep_path_length hm
      refine ClosedPairs.fibers quiet rest (X.atStep (x.before.path.length + 1))
        (D.atStep (y.before.path.length + 1)) (X.atStep_earlier _) (D.atStep_earlier _)
        (by rw [hU']; exact hxs) (by rw [hV']; exact hys) ?_
      intro out io count'
      have ig := step.2.1
      exact localFibers_adjacent g out closed.passive
        ⟨io.1.trans ig.1.symm, io.2.1.trans ig.2.1.symm, io.2.2.1, io.2.2.2.trans ig.2.2.2.symm⟩
        left₀ right₀ step.2.2.1 gFibers count count'
  | _, _, _, _, .quiet (y := y) extra _ rest => fun U V hU hV ex ey h => by
      obtain ⟨hm, hy, hys⟩ := drop_cons ey
      have right₀ := step_at hm
      rw [hV.atStep_length, ← hy] at right₀
      have mem : y ∈ D.path := by rw [hy]; exact List.getElem_mem hm
      have writes := quiet y mem extra
      have hV' : (D.atStep (V.path.length + 1)).path.length = V.path.length + 1 := D.atStep_path_length hm
      refine ClosedPairs.fibers quiet rest U (D.atStep (V.path.length + 1)) hU (D.atStep_earlier _) ex
        (by rw [hV']; exact hys) ?_
      generalize D.atStep (V.path.length + 1) = V'' at right₀ ⊢
      generalize y.instruction = i at right₀ writes extra
      cases right₀
      case select s hs => exact h.selectRight s hs
      case narrow O S cut points => exact h.narrowRight cut points
      case absorb => simp [Instruction.writesSlot] at writes
      case move l c M ok points => exact (move_not_quiet M extra.1).elim
      all_goals exact (extra.1 : False).elim
  | _, _, _, _, .frontAdjust (y := y) correction rest => fun U V hU hV ex ey h => by
      obtain ⟨hm, hy, hys⟩ := drop_cons ey
      have right₀ := step_at hm
      rw [hV.atStep_length, ← hy] at right₀
      have hV' : (D.atStep (V.path.length + 1)).path.length = V.path.length + 1 := D.atStep_path_length hm
      exact ClosedPairs.fibers quiet rest U (D.atStep (V.path.length + 1)) hU (D.atStep_earlier _) ex
        (by rw [hV']; exact hys) (FibersAt.of_adjust_step h right₀ correction)

set_option backward.isDefEq.respectTransparency false in
/-- A strict closed start without quiet stores whose first charts are compared
by a primitive comparison has local fibers. -/
theorem Closed.localFibers {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    (closed : p.Closed s) (quiet : p.NoQuietStores) (count : X.d = D.d)
    {g : Retention X.first D.first} {u : ℕ → ℕ} (prim : g.Primitive u) (ins : p.sameInsertion g) :
    p.LocalFibers := by
  cases closed with
  | unchanged _ => exact identity_localFibers _
  | stage here pairs =>
    have all := pairs.fibers quiet X.first D.first X.first_earlier D.first_earlier
      (by rw [X.first_empty]; rfl) (by rw [D.first_empty]; rfl) (FibersAt.first prim ins)
    exact all p ⟨HEq.rfl, HEq.rfl, here.2.1, rfl⟩ count

#print axioms identity_localFibers
#print axioms LocalFibers.narrowRight
#print axioms FibersAt.adjustRight
#print axioms FibersAt.of_adjust_step
#print axioms ClosedPairs.fibers
#print axioms Closed.localFibers

end Hilbert16.CleanRoom.Retention
