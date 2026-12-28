import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.IdentityBounds
import Hilbert16.CleanRoom.IdentityLayout
import Hilbert16.CleanRoom.IdentityPrefix
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.PrefixInput
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.WrittenSlot
/-! # The visible and the exact assertion with the data which later charts read

A visible chart is continued twice in the induction. It is the continuation of
a chart completed before it, or its recipe is replayed over a larger flag. The
prefix then changes further coordinates, which are held fixed in the recipe
itself, and the recipe is read again with new passive inputs. The source keeps
three facts for this purpose. The recipe repeats the operations of its start in
their order, its room is relative to the room of the start and a power ball in
the free inputs which the recipe has added, and a bounded residual is an output
which was recorded before the change that consumes it.
Source: `05-elimination.tex:43–48,84–98,233–261,413–435,495–526,618–635,660–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

/-- The new chart selects its anchors and then repeats every operation of the
old one, in the same order and with no further operation. Any number of
selections is allowed, so that two such starts compose.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:41–48,233–239,254–262`. -/
def Retention.RepeatsSteps {D : Endpoint source} (p : Retention X D) (sub : ℕ → ℕ) : Prop :=
  ∃ skip : ℕ, (∀ i < skip, D.instructions[i]? = some .select) ∧
  List.Forall₂ (fun old new =>
    ∃ (g : Retention old.before new.before) (s : ℕ → ℕ), g.SameStage s ∧ p.sameInsertion g ∧
      g.step old.instruction new.instruction ∧
      (∀ᶠ a in atTop, s (new.index a) = old.index (sub a)) ∧
      ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (D.anchors.point a),
        g.project (new.input x) = old.input (p.project x))
    X.path (D.path.drop skip)

/-- The first charts are compared on one chart of the start's own front run,
before the replayed operations, and every point of its room projects into the
room of the old first chart.
Source: `03-separation.tex:91–93`, `05-elimination.tex:233–239,254–262`. -/
def Retention.FrontStart {D : Endpoint source} (p : Retention X D) : Prop :=
  ∃ (Q : Endpoint source) (g : Retention X.first Q), Q.FrontOf D ∧
    Q.path.length + X.path.length ≤ D.path.length ∧ g.FrontMatch ∧ p.sameInsertion g ∧
    MapsTo g.project Q.field.core.realDomain X.first.field.core.realDomain

/-- An unchanged chart, or the same recipe on an enlarged first chart after a
run of selections. Source: `05-elimination.tex:233–239,254–262,598–605`. -/
def Retention.RepeatedStart {D : Endpoint source} (p : Retention X D) (s : ℕ → ℕ) : Prop :=
  (∃ _ : X = D, HEq p (Retention.identity X) ∧ s = id) ∨
    (p.SameStage s ∧ p.Passive ∧ p.RepeatsSteps s ∧ p.Formulas ∧ p.Leading ∧ p.FrontStart)

/-- A front start compares the first charts after a front run. -/
theorem Retention.FrontStart.firstCompared {D : Endpoint source} {p : Retention X D}
    (h : p.FrontStart) : p.FirstCompared := by
  obtain ⟨Q,g,front,_,compared,insertion,_⟩ := h
  exact ⟨Q,g,front,compared,insertion⟩

theorem Retention.PlainSteps.repeats {D : Endpoint source} {p : Retention X D} {sub : ℕ → ℕ}
    (h : p.PlainSteps sub) : p.RepeatsSteps sub := by
  obtain ⟨skip,bound,selected,steps⟩ := h
  refine ⟨skip,fun i hi => ?_,steps⟩
  obtain rfl : i = 0 := by omega
  exact selected (by omega)

theorem Retention.LiteralStart.recipe {D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    (h : p.LiteralStart s) (front : p.FrontStart) : p.RepeatedStart s := by
  rcases h with unchanged | ⟨steps,formulas,leading,_⟩
  · exact .inl unchanged
  · exact .inr ⟨steps.1,steps.2.1,steps.2.2.repeats,formulas,leading,front⟩

/-- Near the completed hits the free domain is a power ball in all free inputs
which are not inputs of the original problem, about the hit: it contains every
point of the ball whose free inputs of the starting chart are joined to those of
the hit by a segment inside the free domain of the starting chart.
Source: `05-elimination.tex:84–98,223–229,495–526`. -/
def Segment.KeepsRoom (C : Segment X I E) (ρ : ℕ → ℝ) : Prop :=
  ∃ (c : ℝ) (power : ℕ), 0 < c ∧ ∀ᶠ a in atTop, ∀ x : Space E.k,
    dist x (E.field.freeInput (E.anchors.point a)) < c * C.hitScale ρ a ^ power →
    (∀ j, x (E.oldFree j) = E.field.freeInput (E.anchors.point a) (E.oldFree j)) →
    segment ℝ (fun j => E.field.freeInput (E.anchors.point a) (C.oldFree j)) (fun j => x (C.oldFree j)) ⊆
      X.field.core.freeDomain → x ∈ E.field.core.freeDomain

/-- Every added ordinary input is stored at a time when it is still one of the
independent ordinary inputs. Source: `05-elimination.tex:84–98,108–118,935–937`. -/
def Segment.StoresRecords (C : Segment X I E) : Prop :=
  ∀ j : Fin I.n, Fin.castAdd I.k j ∉ range C.retention.position →
    ∃ (t d l : ℕ) (z : Fin l), C.changes[t]? = some (.store (.ordinary z : PacketFormula d l I.m I.k)) ∧
      Change.preserves (C.changes.take t) (.ordinary j) (.ordinary z)

/-- At the hits, the physical output moves by at most a power of the scale in
the free inputs of the starting chart which are not inputs of the original
problem. The free inputs which the calculation adds are coordinates of its own
square and are bounded by its layout. The finite forward derivatives of a power
moderate recipe have power bounds, and the local inverse at fixed original free
inputs counts the free coordinates, with absolute increments.
Source: `05-elimination.tex:70–83,94–98`. -/
def Segment.FreeForward (C : Segment X I E) (ρ : ℕ → ℝ) : Prop :=
  ∃ (K : ℝ) (power : ℕ), 0 < K ∧ ∀ᶠ a in atTop, ∀ v : Space (E.n+E.k),
    (∀ l, v l ≠ 0 → ∃ j : Fin X.k, l = Fin.natAdd E.n (C.oldFree j) ∧ j ∉ range X.oldFree) →
    ‖fderiv ℝ (fun y => X.field.ordinaryInput (C.input y)) (E.anchors.point a) v‖ ≤
      K * (C.hitScale ρ a ^ power)⁻¹ * ‖v‖

/-- A store of a path writes a name of the end of the path. -/
theorem Endpoint.write_le {X : Endpoint source}
    {y : Position source (X.n+X.k)} (hy : y ∈ X.path) {c : ℕ}
    (w : y.instruction.writesSlot = some c) : c ≤ X.d := by
  obtain ⟨j, read⟩ := List.mem_iff_getElem?.mp hy
  have ij : X.instructions[j]? = some y.instruction := by
    rw [Endpoint.instructions, List.getElem?_map, read]
    rfl
  obtain ⟨hc, hd, _⟩ := X.each_write j y.instruction ij c w
  have le := (X.atStep_earlier (j+1)).d_le
  omega

/-- A start between charts with the same number of names has no quiet store:
every name of the new chart is the slot of an old one. -/
theorem Retention.noQuietStores_of_count {X D : Endpoint source} (p : Retention X D) (count : X.d = D.d) :
    p.NoQuietStores := by
  intro y hy q
  cases hw : y.instruction.writesSlot with
  | none => rfl
  | some c =>
    exfalso
    have le := Endpoint.write_le hy hw
    revert q hw
    cases y.instruction
    case absorb c' n' m' k' f =>
      intro q hw
      have hc : c' = c := Option.some.inj hw
      apply q.2
      refine ⟨⟨c, by omega⟩, ?_⟩
      show (p.slot _).val = c'
      rw [p.slot_eq_cast count]
      exact hc.symm
    all_goals (intro _ hw; simp [Instruction.writesSlot] at hw)

/-- A completed regular calculation with power bounds in the size of the
distinguished scalar, and with the data read by a continuation and by a replay.
Source: `05-elimination.tex:59–98,233–261,627–635,653–673`. -/
structure Segment.VisiblePrefix (C : Segment X I E) (i : Fin (X.d+1)) {r : ℕ} (L : Layout C 0 r) : Prop where
  regular : L.Regular
  control : ∀ order : ℕ, ∃ D : PrefixData I,
    L.Controlled D (fun a => min 1 |X.samples i (C.clock a)|) order none
  recipe : C.retention.Closed C.clock
  quiet : C.retention.NoQuietStores
  room : C.KeepsRoom (fun a => min 1 |X.samples i (C.clock a)|)
  stores : C.StoresRecords

/-- The visible assertion on one chart: such a calculation at whose hits the
normalized scalar is a unit. Source: `05-elimination.tex:627–635,653–673,687–708`. -/
structure Segment.VisibleResponse (C : Segment X I E) (i : Fin (X.d+1)) {r : ℕ} (L : Layout C 0 r) : Prop
    extends C.VisiblePrefix i L where
  unit : E.UnitAt (C.outputSlot i regular.1.slots)

/-- The visible assertion carried by the induction.
Source: `05-elimination.tex:627–635`. -/
def VisibleChart (X : Endpoint source) (i : Fin (X.d+1)) : Prop :=
  Reached source fun I => Reached source fun E =>
    ∃ (C : Segment X I E) (r : ℕ) (L : Layout C 0 r), C.VisibleResponse i L

theorem VisibleChart.visible {i : Fin (X.d+1)} (h : VisibleChart X i) : VisibleOutput X i := by
  apply Reached.elim h
  intro I hI
  apply Reached.elim hI
  rintro E ⟨C,r,L,h⟩
  exact I.reached _ (E.reached _ ⟨C,r,L,h.regular,h.unit,h.control⟩)

theorem Segment.identity_keepsRoom (X : Endpoint source) (ρ : ℕ → ℝ) : (Segment.identity X).KeepsRoom ρ :=
  ⟨1,0,one_pos,Eventually.of_forall fun _ _ _ _ inside => inside (right_mem_segment ℝ _ _)⟩

theorem Segment.identity_storesRecords (X : Endpoint source) : (Segment.identity X).StoresRecords := by
  intro j fresh
  refine (fresh ⟨Fin.castAdd X.k j,?_⟩).elim
  exact Fin.addCases_left (motive := fun _ => Fin (X.n+X.k)) j

theorem Segment.identity_freeForward (X : Endpoint source) (ρ : ℕ → ℝ) :
    (Segment.identity X).FreeForward ρ := by
  refine ⟨1,0,one_pos,Eventually.of_forall fun a v free => ?_⟩
  have zero : fderiv ℝ (fun y => X.field.ordinaryInput ((Segment.identity X).input y)) (X.anchors.point a) v = 0 := by
    have read : (fun y => X.field.ordinaryInput ((Segment.identity X).input y)) =
        ⇑(coordinateSelector (𝕜 := ℝ) (Fin.castAdd X.k)) := by
      rw [Segment.identity_input]
      rfl
    rw [read,ContinuousLinearMap.fderiv]
    funext i
    rw [coordinateSelector_apply]
    by_contra nz
    obtain ⟨j,eq,_⟩ := free _ nz
    have val := congrArg Fin.val eq
    simp only [Fin.val_castAdd,Fin.val_natAdd] at val
    omega
  rw [zero,norm_zero,pow_zero,inv_one,mul_one,one_mul]
  exact norm_nonneg v

/-- At a limiting unit the chart is unchanged.
Source: `05-elimination.tex:687–708`. -/
theorem visibleChart_of_unit (X : Endpoint source) (i : Fin (X.d+1)) (h : X.UnitAt i) : VisibleChart X i := by
  apply X.reached
  apply X.reached
  exact ⟨Segment.identity X,0,Layout.identity X,
    { regular := Layout.regular_identity X
      unit := h
      control := fun order => ⟨PrefixData.empty X,identity_controlled X _ order⟩
      recipe := .unchanged X
      quiet := Retention.noQuietStores_of_count _ rfl
      room := Segment.identity_keepsRoom X _
      stores := Segment.identity_storesRecords X }⟩

/-- The map of a later chart hits the given anchors, and it is the map of the
original problem there. Source: `05-elimination.tex:35–48,383–400,623–626`. -/
def Endpoint.HitsOf (E X : Endpoint source) (f : Space (E.n+E.k) → Space (X.n+X.k)) (s : ℕ → ℕ) : Prop :=
  StrictMono s ∧ (∀ a, f (E.anchors.point a) = X.anchors.point (s a)) ∧
    ∀ᶠ a in atTop, E.input (E.anchors.point a) = X.input (X.anchors.point (s a)) ∧ E.index a = X.index (s a)

theorem Endpoint.HitsOf.trans {D E X : Endpoint source} {f : Space (E.n+E.k) → Space (X.n+X.k)}
    {g : Space (D.n+D.k) → Space (E.n+E.k)} {s t : ℕ → ℕ} (first : E.HitsOf X f s) (second : D.HitsOf E g t) :
    D.HitsOf X (f ∘ g) (s ∘ t) := by
  refine ⟨first.1.comp second.1,fun a => ?_,?_⟩
  · change f (g (D.anchors.point a)) = _
    rw [second.2.1,first.2.1]
    rfl
  · filter_upwards [second.2.2,second.1.tendsto_atTop.eventually first.2.2] with a h h'
    exact ⟨h.1.trans h'.1,h.2.trans h'.2⟩

/-- Every old free input is a free input of the later chart, read through the map.
Source: `05-elimination.tex:84–98,623–626`. -/
def Endpoint.KeepsFree (E X : Endpoint source) (f : Space (E.n+E.k) → Space (X.n+X.k)) : Prop :=
  ∃ g : Fin X.k → Fin E.k, Function.Injective g ∧
    ∀ x ∈ E.field.core.realDomain, ∀ j, X.field.freeInput (f x) j = E.field.freeInput x (g j)

/-- A chart through the anchors on which the distinguished scalar has zero
data. Its map hits the given anchors exactly and keeps all old free inputs.
Source: `05-elimination.tex:84–98,618–626`. -/
def ExactChart (X : Endpoint source) (i : Fin (X.d+1)) : Prop :=
  Reached source fun E => ∃ (j : Fin (E.d+1)) (f : Space (E.n+E.k) → Space (X.n+X.k)) (s : ℕ → ℕ),
    E.n ≤ X.n ∧ (E.slots j).core.tree.array.IsZero ∧ (i.val = 0 → j.val = 0) ∧
    MapsTo f E.field.core.realDomain X.field.core.realDomain ∧
    (∀ x ∈ E.field.core.realDomain, (E.slots j).value x = (X.slots i).value (f x)) ∧ E.KeepsFree X f ∧
    E.HitsOf X f s

theorem Segment.outputSlot_zero (C : Segment X I E) (i : Fin (X.d+1)) (h : X.d ≤ E.d) (zero : i.val = 0) :
    (C.outputSlot i h).val = 0 := by
  obtain rfl : i = 0 := Fin.ext zero
  change (C.retention.slot 0).val = 0
  exact congrArg Fin.val C.retention.zero

theorem exactChart_of_zero (X : Endpoint source) (i : Fin (X.d+1)) (h : (X.slots i).core.tree.array.IsZero) :
    ExactChart X i :=
  X.reached _ ⟨i,id,id,le_rfl,h,id,fun _ hx => hx,fun _ _ => rfl,
    ⟨id,Function.injective_id,fun _ _ _ => rfl⟩,strictMono_id,fun _ => rfl,
    Eventually.of_forall fun _ => ⟨rfl,rfl⟩⟩

/-- An exact chart over a completed chart is an exact chart of its start.
Source: `05-elimination.tex:623–626,710–726,797–815`. -/
theorem ExactChart.compose (C : Segment X I E) (hits : C.Hits) (dim : E.n ≤ X.n)
    (roots : E.HitsOf X C.input C.index) (i : Fin (X.d+1))
    (h : ExactChart E (C.outputSlot i hits.slots)) : ExactChart X i := by
  apply Reached.elim h
  rintro D ⟨j,f,s,small,zero,first,inside,values,⟨g,injective,frees⟩,anchored⟩
  refine D.reached _ ⟨j,C.input ∘ f,C.index ∘ s,small.trans dim,zero,
    fun eq => first (C.outputSlot_zero i hits.slots eq),fun x hx => hits.inside (inside hx),?_,
    ⟨g ∘ C.oldFree,injective.comp ?_,?_⟩,roots.trans anchored⟩
  · intro x hx
    rw [values x hx,hits.values i _ (inside hx)]
    rfl
  · intro a b h
    exact C.retention.free.injective (Fin.cast_injective _ h)
  · intro x hx j
    simp only [Function.comp_apply]
    rw [hits.explicit _ (inside hx) j,frees x hx]

/-- A later stage of the same calculation keeps the map of the original
problem. Source: `05-elimination.tex:35–48,623–626`. -/
theorem Segment.Plain.hitsOf {D : Endpoint source} {C : Segment X X D} (plain : C.Plain) (hits : C.Hits) :
    D.HitsOf X C.input C.index := by
  refine ⟨hits.strict,hits.exact_hit,Eventually.of_forall fun a => ⟨?_,?_⟩⟩
  · have hit := hits.exact_hit a
    rw [C.earlier.input_eq,Function.comp_apply,← hit,plain.input]
    rfl
  · rw [C.earlier.index_eq,Function.comp_apply,plain.index]

theorem ExactChart.of_plain {D : Endpoint source} (C : Segment X X D) (plain : C.Plain) (hits : C.Hits)
    (dim : D.n ≤ X.n) (i : Fin (X.d+1)) (zero : (D.slots (C.outputSlot i hits.slots)).core.tree.array.IsZero) :
    ExactChart X i :=
  (exactChart_of_zero D _ zero).compose C hits dim (plain.hitsOf hits) i

#print axioms Retention.LiteralStart.recipe
#print axioms VisibleChart.visible
#print axioms visibleChart_of_unit
#print axioms Segment.identity_freeForward
#print axioms Segment.Plain.hitsOf
#print axioms ExactChart.of_plain
#print axioms ExactChart.compose

end Hilbert16.CleanRoom
