import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Tools.AffineInsertionShape
import Hilbert16.CleanRoom.Tools.SingleResidualTrace
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.LogarithmInsertion
/-! # The single residual graph through a protected saturation

Among newly inserted scale nodes, every dependent logarithmic row
has just its immediate successor as a new scale argument. Its
coefficient has modulus one. The final free residual, if present,
is the smallest of the new scales. Source: `02-flags.tex:159–188`,
`05-elimination.tex:138–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FlagSequences

open Set Hilbert16.Blueprint

/-- The order on nodes outside the retained set. -/
def nextAdded {m : ℕ} (S : Set (Fin m)) (i j : Fin m) : Prop :=
  i ∉ S ∧ j ∉ S ∧ i < j ∧ ∀ l, i < l → l < j → l ∈ S

/-- The scale part of a single normalized residual chain. -/
def ResidualGraph {m k : ℕ} (F : FlagSignature m k) (S : Set (Fin m))
    (last : Option (Fin k)) : Prop :=
  (∀ a, F.freeNode a ∉ S ↔ last = some a) ∧
  (∀ a, last = some a → ∀ j, j ∉ S → j ≤ F.freeNode a) ∧
  (∀ i j, i ∉ range F.freeNode → j ∉ S →
    (nextAdded S i j → |F.coefficient i j| = 1) ∧
    (¬ nextAdded S i j → F.coefficient i j = 0))

variable {m k n : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n}

/-- The first one-residual insertion has at most one added scale. -/
theorem RetainingExtension.residualGraph_of_single (E : RetainingExtension A)
    (last : Option (Fin E.freeCount))
    (kept : ∀ u, u ∈ range F.freeNode → E.oldNode u ∈ range E.signature.freeNode)
    (new : ∀ j, j ∉ range E.oldNode ↔ ∃ a, last = some a ∧ j = E.signature.freeNode a) :
    ResidualGraph E.signature (range E.oldNode) last := by
  refine ⟨?_,?_,?_⟩
  · intro a
    rw [new]
    constructor
    · rintro ⟨b,hb,eq⟩
      rw [E.signature.freeNode.injective eq]
      exact hb
    · exact fun h => ⟨a,h,rfl⟩
  · intro a ha j hj
    obtain ⟨b,hb,eq⟩ := (new j).mp hj
    have same := Option.some.inj (hb.symm.trans ha)
    rw [eq,same]
  · intro i j dep hj
    have old : i ∈ range E.oldNode := by
      by_contra fresh
      obtain ⟨b,_,e⟩ := (new i).mp fresh
      exact dep ⟨b,e.symm⟩
    obtain ⟨u,rfl⟩ := old
    have origDep : u ∉ range F.freeNode := fun hu => dep (kept u hu)
    exact ⟨fun h => (h.1 ⟨u,rfl⟩).elim,fun _ => E.no_new_old_terms u origDep j hj⟩

namespace FreeResidualInsertion

variable {selected : Fin k} (I : FreeResidualInsertion A selected)
  (S : Set (Fin m)) (graph : ResidualGraph F S (some selected))
  (child : Option (Fin I.freeCount))
  (new : ∀ j, j ∉ range I.oldNode ↔ ∃ a, child = some a ∧ j = I.signature.freeNode a)
  (edge : ∀ a, child = some a → |I.signature.coefficient (I.oldNode (F.freeNode selected)) (I.signature.freeNode a)| = 1)

private theorem old_mem (i : Fin m) : I.oldNode i ∈ I.oldNode '' S ↔ i ∈ S := by
  constructor
  · rintro ⟨j,hj,e⟩
    exact I.oldNode.injective e ▸ hj
  · exact fun h => ⟨i,h,rfl⟩

include graph new edge

private theorem parent_fresh : F.freeNode selected ∉ S := (graph.1 selected).mpr rfl

private theorem child_after (a : Fin I.freeCount) (ha : child = some a) :
    I.oldNode (F.freeNode selected) < I.signature.freeNode a := by
  by_contra h
  have zero := I.signature.triangular _ _ (le_of_not_gt h)
  have unit := edge a ha
  rw [zero,abs_zero] at unit
  norm_num at unit

/-- Every residual scale in the refined flag is an old residual scale
or the single fresh child of the converted last free node. -/
private theorem fresh_cases {j : Fin I.scaleCount} (hj : j ∉ I.oldNode '' S) :
    (∃ i, i ∉ S ∧ j = I.oldNode i) ∨ ∃ a, child = some a ∧ j = I.signature.freeNode a := by
  by_cases old : j ∈ range I.oldNode
  · obtain ⟨i,rfl⟩ := old
    exact Or.inl ⟨i,fun h => hj ((I.old_mem S i).mpr h),rfl⟩
  · exact Or.inr ((new j).mp old)

private theorem child_fresh (a : Fin I.freeCount) (ha : child = some a) :
    I.signature.freeNode a ∉ I.oldNode '' S := by
  intro h
  exact ((new _).mpr ⟨a,ha,rfl⟩) (by obtain ⟨j,_,e⟩ := h; exact ⟨j,e⟩)

/-- The predecessor relation of two old residual nodes is unchanged.
The inserted child, if present, follows both of them. -/
private theorem old_next {i j : Fin m} (hj : j ∉ S) :
    nextAdded (I.oldNode '' S) (I.oldNode i) (I.oldNode j) ↔ nextAdded S i j := by
  constructor
  · rintro ⟨hi,_,lt,between⟩
    refine ⟨fun h => hi ((I.old_mem S i).mpr h),hj,I.oldNode.lt_iff_lt.mp lt,?_⟩
    intro l hl hl'
    exact (I.old_mem S l).mp (between _ (I.oldNode.strictMono hl) (I.oldNode.strictMono hl'))
  · rintro ⟨hi,_,lt,between⟩
    refine ⟨fun h => hi ((I.old_mem S i).mp h),fun h => hj ((I.old_mem S j).mp h),I.oldNode.strictMono lt,?_⟩
    intro l hl hl'
    by_contra fresh
    rcases I.fresh_cases S graph child new edge fresh with ⟨p,hp,rfl⟩ | ⟨a,ha,rfl⟩
    · exact hp (between p (I.oldNode.lt_iff_lt.mp hl) (I.oldNode.lt_iff_lt.mp hl'))
    · have hlast := graph.2.1 selected rfl j hj
      exact (not_lt_of_ge ((I.oldNode.monotone hlast).trans (I.child_after S graph child new edge a ha).le)) hl'

/-- For the unique child, its immediate predecessor is the converted
old residual. -/
private theorem child_next (a : Fin I.freeCount) (ha : child = some a) :
    nextAdded (I.oldNode '' S) (I.oldNode (F.freeNode selected)) (I.signature.freeNode a) := by
  refine ⟨fun h => I.parent_fresh S graph child new edge ((I.old_mem S _).mp h),
    I.child_fresh S graph child new edge a ha,I.child_after S graph child new edge a ha,?_⟩
  intro j hp hc
  by_contra fresh
  rcases I.fresh_cases S graph child new edge fresh with ⟨i,hi,rfl⟩ | ⟨b,hb,rfl⟩
  · exact (not_lt_of_ge (I.oldNode.monotone (graph.2.1 selected rfl i hi))) hp
  · have eq := Option.some.inj (hb.symm.trans ha)
    rw [eq] at hc
    exact lt_irrefl _ hc

/-- A single logarithm conversion preserves the graph. The old
coefficient rows are unchanged, except for the converted free row,
which can point only to its new child among the residual scales. -/
theorem preserves_residualGraph : ResidualGraph I.signature (I.oldNode '' S) child := by
  refine ⟨?_,?_,?_⟩
  · intro a
    constructor
    · intro fresh
      rcases I.fresh_cases S graph child new edge fresh with ⟨i,hi,eq⟩ | ⟨b,hb,eq⟩
      · have kept : I.oldNode i ∈ range I.signature.freeNode := ⟨a,eq⟩
        have oldFree : i ∈ range F.freeNode := by
          by_contra dep
          exact I.old_dependent i dep kept
        obtain ⟨j,rfl⟩ := oldFree
        have same := Option.some.inj ((graph.1 j).mp hi)
        exact (((I.free_preservation _ ⟨j,rfl⟩).mp kept) (congrArg F.freeNode same.symm)).elim
      · rw [I.signature.freeNode.injective eq]
        exact hb
    · exact I.child_fresh S graph child new edge a
  · intro a ha j hj
    rcases I.fresh_cases S graph child new edge hj with ⟨i,hi,rfl⟩ | ⟨b,hb,rfl⟩
    · exact (I.oldNode.monotone (graph.2.1 selected rfl i hi)).trans (I.child_after S graph child new edge a ha).le
    · rw [Option.some.inj (hb.symm.trans ha)]
  · intro i j dep fresh
    have old : i ∈ range I.oldNode := by
      by_contra notOld
      exact dep (I.new_free i notOld)
    obtain ⟨u,rfl⟩ := old
    rcases I.fresh_cases S graph child new edge fresh with ⟨v,hv,rfl⟩ | ⟨a,ha,rfl⟩
    · by_cases oldDep : u ∉ range F.freeNode
      · rw [I.old_coefficient _ oldDep]
        exact ⟨fun h => (graph.2.2 u v oldDep hv).1 ((I.old_next S graph child new edge hv).mp h),
          fun h => (graph.2.2 u v oldDep hv).2 (fun p => h ((I.old_next S graph child new edge hv).mpr p))⟩
      · have free : u ∈ range F.freeNode := not_not.mp oldDep
        have selectedEq : u = F.freeNode selected := by
          by_contra ne
          exact dep ((I.free_preservation u free).mpr ne)
        subst u
        have order := I.oldNode.monotone (graph.2.1 selected rfl v hv)
        exact ⟨fun h => ((not_lt_of_ge order) h.2.2.1).elim,fun _ => I.signature.triangular _ _ order⟩
    · by_cases oldDep : u ∉ range F.freeNode
      · have zero := I.no_new_old_terms u oldDep _ ((new _).mpr ⟨a,ha,rfl⟩)
        refine ⟨fun h => ?_,fun _ => zero⟩
        have hu : u ∉ S := fun hs => h.1 ((I.old_mem S u).mpr hs)
        have bound := graph.2.1 selected rfl u hu
        have lt : u < F.freeNode selected := lt_of_le_of_ne bound (fun e => oldDep ⟨selected,e.symm⟩)
        have present := h.2.2.2 _ (I.oldNode.strictMono lt) (I.child_after S graph child new edge a ha)
        exact (I.parent_fresh S graph child new edge ((I.old_mem S _).mp present)).elim
      · have free : u ∈ range F.freeNode := not_not.mp oldDep
        have selectedEq : u = F.freeNode selected := by
          by_contra ne
          exact dep ((I.free_preservation u free).mpr ne)
        subst u
        exact ⟨fun _ => edge a ha,fun h => (h (I.child_next S graph child new edge a ha)).elim⟩

end FreeResidualInsertion

namespace SingleResidualTrace

/-- The whole chosen saturation preserves the residual graph. This
follows the actual conversions, and permits arbitrary cofinal selections
between them. -/
theorem preservesGraph {E : RetainingExtension A} {start : Option (Fin k)}
    {last : Option (Fin E.freeCount)} (trace : SingleResidualTrace start E last) :
    ∀ S : Set (Fin m), ResidualGraph F S start →
      ResidualGraph E.signature (E.oldNode '' S) last := by
  induction trace with
  | @refl m k n F A start =>
    intro S graph
    change ResidualGraph F (id '' S) start
    simpa only [Set.image_id] using graph
  | @restrict m k n F A start s hs =>
    intro S graph
    change ResidualGraph F (id '' S) start
    simpa only [Set.image_id] using graph
  | bounded I shape all =>
    intro S graph
    refine I.preserves_residualGraph S graph none (fun j => ?_) (fun a h => by cases h)
    constructor
    · exact fun h => (h (all j)).elim
    · rintro ⟨a,h,_⟩
      cases h
  | free I shape child fresh only =>
    intro S graph
    have new : ∀ j, j ∉ range I.oldNode ↔ ∃ a, some child = some a ∧ j = I.signature.freeNode a := by
      intro j
      constructor
      · exact fun h => ⟨child,rfl,only j h⟩
      · rintro ⟨a,h,rfl⟩
        exact Option.some.inj h ▸ fresh
    refine I.preserves_residualGraph S graph (some child) new ?_
    intro a ha
    obtain rfl := Option.some.inj ha
    rcases shape with ⟨size,_,_,_,_⟩ | ⟨_,j,hfresh,_,unit,_⟩
    · have all : Function.Surjective I.oldNode := by
        have bij := (Fintype.bijective_iff_injective_and_card (⇑I.oldNode)).mpr
          ⟨I.oldNode.injective,by simp [size]⟩
        exact bij.2
      exact (fresh (all _)).elim
    · rw [← only j hfresh]
      exact unit
  | @trans m k n F A E D start middle last first second ihBefore ihAfter =>
    intro S graph
    have h := ihAfter _ (ihBefore S graph)
    change ResidualGraph D.signature ((fun x => D.oldNode (E.oldNode x)) '' S) last
    rw [← Set.image_image]
    exact h

end SingleResidualTrace

#print axioms RetainingExtension.residualGraph_of_single
#print axioms FreeResidualInsertion.preserves_residualGraph
#print axioms SingleResidualTrace.preservesGraph

end Hilbert16.FlagSequences
