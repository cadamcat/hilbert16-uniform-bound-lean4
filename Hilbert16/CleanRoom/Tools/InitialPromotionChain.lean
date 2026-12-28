import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.InitialResidualShape
import Hilbert16.CleanRoom.Tools.NormalizedSaturationTrace
import Hilbert16.CleanRoom.Tools.ResidualBackgroundTrace
import Hilbert16.CleanRoom.Tools.ResidualGraphMinimum
import Hilbert16.CleanRoom.Tools.ResidualGraphTrace
import Hilbert16.CleanRoom.Tools.SingleResidualNoConversion
import Hilbert16.CleanRoom.Tools.SingleResidualTrace
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.FlagSequences.ExtensionTransport
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.InitialPromotion
/-! # The complete numerical chain of a single scalar promotion

The initial expansion gives either the one bounded residual or the
first new scale. Protected saturation only converts that residual.
The final chain has no competing scale edges or ordinary backgrounds.
Source: `02-flags.tex:159–188`, `05-elimination.tex:103–117,138–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FlagSequences

open Set Hilbert16.Blueprint

variable {m k n : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n}
  {coordinate : Fin n} (E : InitialOrdinaryPromotion A coordinate) (D : RetainingExtension E.flag)

/-- The selected chain and exact initial exponent after saturation. -/
structure InitialPromotionChain where
  last : Option (Fin D.freeCount)
  ordinary : Option (Fin D.ordinaryCount)
  graph : ResidualGraph D.signature (range (E.oldNode.trans D.oldNode)) last
  background : ResidualBackground D.flag (range (E.oldNode.trans D.oldNode))
    (range (E.retainedOrdinary.trans D.retainedOrdinary)) last ordinary
  constant : E.residualConstant = 0
  scalar : (Function.Surjective (E.oldNode.trans D.oldNode) ∧
      ∃ j, ordinary = some j ∧ E.residualLinear.comp (ordinaryCoordinateProjection D.retainedOrdinary) =
        ContinuousLinearMap.proj j) ∨
    (∃ first, first ∉ range (E.oldNode.trans D.oldNode) ∧
      |extendScaleCoefficient D.oldNode E.exponent first| = 1 ∧
      (∀ j, j ∉ range (E.oldNode.trans D.oldNode) → first ≤ j ∧
        (j ≠ first → extendScaleCoefficient D.oldNode E.exponent j = 0)) ∧ E.residualLinear = 0)

private theorem kept_initial (graph : ResidualGraph E.signature (range E.oldNode) (none : Option (Fin E.freeCount)))
    (hfree : ∀ i, i ∈ range F.freeNode → D.oldNode (E.oldNode i) ∈ range D.signature.freeNode) :
    ∀ j, some j ≠ (none : Option (Fin E.freeCount)) →
      D.oldNode (E.signature.freeNode j) ∈ range D.signature.freeNode := by
  intro j _
  have retained : E.signature.freeNode j ∈ range E.oldNode := by
    by_contra absent
    cases (graph.1 j).mp absent
  obtain ⟨i,hi⟩ := retained
  have free : i ∈ range F.freeNode := by
    by_contra dep
    exact (E.old_dependent i dep) ⟨j,hi.symm⟩
  rw [←hi]
  exact hfree i free

private theorem oldGraph (start : Option (Fin E.freeCount))
    (new : ∀ j, j ∉ range E.oldNode ↔ ∃ a, start = some a ∧ j = E.signature.freeNode a) :
    ResidualGraph E.signature (range E.oldNode) start := by
  refine ⟨?_,?_,?_⟩
  · intro j
    rw [new]
    constructor
    · rintro ⟨a,ha,eq⟩
      rw [E.signature.freeNode.injective eq]
      exact ha
    · exact fun h => ⟨j,h,rfl⟩
  · intro a ha j hj
    obtain ⟨b,hb,eq⟩ := (new j).mp hj
    rw [eq,Option.some.inj (hb.symm.trans ha)]
  · intro i j dep hj
    obtain ⟨u,hu,rfl⟩ := E.dependent_origin i dep
    exact ⟨fun h => (h.1 ⟨u,rfl⟩).elim,fun _ => E.no_new_old_terms u hu j hj⟩

private theorem image_nodes : D.oldNode '' range E.oldNode = range (E.oldNode.trans D.oldNode) := by
  ext j
  constructor
  · rintro ⟨i,⟨a,rfl⟩,rfl⟩
    exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨E.oldNode a,⟨a,rfl⟩,rfl⟩

private theorem image_ordinary : D.retainedOrdinary '' range E.retainedOrdinary =
    range (E.retainedOrdinary.trans D.retainedOrdinary) := by
  ext j
  constructor
  · rintro ⟨i,⟨a,rfl⟩,rfl⟩
    exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨E.retainedOrdinary a,⟨a,rfl⟩,rfl⟩

/-- The actual finite protected saturation of a normalized initial
promotion produces the numerical single-residual graph and its
exact ordinary rows and exponent. -/
theorem normalized_chain (shape : E.NormalizedResidual) (trace : RetainingTrace D)
    (hfree : ∀ i, i ∈ range F.freeNode → D.oldNode (E.oldNode i) ∈ range D.signature.freeNode) :
    Nonempty (InitialPromotionChain E D) := by
  rcases shape with ⟨size,_,j,fresh,linear,constant⟩ | ⟨_,head,fresh,only,free,unit,linear,constant⟩
  · have all : Function.Surjective E.oldNode := by
      have bij := (Fintype.bijective_iff_injective_and_card (⇑E.oldNode)).mpr
        ⟨E.oldNode.injective,by simp [size]⟩
      exact bij.2
    have graph := oldGraph E none (fun i => ⟨fun h => (h (all i)).elim,by rintro ⟨a,h,_⟩; cases h⟩)
    obtain ⟨last,single⟩ := trace.singleResidual none (kept_initial E D graph hfree)
    obtain ⟨closed,nodes,_⟩ := single.noConversion rfl
    have both : Function.Surjective (E.oldNode.trans D.oldNode) := nodes.comp all
    let b := D.retainedOrdinary j
    have fresh' : b ∉ range (E.retainedOrdinary.trans D.retainedOrdinary) := by
      rintro ⟨i,eq⟩
      exact fresh ⟨i,D.retainedOrdinary.injective eq⟩
    have graph' := single.preservesGraph (range E.oldNode) graph
    rw [image_nodes E D,closed] at graph'
    refine ⟨⟨none,some b,graph',⟨by simp,?_,?_⟩,constant,Or.inl ⟨both,b,rfl,?_⟩⟩⟩
    · intro l eq
      rw [← Option.some.inj eq]
      exact fresh'
    · intro i hi _
      exact (hi (both i)).elim
    · rw [linear]
      ext x
      rfl
  · obtain ⟨j,eq⟩ := free
    have new : ∀ i, i ∉ range E.oldNode ↔ ∃ a, some j = some a ∧ i = E.signature.freeNode a := by
      intro i
      constructor
      · exact fun h => ⟨j,rfl,(only i h).trans eq.symm⟩
      · rintro ⟨a,ha,rfl⟩
        rw [← Option.some.inj ha,eq]
        exact fresh
    have graph := oldGraph E (some j) new
    have background : ResidualBackground E.flag (range E.oldNode) (range E.retainedOrdinary) (some j) none := by
      refine ⟨by simp,?_,?_⟩
      · intro _ h
        cases h
      intro i hi dep
      obtain ⟨a,_,eq⟩ := E.dependent_origin i dep
      exact (hi ⟨a,eq⟩).elim
    have kept : ∀ a, some a ≠ some j → D.oldNode (E.signature.freeNode a) ∈ range D.signature.freeNode := by
      intro a different
      have old : E.signature.freeNode a ∈ range E.oldNode := by
        by_contra no
        exact different ((graph.1 a).mp no).symm
      obtain ⟨i,eq'⟩ := old
      have free : i ∈ range F.freeNode := by
        by_contra dep
        exact (E.old_dependent i dep) ⟨a,eq'.symm⟩
      rw [← eq']
      exact hfree i free
    obtain ⟨last,single⟩ := trace.singleResidual (some j) kept
    obtain ⟨ordinary,rows⟩ := single.preservesBackground (range E.oldNode) (range E.retainedOrdinary) none graph background
    have graph' := single.preservesGraph (range E.oldNode) graph
    have first := single.preservesFirst (range E.oldNode) head graph fresh (fun i hi => by rw [only i hi])
    rw [image_nodes E D] at graph' first rows
    rw [image_ordinary E D] at rows
    refine ⟨⟨last,ordinary,graph',rows,constant,Or.inr ⟨D.oldNode head,first.1,?_,?_,linear⟩⟩⟩
    · rw [extendScaleCoefficient_old]
      exact unit
    · intro i hi
      refine ⟨first.2 i hi,fun ne => ?_⟩
      by_cases old : i ∈ range D.oldNode
      · obtain ⟨a,rfl⟩ := old
        have fresh' : a ∉ range E.oldNode := by
          rintro ⟨b,rfl⟩
          exact hi ⟨b,rfl⟩
        exact (ne (congrArg D.oldNode (only a fresh'))).elim
      · exact extendScaleCoefficient_new _ _ _ old

#print axioms normalized_chain

end Hilbert16.FlagSequences
