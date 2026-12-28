import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Tools.AffineAddedRows
import Hilbert16.CleanRoom.Tools.AffineInsertionShape
import Hilbert16.CleanRoom.Tools.NormalizedSaturationTrace
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.LogarithmInsertion
/-! # The single unprotected residual in the actual saturation

Every originally protected free node is kept. Each logarithm
conversion must therefore convert the current unique unprotected
residual, either replacing it by its one free child or ending in
an ordinary residual. Source: `02-flags.tex:120–158,159–188`,
`05-elimination.tex:138–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FlagSequences

open Filter Set Hilbert16.Blueprint
open scoped Topology

/-- The selected chain of conversions, with the current free
residual recorded at both ends. `none` is the state after the
ordinary residual has been introduced. -/
inductive SingleResidualTrace : ∀ {m k n : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n},
    Option (Fin k) → (E : RetainingExtension A) → Option (Fin E.freeCount) → Prop where
  | refl {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n) (start : Option (Fin k)) :
      SingleResidualTrace start (RetainingExtension.refl A) start
  | restrict {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n) (start : Option (Fin k))
      (s : ℕ → ℕ) (hs : StrictMono s) : SingleResidualTrace start (RetainingExtension.restrict A s hs) start
  | bounded {m k n : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n} {selected : Fin k}
      (I : FreeResidualInsertion A selected) (shape : I.NormalizedShape)
      (all : Function.Surjective I.oldNode) : SingleResidualTrace (some selected) I.retaining none
  | free {m k n : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n} {selected : Fin k}
      (I : FreeResidualInsertion A selected) (shape : I.NormalizedShape) (child : Fin I.freeCount)
      (fresh : I.signature.freeNode child ∉ range I.oldNode)
      (only : ∀ j, j ∉ range I.oldNode → j = I.signature.freeNode child) :
      SingleResidualTrace (some selected) I.retaining (some child)
  | trans {m k n : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n}
      {E : RetainingExtension A} {D : RetainingExtension E.flag}
      {start : Option (Fin k)} {middle : Option (Fin E.freeCount)} {last : Option (Fin D.freeCount)}
      (first : SingleResidualTrace start E middle) (second : SingleResidualTrace middle D last) :
      SingleResidualTrace start (E.trans D) last

private theorem retained_free_origin {m k n : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n}
    {selected : Fin k} (I : FreeResidualInsertion A selected) (j : Fin I.freeCount)
    (old : I.signature.freeNode j ∈ range I.oldNode) :
    ∃ i : Fin k, some i ≠ some selected ∧ I.oldNode (F.freeNode i) = I.signature.freeNode j := by
  obtain ⟨i,eq⟩ := old
  have free : i ∈ range F.freeNode := by
    by_contra dep
    exact (I.old_dependent i dep) ⟨j,eq.symm⟩
  obtain ⟨l,rfl⟩ := free
  have kept : I.oldNode (F.freeNode l) ∈ range I.signature.freeNode := ⟨j,eq.symm⟩
  have distinct := (I.free_preservation _ ⟨l,rfl⟩).mp kept
  exact ⟨l,fun h => distinct (congrArg F.freeNode (Option.some.inj h)), eq⟩

namespace SingleResidualTrace

/-- Every final free node other than the current residual is the
image of an earlier free node that was not the selected residual. -/
theorem free_origin {m k n : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n}
    {E : RetainingExtension A} {start : Option (Fin k)} {last : Option (Fin E.freeCount)}
    (trace : SingleResidualTrace start E last) : ∀ j, some j ≠ last →
    ∃ i, some i ≠ start ∧ E.oldNode (F.freeNode i) = E.signature.freeNode j := by
  induction trace with
  | refl A start => exact fun j h => ⟨j,h,rfl⟩
  | restrict A start s hs => exact fun j h => ⟨j,h,rfl⟩
  | bounded I shape all =>
    intro j _
    exact retained_free_origin I j (all (I.signature.freeNode j))
  | free I shape child fresh only =>
    intro j distinct
    have old : I.signature.freeNode j ∈ range I.oldNode := by
      by_contra no
      exact distinct (congrArg some (I.signature.freeNode.injective (only _ no)))
    exact retained_free_origin I j old
  | trans first second before after =>
    intro j notLast
    obtain ⟨l,mid,eq⟩ := after j notLast
    obtain ⟨i,initial,old⟩ := before l mid
    exact ⟨i,initial,(congrArg _ old).trans eq⟩

end SingleResidualTrace

/-- Protection of all but the selected original free node forces the
entire normalized saturation to trace one residual chain. -/
theorem RetainingTrace.singleResidual {m k n : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n}
    {E : RetainingExtension A} (trace : RetainingTrace E) :
    ∀ start : Option (Fin k),
      (∀ j, some j ≠ start → E.oldNode (F.freeNode j) ∈ range E.signature.freeNode) →
      ∃ last : Option (Fin E.freeCount), SingleResidualTrace start E last := by
  induction trace with
  | refl A => exact fun start _ => ⟨start,SingleResidualTrace.refl A start⟩
  | restrict A s hs => exact fun start _ => ⟨start,SingleResidualTrace.restrict A start s hs⟩
  | @insertion m k n F A selected I rows shape =>
    intro start fixed
    have active : some selected = start := by
      by_contra different
      have kept := fixed selected different
      exact ((I.free_preservation _ ⟨selected,rfl⟩).mp kept) rfl
    subst start
    have certificate := shape
    rcases certificate with ⟨size,_,_,_,_⟩ | ⟨_,j,fresh,only,_,_⟩
    · have all : Function.Surjective I.oldNode := by
        have bij := (Fintype.bijective_iff_injective_and_card (⇑I.oldNode)).mpr
          ⟨I.oldNode.injective,by simp [size]⟩
        exact bij.2
      exact ⟨none,SingleResidualTrace.bounded I shape all⟩
    · obtain ⟨child,eq⟩ := I.new_free j fresh
      have childFresh : I.signature.freeNode child ∉ range I.oldNode := eq.symm ▸ fresh
      have childOnly : ∀ l, l ∉ range I.oldNode → l = I.signature.freeNode child := by
        intro l hl
        exact (only l hl).trans eq.symm
      exact ⟨some child,SingleResidualTrace.free I shape child childFresh childOnly⟩
  | @trans m k n F A E D before after ihBefore ihAfter =>
    intro start fixed
    have kept : ∀ j, some j ≠ start → E.oldNode (F.freeNode j) ∈ range E.signature.freeNode := by
      intro j hj
      by_contra dep
      exact (D.old_dependent (E.oldNode (F.freeNode j)) dep) (fixed j hj)
    obtain ⟨middle,first⟩ := ihBefore start kept
    have keptAfter : ∀ j, some j ≠ middle → D.oldNode (E.signature.freeNode j) ∈ range D.signature.freeNode := by
      intro j hj
      obtain ⟨i,hi,eq⟩ := first.free_origin j hj
      rw [←eq]
      exact fixed i hi
    obtain ⟨last,second⟩ := ihAfter middle keptAfter
    exact ⟨last,SingleResidualTrace.trans first second⟩

#print axioms SingleResidualTrace.free_origin
#print axioms RetainingTrace.singleResidual

end Hilbert16.FlagSequences
