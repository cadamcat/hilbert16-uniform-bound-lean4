import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Tools.AffineInsertionShape
import Hilbert16.CleanRoom.Tools.ResidualGraphTrace
import Hilbert16.CleanRoom.Tools.SingleResidualTrace
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.LogarithmInsertion
/-! # Exact backgrounds along the normalized residual chain

At each nonterminal conversion the new logarithmic background is
zero. If the chain terminates in an ordinary residual, only the
last converted logarithmic row reads that ordinary coordinate.
Source: `02-flags.tex:159–188`, `05-elimination.tex:138–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FlagSequences

open Set Hilbert16.Blueprint

variable {m k n : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n}

/-- The selected ordinary residual, if present, is new. All new
dependent rows have zero background except for the final bounded
conversion, whose background is that residual coordinate. -/
def ResidualBackground (A : OrdinaryFlag F n) (S : Set (Fin m)) (H : Set (Fin n))
    (last : Option (Fin k)) (ordinary : Option (Fin n)) : Prop :=
  (last = none ↔ ordinary ≠ none) ∧
  (∀ j, ordinary = some j → j ∉ H) ∧
  ∀ i, i ∉ S → i ∉ range F.freeNode →
    (∀ j, ordinary = some j → (∀ l, l ∉ S → l ≤ i) →
      ∀ q, A.sequence.background q i = A.ordinary q j) ∧
    ((ordinary = none ∨ ∃ l, l ∉ S ∧ i < l) → ∀ q, A.sequence.background q i = 0)

namespace SingleResidualTrace

/-- The normalized background receipt is propagated through the
actual selections and conversions of the single residual. -/
theorem preservesBackground {E : RetainingExtension A} {start : Option (Fin k)}
    {last : Option (Fin E.freeCount)} (trace : SingleResidualTrace start E last) :
    ∀ (S : Set (Fin m)) (H : Set (Fin n)) (ordinary : Option (Fin n)),
      ResidualGraph F S start → ResidualBackground A S H start ordinary →
      ∃ out : Option (Fin E.ordinaryCount),
        ResidualBackground E.flag (E.oldNode '' S) (E.retainedOrdinary '' H) last out := by
  induction trace with
  | refl A start =>
    intro S H ordinary graph rows
    refine ⟨ordinary,?_⟩
    change ResidualBackground A (id '' S) (id '' H) start ordinary
    simpa only [Set.image_id] using rows
  | restrict A start s hs =>
    intro S H ordinary graph rows
    refine ⟨ordinary,?_⟩
    change ResidualBackground (restrictFlag A s hs) (id '' S) (id '' H) start ordinary
    rw [Set.image_id,Set.image_id]
    refine ⟨rows.1,rows.2.1,?_⟩
    intro i hi dep
    obtain ⟨lastRow,zero⟩ := rows.2.2 i hi dep
    exact ⟨fun j hj biggest q => lastRow j hj biggest (s q),fun h q => zero h (s q)⟩
  | @bounded m k n F A selected I shape all =>
    intro S H ordinary graph rows
    have no : ordinary = none := by
      by_contra some
      exact Option.some_ne_none _ (rows.1.mpr some)
    have bounded : ∃ j : Fin I.ordinaryCount, j ∉ range I.retainedOrdinary ∧
        ∀ q, I.flag.sequence.background q (I.oldNode (F.freeNode selected)) = I.flag.ordinary q j := by
      rcases shape with ⟨_,_,j,hj,bg⟩ | ⟨_,j,hj,_,_,_⟩
      · exact ⟨j,hj,bg⟩
      · exact (hj (all j)).elim
    obtain ⟨j,fresh,bg⟩ := bounded
    have parentFresh : I.oldNode (F.freeNode selected) ∉ I.oldNode '' S := by
      rintro ⟨i,hi,eq⟩
      exact ((graph.1 selected).mpr rfl) (I.oldNode.injective eq ▸ hi)
    refine ⟨some j,⟨by simp,?_,?_⟩⟩
    · intro l eq h
      obtain rfl := Option.some.inj eq
      obtain ⟨a,_,he⟩ := h
      exact fresh ⟨a,he⟩
    · intro i hi dep
      obtain ⟨a,rfl⟩ := all i
      have oldFresh : a ∉ S := fun h => hi ⟨a,h,rfl⟩
      by_cases parent : a = F.freeNode selected
      · subst a
        constructor
        · intro l eq _ q
          rw [← Option.some.inj eq]
          exact bg q
        · rintro (impossible | ⟨l,hl,lt⟩) q
          · cases impossible
          · obtain ⟨b,rfl⟩ := all l
            have bound := graph.2.1 selected rfl b (show b ∉ S from fun h => hl ⟨b,h,rfl⟩)
            exact ((not_lt_of_ge (I.oldNode.monotone bound)) lt).elim
      · have oldDep : a ∉ range F.freeNode := fun h => dep ((I.free_preservation a h).mpr parent)
        have less := lt_of_le_of_ne (graph.2.1 selected rfl a oldFresh) parent
        have zero (q : ℕ) : I.flag.sequence.background q (I.oldNode a) = 0 := by
          rw [I.old_background _ _ oldDep]
          exact (rows.2.2 a oldFresh oldDep).2 (Or.inl no) _
        exact ⟨fun _ _ biggest _ => ((not_lt_of_ge (biggest _ parentFresh)) (I.oldNode.strictMono less)).elim,
          fun _ q => zero q⟩
  | @free m k n F A selected I shape child childFresh only =>
    intro S H ordinary graph rows
    have no : ordinary = none := by
      by_contra some
      exact Option.some_ne_none _ (rows.1.mpr some)
    have bg : ∀ q, I.flag.sequence.background q (I.oldNode (F.freeNode selected)) = 0 := by
      rcases shape with ⟨size,_,_,_,_⟩ | ⟨_,j,hj,_,_,zero⟩
      · have all : Function.Surjective I.oldNode := by
          have bij := (Fintype.bijective_iff_injective_and_card (⇑I.oldNode)).mpr
            ⟨I.oldNode.injective,by simp [size]⟩
          exact bij.2
        exact (childFresh (all _)).elim
      · exact zero
    refine ⟨none,?_⟩
    refine ⟨by simp,?_,?_⟩
    · intro _ h
      cases h
    intro i hi dep
    have old : i ∈ range I.oldNode := by
      by_contra fresh
      exact dep (I.new_free i fresh)
    obtain ⟨a,rfl⟩ := old
    have fresh : a ∉ S := fun h => hi ⟨a,h,rfl⟩
    refine ⟨?_,fun _ q => ?_⟩
    · intro _ h
      cases h
    by_cases parent : a = F.freeNode selected
    · rw [parent]
      exact bg q
    · have oldDep : a ∉ range F.freeNode := fun h => dep ((I.free_preservation a h).mpr parent)
      change I.flag.sequence.background q (I.oldNode a) = 0
      rw [I.old_background _ _ oldDep]
      exact (rows.2.2 a fresh oldDep).2 (Or.inl no) _
  | @trans m k n F A E D start middleLast last before after ihBefore ihAfter =>
    intro S H ordinary graph rows
    obtain ⟨middle,h⟩ := ihBefore S H ordinary graph rows
    obtain ⟨out,h'⟩ := ihAfter (E.oldNode '' S) (E.retainedOrdinary '' H) middle
      (before.preservesGraph S graph) h
    refine ⟨out,?_⟩
    change ResidualBackground D.flag ((fun x => D.oldNode (E.oldNode x)) '' S)
      ((fun x => D.retainedOrdinary (E.retainedOrdinary x)) '' H) last out
    simpa only [Set.image_image] using h'

end SingleResidualTrace

#print axioms SingleResidualTrace.preservesBackground

end Hilbert16.FlagSequences
