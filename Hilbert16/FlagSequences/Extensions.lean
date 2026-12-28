import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.LogarithmInsertion
/-!
# Composition of exact flag extensions

Finite refinements compose their selected subsequences, retained ordinary
coordinates, old-node embeddings and unchanged dependent coefficient rows.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- An exact flag extension retaining every ordinary coordinate. -/
structure RetainingExtension {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) extends FlagExtension A where
  retainedOrdinary : Fin n ↪ Fin ordinaryCount
  retained_values : ∀ q i,
    flag.ordinary q (retainedOrdinary i) = A.ordinary (subsequence q) i

/-- The identity extension. -/
def RetainingExtension.refl {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n) :
    RetainingExtension A where
  scaleCount := m
  freeCount := k
  ordinaryCount := n
  signature := F
  flag := A
  subsequence := id
  strictMono := strictMono_id
  oldNode := (OrderIso.refl _).toOrderEmbedding
  old_scale := by intros; rfl
  old_dependent := by intros; assumption
  old_background := by intros; rfl
  old_coefficient := by intros; rfl
  no_new_old_terms := by intro i hi j hj; exact (hj ⟨j, rfl⟩).elim
  retainedOrdinary := Function.Embedding.refl _
  retained_values := by intros; rfl

/-- Restricting a flag selects a subsequence without changing any coordinate. -/
def RetainingExtension.restrict {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) : RetainingExtension A where
  scaleCount := m
  freeCount := k
  ordinaryCount := n
  signature := F
  flag := restrictFlag A φ hφ
  subsequence := φ
  strictMono := hφ
  oldNode := (OrderIso.refl _).toOrderEmbedding
  old_scale := by intros; rfl
  old_dependent := by intros; assumption
  old_background := by intros; rfl
  old_coefficient := by intros; rfl
  no_new_old_terms := by intro i hi j hj; exact (hj ⟨j, rfl⟩).elim
  retainedOrdinary := Function.Embedding.refl _
  retained_values := by intros; rfl

/-- Regard logarithm insertion as an ordinary-coordinate retaining extension. -/
def FreeResidualInsertion.retaining {m k n : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n}
    {selected : Fin k} (I : FreeResidualInsertion A selected) : RetainingExtension A where
  toFlagExtension := I.toFlagExtension
  retainedOrdinary := I.retainedOrdinary
  retained_values := I.retained_values

/-- Exact extension data compose, including the zero coefficients at every
new node in an old dependent row. -/
def RetainingExtension.trans {m k n : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n}
    (E : RetainingExtension A) (D : RetainingExtension E.flag) : RetainingExtension A where
  scaleCount := D.scaleCount
  freeCount := D.freeCount
  ordinaryCount := D.ordinaryCount
  signature := D.signature
  flag := D.flag
  subsequence := E.subsequence ∘ D.subsequence
  strictMono := E.strictMono.comp D.strictMono
  oldNode := E.oldNode.trans D.oldNode
  old_scale := by
    intro q i
    rw [RelEmbedding.coe_trans, Function.comp_apply, D.old_scale, E.old_scale]
    rfl
  old_dependent := fun i hi => D.old_dependent (E.oldNode i) (E.old_dependent i hi)
  old_background := by
    intro q i hi
    rw [RelEmbedding.coe_trans, Function.comp_apply,
      D.old_background q (E.oldNode i) (E.old_dependent i hi), E.old_background _ i hi]
    rfl
  old_coefficient := by
    intro i hi j
    rw [RelEmbedding.coe_trans, Function.comp_apply, Function.comp_apply,
      D.old_coefficient (E.oldNode i) (E.old_dependent i hi), E.old_coefficient i hi j]
  no_new_old_terms := by
    intro i hi j hj
    change D.signature.coefficient (D.oldNode (E.oldNode i)) j = 0
    by_cases hjD : j ∈ Set.range D.oldNode
    · obtain ⟨l, rfl⟩ := hjD
      rw [D.old_coefficient (E.oldNode i) (E.old_dependent i hi)]
      apply E.no_new_old_terms i hi
      rintro ⟨a, ha⟩
      exact hj ⟨a, congrArg D.oldNode ha⟩
    · exact D.no_new_old_terms (E.oldNode i) (E.old_dependent i hi) j hjD
  retainedOrdinary := E.retainedOrdinary.trans D.retainedOrdinary
  retained_values := by
    intro q i
    rw [Function.Embedding.trans_apply, D.retained_values, E.retained_values]
    rfl

/-- A saturated retaining extension is precisely a saturation certificate. -/
def RetainingExtension.saturation {m k n : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n}
    (E : RetainingExtension A) (h : Saturated E.flag.sequence) : FlagSaturation A where
  toFlagExtension := E.toFlagExtension
  saturated := h
  retainedOrdinary := E.retainedOrdinary
  retained_values := E.retained_values

#print axioms RetainingExtension.trans

end Hilbert16.FlagSequences
