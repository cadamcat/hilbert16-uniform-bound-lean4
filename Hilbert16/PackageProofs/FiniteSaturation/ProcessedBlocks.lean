import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FiniteSaturation.ExactTransport
import Hilbert16.PackageProofs.FiniteSaturation.HeightBlocks
import Hilbert16.PackageProofs.FiniteSaturation.HeightBounds
import Hilbert16.PackageProofs.FiniteSaturation.LogComparisons
import Hilbert16.PackageProofs.FiniteSaturation.LogarithmicCuts
/-!
# Progress through the dependent height blocks

A processed barrier records the blocks whose dependent/free cuts are already
established. Resolving the first remaining block preserves those cuts and
strictly reduces the finite set of dependent nodes still to be processed.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteSaturation

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- A dependent node below the processed blocks. With no barrier all dependent
nodes remain to be processed. Source: 02-flags.tex:132–156. -/
def UnprocessedDependent {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (barrier : Option (Fin m)) (i : Fin m) : Prop :=
  i ∉ Set.range F.freeNode ∧ match barrier with
    | none => True
    | some p => p < i ∧ ¬ SameHeight A p i

/-- The actual finite set used as the outer termination measure. -/
def unprocessedDependents {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (barrier : Option (Fin m)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (UnprocessedDependent A barrier)

@[simp] theorem mem_unprocessedDependents {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {barrier : Option (Fin m)} {i : Fin m} :
    i ∈ unprocessedDependents A barrier ↔ UnprocessedDependent A barrier i := by
  classical
  simp only [unprocessedDependents, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every dependent node outside the remaining set has its full cut against
all free nodes in its height block. -/
def ProcessedSaturationCut {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (barrier : Option (Fin m)) : Prop :=
  ∀ i j, i ∉ Set.range F.freeNode → j ∈ Set.range F.freeNode →
    ¬ UnprocessedDependent A barrier i → SameHeight A i j →
    i < j ∧ SmallLog (fun q => A.scale q j) (fun q => A.scale q i)

/-- Before any block has been processed the cut invariant is vacuous. -/
theorem processed_cut_initial {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) : ProcessedSaturationCut A none := by
  intro i j hi hj hprocessed hclass
  exact (hprocessed ⟨hi, trivial⟩).elim

/-- A dependent node below the current block is still unprocessed relative
to the previous barrier. -/
theorem unprocessed_below_current {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {barrier : Option (Fin m)} {d reference a : Fin m}
    (hd : UnprocessedDependent A barrier d) (hclass : SameHeight A d reference)
    (hbelow : reference < a) (ha : a ∉ Set.range F.freeNode) :
    UnprocessedDependent A barrier a := by
  cases barrier with
  | none => exact ⟨ha, trivial⟩
  | some p =>
    exact ⟨ha, after_later_height_class A hd.2.1 hd.2.2 hclass hbelow⟩

/-- Exact retained nodes and controlled new dependents make the actual
remaining set a subset of the old set with the resolved node removed.
Source: 02-flags.tex:132–156. -/
theorem unprocessed_after_extension_subset {m k M K : ℕ}
    {F : FlagSignature m k} {G : FlagSignature M K}
    (A : FlagSequence F) (B : FlagSequence G) (e : Fin m ↪o Fin M)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hscale : ∀ q i, B.scale q (e i) = A.scale (σ q) i)
    (hA : HeightSeparated A) {barrier : Option (Fin m)} {d reference : Fin m}
    (hd : UnprocessedDependent A barrier d) (hclass : SameHeight A d reference)
    (hdependent : ∀ j, j ∉ Set.range G.freeNode →
      (∃ a, a ∉ Set.range F.freeNode ∧ e a = j) ∨ SameHeight B j (e reference)) :
    unprocessedDependents B (some (e reference)) ⊆
      ((unprocessedDependents A barrier).erase d).map e.toEmbedding := by
  classical
  intro j hj
  have hnew := mem_unprocessedDependents.mp hj
  rcases hdependent j hnew.1 with ⟨a, ha, rfl⟩ | hcurrent
  · have hbelow : reference < a := e.lt_iff_lt.mp hnew.2.1
    have haOld := unprocessed_below_current hd hclass hbelow ha
    have hnotClass : ¬ SameHeight A reference a := by
      intro h
      exact hnew.2.2 ((retained_selected_height_iff A B e σ hσ hscale hA reference a).mpr h)
    have hne : a ≠ d := by
      intro heq
      subst a
      exact hnotClass ⟨hclass.2, hclass.1⟩
    exact Finset.mem_map.mpr ⟨a,
      Finset.mem_erase.mpr ⟨hne, mem_unprocessedDependents.mpr haOld⟩, rfl⟩
  · exact (hnew.2.2 ⟨hcurrent.2, hcurrent.1⟩).elim

/-- The actual remaining dependent-node count strictly decreases.
Source: 02-flags.tex:132–156. -/
theorem unprocessed_count_after_extension {m k M K : ℕ}
    {F : FlagSignature m k} {G : FlagSignature M K}
    (A : FlagSequence F) (B : FlagSequence G) (e : Fin m ↪o Fin M)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hscale : ∀ q i, B.scale q (e i) = A.scale (σ q) i)
    (hA : HeightSeparated A) {barrier : Option (Fin m)} {d reference : Fin m}
    (hd : UnprocessedDependent A barrier d) (hclass : SameHeight A d reference)
    (hdependent : ∀ j, j ∉ Set.range G.freeNode →
      (∃ a, a ∉ Set.range F.freeNode ∧ e a = j) ∨ SameHeight B j (e reference)) :
    (unprocessedDependents B (some (e reference))).card <
      (unprocessedDependents A barrier).card := by
  classical
  have hle := Finset.card_le_card
    (unprocessed_after_extension_subset A B e σ hσ hscale hA hd hclass hdependent)
  rw [Finset.card_map] at hle
  exact hle.trans_lt (Finset.card_erase_lt_of_mem (mem_unprocessedDependents.mpr hd))

/-- A resolved block preserves all earlier cuts, including comparisons
against new free residuals. Source: 02-flags.tex:132–156. -/
theorem processed_cut_after_extension {m k M K : ℕ}
    {F : FlagSignature m k} {G : FlagSignature M K}
    (A : FlagSequence F) (B : FlagSequence G) (e : Fin m ↪o Fin M)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hscale : ∀ q i, B.scale q (e i) = A.scale (σ q) i)
    (hA : HeightSeparated A) {barrier : Option (Fin m)}
    (hcut : ProcessedSaturationCut A barrier) {d reference : Fin m}
    (hfirst : ∀ a, UnprocessedDependent A barrier a → d ≤ a)
    (hclass : SameHeight A d reference)
    (hdependent : ∀ j, j ∉ Set.range G.freeNode →
      (∃ a, a ∉ Set.range F.freeNode ∧ e a = j) ∨ SameHeight B j (e reference))
    (hfree : ∀ j, j ∈ Set.range G.freeNode →
      (∃ a, a ∈ Set.range F.freeNode ∧ e a = j) ∨
      SmallLog (fun q => B.scale q j) (fun q => A.scale (σ q) reference))
    (hblock : ∀ i j, i ∉ Set.range G.freeNode → j ∈ Set.range G.freeNode →
      SameHeight B i (e reference) → SameHeight B i j →
      i < j ∧ SmallLog (fun q => B.scale q j) (fun q => B.scale q i)) :
    ProcessedSaturationCut B (some (e reference)) := by
  intro i j hi hj hprocessed hheight
  rcases hdependent i hi with ⟨a, ha, rfl⟩ | hcurrent
  · by_cases haclass : SameHeight B (e a) (e reference)
    · exact hblock _ _ hi hj haclass hheight
    · have haref : a ≤ reference := by
        by_contra hnot
        have hbelow := e.strictMono (lt_of_not_ge hnot)
        exact hprocessed ⟨hi, hbelow, fun h => haclass ⟨h.2, h.1⟩⟩
      have haProcessed : ¬ UnprocessedDependent A barrier a := by
        intro hau
        have hsame := (sameHeight_between A (hfirst a hau) haref hclass).2
        exact haclass ((retained_selected_height_iff A B e σ hσ hscale hA a reference).mpr hsame)
      rcases hfree j hj with ⟨b, hb, rfl⟩ | hsmall
      · have hsame := (retained_selected_height_iff A B e σ hσ hscale hA a b).mp hheight
        obtain ⟨hab, hsmall⟩ := hcut a b ha hb haProcessed hsame
        refine ⟨e.strictMono hab, ?_⟩
        simpa only [SmallLog, hscale, Function.comp_def] using hsmall.comp hσ.tendsto_atTop
      · have hlower := retained_lowerLog (f := fun q => A.scale q a)
          σ hσ (fun q => hscale q a) (lowerLog_of_index_le A haref)
        exact reference_logarithmic_cut ((A.diverges reference).comp hσ.tendsto_atTop) hsmall hlower
  · exact hblock _ _ hi hj hcurrent hheight

end Hilbert16.PackageProofs.FiniteSaturation
