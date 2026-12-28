import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Jets
/-!
# Derivative words under an affine change of ordinary inputs

A new derivative word expands into the old words with nonzero coefficient. A
finite set of new words is pushed to the set of all its expansions, and a finite
set of old words is pulled back to the new words of bounded length all of whose
expansions it contains. Both operations keep sets closed under subwords.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

variable {n k : ℕ} (L : Space n ≃L[ℝ] Space n)

local notation "Slot" => ComplexDerivativeSlot (n + k)

theorem wordCoeff_cons (s s' : Slot) (w v : List Slot) :
    wordCoeff L (s :: w) (s' :: v) = slotCoeff L s s' * wordCoeff L w v := rfl

theorem wordCoeff_ne_zero_length {w v : List Slot} (h : wordCoeff L w v ≠ 0) :
    v.length = w.length := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => exact absurd rfl h
  | cons s w ih =>
    cases v with
    | nil => exact absurd rfl h
    | cons s' v =>
      rw [wordCoeff_cons] at h
      simp [ih (right_ne_zero_of_mul h)]

/-- Every slot has a direction of nonzero coefficient in its image. -/
theorem exists_slotCoeff_ne (s : Slot) : ∃ s' : Slot, slotCoeff L s s' ≠ 0 := by
  obtain ⟨j, ι⟩ := s
  refine Fin.addCases (fun i => ?_) (fun j => ?_) j
  · have hne : L (Pi.single i 1) ≠ 0 := by
      intro h
      have : (Pi.single i (1 : ℝ) : Space n) = 0 := L.injective (by rw [h, map_zero])
      have h1 := congrFun this i
      simp at h1
    obtain ⟨i', hi'⟩ := Function.ne_iff.mp hne
    refine ⟨(Fin.castAdd k i', ι), ?_⟩
    simpa [slotCoeff] using hi'
  · exact ⟨(Fin.natAdd n j, ι), by simp [slotCoeff]⟩

/-- Subwords of an expansion are expansions of subwords. -/
theorem exists_sublist_of_expansion {w v u : List Slot} (h : wordCoeff L w v ≠ 0)
    (hu : u.Sublist v) : ∃ w', w'.Sublist w ∧ wordCoeff L w' u ≠ 0 := by
  induction hu generalizing w with
  | slnil => exact ⟨[], List.nil_sublist _, by simp [wordCoeff]⟩
  | cons a _ ih =>
    cases w with
    | nil => exact absurd rfl h
    | cons s w =>
      rw [wordCoeff_cons] at h
      obtain ⟨w', hw', hc⟩ := ih (right_ne_zero_of_mul h)
      exact ⟨w', hw'.cons s, hc⟩
  | cons_cons a _ ih =>
    cases w with
    | nil => exact absurd rfl h
    | cons s w =>
      rw [wordCoeff_cons] at h
      obtain ⟨w', hw', hc⟩ := ih (right_ne_zero_of_mul h)
      exact ⟨s :: w', hw'.cons₂ s, by rw [wordCoeff_cons]; exact mul_ne_zero (left_ne_zero_of_mul h) hc⟩

/-- Expansions of subwords are subwords of expansions. -/
theorem exists_expansion_of_sublist {u w v' : List Slot} (h : wordCoeff L u v' ≠ 0)
    (hu : u.Sublist w) : ∃ v, wordCoeff L w v ≠ 0 ∧ v'.Sublist v := by
  induction hu generalizing v' with
  | slnil =>
    cases v' with
    | nil => exact ⟨[], by simp [wordCoeff], List.Sublist.slnil⟩
    | cons _ _ => exact absurd rfl h
  | cons s _ ih =>
    obtain ⟨v0, hv0, hsub⟩ := ih h
    obtain ⟨s', hs'⟩ := exists_slotCoeff_ne L s
    exact ⟨s' :: v0, by rw [wordCoeff_cons]; exact mul_ne_zero hs' hv0, hsub.cons s'⟩
  | cons_cons s _ ih =>
    cases v' with
    | nil => exact absurd rfl h
    | cons a v0' =>
      rw [wordCoeff_cons] at h
      obtain ⟨v0, hv0, hsub⟩ := ih (right_ne_zero_of_mul h)
      exact ⟨a :: v0, by rw [wordCoeff_cons]; exact mul_ne_zero (left_ne_zero_of_mul h) hv0,
        hsub.cons₂ a⟩

/-- All words of a given length. -/
def wordsOfLength (l : ℕ) : Finset (List Slot) :=
  (Finset.univ : Finset (Fin l → Slot)).image List.ofFn

theorem mem_wordsOfLength {l : ℕ} {v : List Slot} : v ∈ wordsOfLength l ↔ v.length = l := by
  constructor
  · intro hv
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hv
    simp
  · intro hv
    subst hv
    exact Finset.mem_image.mpr ⟨v.get, Finset.mem_univ _, List.ofFn_get v⟩

/-- All words of length at most `N`. -/
def wordsUpTo (N : ℕ) : Finset (List Slot) :=
  (Finset.range (N + 1)).biUnion wordsOfLength

theorem mem_wordsUpTo {N : ℕ} {v : List Slot} : v ∈ wordsUpTo N ↔ v.length ≤ N := by
  simp only [wordsUpTo, Finset.mem_biUnion, Finset.mem_range, mem_wordsOfLength]
  constructor
  · rintro ⟨l, hl, rfl⟩; omega
  · intro h; exact ⟨v.length, by omega, rfl⟩

/-- The old words with nonzero coefficient in the expansion of a new word. -/
def expandSet (w : List Slot) : Finset (List Slot) :=
  (wordsOfLength w.length).filter fun v => wordCoeff L w v ≠ 0

theorem mem_expandSet {w v : List Slot} : v ∈ expandSet L w ↔ wordCoeff L w v ≠ 0 := by
  simp only [expandSet, Finset.mem_filter, mem_wordsOfLength]
  exact ⟨fun h => h.2, fun h => ⟨wordCoeff_ne_zero_length L h, h⟩⟩

/-- Push a set of new words to all their expansions. -/
def pushWords (S : Finset (List Slot)) : Finset (List Slot) :=
  S.biUnion (expandSet L)

theorem mem_pushWords {S : Finset (List Slot)} {v : List Slot} :
    v ∈ pushWords L S ↔ ∃ w ∈ S, wordCoeff L w v ≠ 0 := by
  simp [pushWords, mem_expandSet]

theorem pushWords_mono {S S' : Finset (List Slot)} (h : S ⊆ S') :
    pushWords L S ⊆ pushWords L S' :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

theorem pushWords_sublistClosed {S : Finset (List Slot)} (hS : SublistClosed S) :
    SublistClosed (pushWords L S) := by
  intro v hv u hu
  obtain ⟨w, hw, hc⟩ := (mem_pushWords L).mp hv
  obtain ⟨w', hw', hc'⟩ := exists_sublist_of_expansion L hc hu
  exact (mem_pushWords L).mpr ⟨w', hS w hw w' hw', hc'⟩

/-- The maximal length of a finite set of words. -/
def maxLength (S : Finset (List Slot)) : ℕ := S.sup List.length

theorem length_le_maxLength {S : Finset (List Slot)} {w : List Slot} (hw : w ∈ S) :
    w.length ≤ maxLength S :=
  Finset.le_sup (f := List.length) hw

/-- Pull a set of old words back to the new words all of whose expansions it
contains. -/
def pullWords (S : Finset (List Slot)) : Finset (List Slot) :=
  (wordsUpTo (maxLength S)).filter fun w => expandSet L w ⊆ S

theorem mem_pullWords {S : Finset (List Slot)} {w : List Slot} :
    w ∈ pullWords L S ↔ w.length ≤ maxLength S ∧ expandSet L w ⊆ S := by
  simp [pullWords, mem_wordsUpTo]

theorem pullWords_sublistClosed {S : Finset (List Slot)} (hS : SublistClosed S) :
    SublistClosed (pullWords L S) := by
  intro w hw u hu
  rw [mem_pullWords] at hw ⊢
  refine ⟨hu.length_le.trans hw.1, ?_⟩
  intro v' hv'
  rw [mem_expandSet] at hv'
  obtain ⟨v, hv, hsub⟩ := exists_expansion_of_sublist L hv' hu
  exact hS v (hw.2 ((mem_expandSet L).mpr hv)) v' hsub

theorem expandSet_nonempty (w : List Slot) : (expandSet L w).Nonempty := by
  obtain ⟨v, hv, -⟩ := exists_expansion_of_sublist L (u := []) (v' := []) (by simp [wordCoeff])
    (List.nil_sublist w)
  exact ⟨v, (mem_expandSet L).mpr hv⟩

theorem subset_pullWords_pushWords (S : Finset (List Slot)) :
    S ⊆ pullWords L (pushWords L S) := by
  intro w hw
  rw [mem_pullWords]
  refine ⟨?_, fun v hv => (mem_pushWords L).mpr ⟨w, hw, (mem_expandSet L).mp hv⟩⟩
  obtain ⟨v, hv⟩ := expandSet_nonempty L w
  have hlen := wordCoeff_ne_zero_length L ((mem_expandSet L).mp hv)
  rw [← hlen]
  exact length_le_maxLength ((mem_pushWords L).mpr ⟨w, hw, (mem_expandSet L).mp hv⟩)

theorem pushWords_pullWords_subset (S : Finset (List Slot)) :
    pushWords L (pullWords L S) ⊆ S := by
  intro v hv
  obtain ⟨w, hw, hc⟩ := (mem_pushWords L).mp hv
  exact ((mem_pullWords L).mp hw).2 ((mem_expandSet L).mpr hc)

end Hilbert16.OrdinaryPacketPackages
