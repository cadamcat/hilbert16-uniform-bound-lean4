import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketTests
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.OrdinaryPacketPackages.Passive.Words
/-! # Pushed and pulled derivative words of a passive extension -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

/-- An old slot below the retained ordinary coordinates keeps its position. -/
private theorem passiveInputIndex_val_of_lt (n q k : ℕ) {i : Fin (n + k)} (hi : i.val < n) :
    (passiveInputIndex n q k i).val = i.val := by
  have h : i = Fin.castAdd k ⟨i.val, hi⟩ := Fin.ext rfl
  rw [h]
  simp only [passiveInputIndex, Fin.addCases_left, Fin.val_castAdd]

/-- An old slot above the retained ordinary coordinates is shifted by the
passive inputs. -/
private theorem passiveInputIndex_val_of_le (n q k : ℕ) {i : Fin (n + k)} (hi : n ≤ i.val) :
    (passiveInputIndex n q k i).val = i.val + q := by
  have hlt : i.val - n < k := by omega
  have h : i = Fin.natAdd n ⟨i.val - n, hlt⟩ := by
    apply Fin.ext
    simp only [Fin.val_natAdd]
    omega
  rw [h]
  simp only [passiveInputIndex, Fin.addCases_right, Fin.val_natAdd]
  omega

/-- The index map that skips the passive inputs is injective. -/
private theorem passiveInputIndex_injective (n q k : ℕ) :
    Function.Injective (passiveInputIndex n q k) := by
  intro i j h
  have hv : (passiveInputIndex n q k i).val = (passiveInputIndex n q k j).val := by rw [h]
  apply Fin.ext
  by_cases hi : i.val < n
  · rw [passiveInputIndex_val_of_lt n q k hi] at hv
    by_cases hj : j.val < n
    · rw [passiveInputIndex_val_of_lt n q k hj] at hv
      exact hv
    · rw [passiveInputIndex_val_of_le n q k (by omega : n ≤ j.val)] at hv
      omega
  · rw [passiveInputIndex_val_of_le n q k (by omega : n ≤ i.val)] at hv
    by_cases hj : j.val < n
    · rw [passiveInputIndex_val_of_lt n q k hj] at hv
      omega
    · rw [passiveInputIndex_val_of_le n q k (by omega : n ≤ j.val)] at hv
      omega

/-- A slot map between the old and the extended inputs is injective. -/
private theorem passiveLiftSlot_injective (n q k : ℕ) :
    Function.Injective (passiveLiftSlot n q k) := by
  intro s t h
  have h1 : s.1 = t.1 := passiveInputIndex_injective n q k (by
    simpa only [passiveLiftSlot] using congrArg Prod.fst h)
  have h2 : s.2 = t.2 := by
    simpa only [passiveLiftSlot] using congrArg Prod.snd h
  exact Prod.ext h1 h2

/-- The old words whose image lies in a set of new words are exactly those
whose image it contains. -/
private theorem mem_passivePushWords
    {n q k : ℕ} {S : Finset (List (ComplexDerivativeSlot ((n + q) + k)))}
    {v : List (ComplexDerivativeSlot (n + k))} :
    v ∈ passivePushWords (q := q) S ↔ passiveLiftWord n q k v ∈ S := by
  constructor
  · intro hv
    rw [passivePushWords] at hv
    exact (Finset.mem_filter.mp hv).2
  · intro hv
    refine Finset.mem_filter.mpr ⟨?_, hv⟩
    rw [mem_wordsUpTo]
    simpa only [passiveLiftWord, List.length_map] using
      length_le_maxLength (n := n + q) (k := k) (S := S) hv

/-- The image of a set of old words consists of the images. -/
private theorem mem_passivePullWords
    {n q k : ℕ} {S : Finset (List (ComplexDerivativeSlot (n + k)))}
    {w : List (ComplexDerivativeSlot ((n + q) + k))} :
    w ∈ passivePullWords (q := q) S ↔ ∃ v ∈ S, passiveLiftWord n q k v = w := by
  simp only [passivePullWords, Finset.mem_image]

/-- The slot map skipping the passive inputs is injective; pushed words are the
old words whose image is requested, pulled words are the images; both keep
subword closure, push after pull is the identity, pull after push only drops
words, both are monotone, and unions of subword-closed sets are subword closed.
Source: 04-calculus.tex:34–42 (finite derivative orders of a request),
1089–1144 (passive inputs). -/
theorem passiveWordFacts (n q k : ℕ) : PassiveWordFacts n q k := by
  have hinj : Function.Injective (passiveLiftSlot n q k) := passiveLiftSlot_injective n q k
  have hmap : Function.Injective (List.map (passiveLiftSlot n q k)) :=
    List.map_injective_iff.mpr hinj
  refine ⟨hinj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S v
    exact mem_passivePushWords
  · intro S w
    exact mem_passivePullWords
  · intro S hS v hv u hu
    rw [mem_passivePushWords] at hv ⊢
    exact hS _ hv _ (hu.map (passiveLiftSlot n q k))
  · intro S hS w hw u hu
    rw [mem_passivePullWords] at hw ⊢
    obtain ⟨v, hvS, rfl⟩ := hw
    obtain ⟨v', hv', rfl⟩ := List.sublist_map_iff.mp hu
    exact ⟨v', hS v hvS v' hv', rfl⟩
  · intro S
    ext v
    rw [mem_passivePushWords, mem_passivePullWords]
    constructor
    · rintro ⟨u, huS, hu⟩
      have huv : u = v := hmap hu
      rwa [huv] at huS
    · rintro hv
      exact ⟨v, hv, rfl⟩
  · intro S w hw
    rw [mem_passivePullWords] at hw
    obtain ⟨v, hvS, rfl⟩ := hw
    rwa [mem_passivePushWords] at hvS
  · intro S S' hSS' v hv
    rw [mem_passivePushWords] at hv ⊢
    exact hSS' hv
  · intro S S' hSS' w hw
    rw [mem_passivePullWords] at hw ⊢
    obtain ⟨v, hvS, rfl⟩ := hw
    exact ⟨v, hSS' hvS, rfl⟩
  · intro S S' hS hS'
    exact SublistClosed.union hS hS'
  · intro S S' hS hS'
    exact SublistClosed.union hS hS'

end Hilbert16.OrdinaryPacketPackages
