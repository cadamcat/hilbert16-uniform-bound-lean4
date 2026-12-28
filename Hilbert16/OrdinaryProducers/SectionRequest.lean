import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RequirementMapLeftInverse
import Hilbert16.Blueprint.RequirementMaps
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryProducers.SectionJet
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRoom
/-!
# Packet requests along the ordinary zero section

A lower request thickens to a request one ordinary dimension higher: the
derivative words are read through `embedZeroSectionSlot`, and the ordinary
room is the positive-width tube of the lower room. The preimage of a finer
old request is a finer lower request, because labels and words only grow
and the thickened room pulls back to the original room.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Set
open Hilbert16.Blueprint

variable {m n k : ℕ}

theorem embedZeroSectionIndex_injective (n k : ℕ) :
    Function.Injective (embedZeroSectionIndex n k) := by
  intro a b h
  cases a using Fin.addCases with
  | left i =>
    cases b using Fin.addCases with
    | left j =>
      rw [embedZeroSectionIndex_ordinary, embedZeroSectionIndex_ordinary] at h
      apply Fin.ext
      have hv := congrArg Fin.val h
      simp [Fin.val_castAdd, Fin.val_castSucc] at hv
      simpa [Fin.val_castAdd] using hv
    | right j =>
      rw [embedZeroSectionIndex_ordinary, embedZeroSectionIndex_free] at h
      have hv := congrArg Fin.val h
      simp [Fin.val_castAdd, Fin.val_castSucc, Fin.val_natAdd] at hv
      omega
  | right i =>
    cases b using Fin.addCases with
    | left j =>
      rw [embedZeroSectionIndex_free, embedZeroSectionIndex_ordinary] at h
      have hv := congrArg Fin.val h
      simp [Fin.val_castAdd, Fin.val_castSucc, Fin.val_natAdd] at hv
      omega
    | right j =>
      rw [embedZeroSectionIndex_free, embedZeroSectionIndex_free] at h
      apply Fin.ext
      have hv := congrArg Fin.val h
      simp [Fin.val_natAdd] at hv
      simpa [Fin.val_natAdd] using hv

theorem embedZeroSectionSlot_injective (n k : ℕ) :
    Function.Injective (embedZeroSectionSlot n k) := by
  intro a b h
  simp only [embedZeroSectionSlot] at h
  rw [Prod.ext_iff] at h
  exact Prod.ext (embedZeroSectionIndex_injective n k h.1) h.2

/-- Read a lower derivative word in the old ordinary room. -/
def embedZeroSectionWord (n k : ℕ) :
    List (ComplexDerivativeSlot (n + k)) →
      List (ComplexDerivativeSlot ((n + 1) + k)) :=
  List.map (embedZeroSectionSlot n k)

theorem embedZeroSectionWord_injective (n k : ℕ) :
    Function.Injective (embedZeroSectionWord n k) := by
  rw [embedZeroSectionWord]
  exact (List.map_injective_iff).2 (embedZeroSectionSlot_injective n k)

theorem embedZeroSectionWord_injOn (n k : ℕ)
    (D : Finset (List (ComplexDerivativeSlot ((n + 1) + k)))) :
    Set.InjOn (embedZeroSectionWord n k)
      ((embedZeroSectionWord n k) ⁻¹' (D : Set _)) := by
  intro x _ y _ hxy
  exact embedZeroSectionWord_injective n k hxy

/-- The lower derivative words whose old reading lies in `D`. -/
def pullbackDerivativeWords (n k : ℕ)
    (D : Finset (List (ComplexDerivativeSlot ((n + 1) + k)))) :
    Finset (List (ComplexDerivativeSlot (n + k))) :=
  D.preimage (embedZeroSectionWord n k) (embedZeroSectionWord_injOn n k D)

theorem mem_pullbackDerivativeWords {n k : ℕ}
    (D : Finset (List (ComplexDerivativeSlot ((n + 1) + k))))
    (w : List (ComplexDerivativeSlot (n + k))) :
    w ∈ pullbackDerivativeWords n k D ↔ embedZeroSectionWord n k w ∈ D := by
  rw [pullbackDerivativeWords, Finset.mem_preimage]

/-- Send a lower request to the old dimension; its ordinary domain requirements are mapped as its
room is (preimages under the projection forgetting the last ordinary coordinate). -/
def thickenPacketRequest {m n k : ℕ} (R : PacketRequest m n k (0 : Space n)) :
    PacketRequest m (n + 1) k (0 : Space (n + 1)) where
  labels := R.labels
  retainedJoins := R.retainedJoins
  domainUses := R.domainUses
  minimumSideWeight := R.minimumSideWeight
  minimumSideWeight_positive := R.minimumSideWeight_positive
  maximumJoinEpsilon := R.maximumJoinEpsilon
  maximumJoinEpsilon_positive := R.maximumJoinEpsilon_positive
  derivatives := R.derivatives.map
    ⟨embedZeroSectionWord n k, embedZeroSectionWord_injective n k⟩
  derivatives_sublist := R.derivatives_sublist.map_letters (embedZeroSectionSlot n k)
    (embedZeroSectionWord_injective n k)
  transitions := R.transitions
  normalizations := R.normalizations
  jetOrder := R.jetOrder
  taylorOrder := R.taylorOrder
  backstep := R.backstep
  backstep_positive := R.backstep_positive
  angularBufferPowers := R.angularBufferPowers
  safeIntervalLength := R.safeIntervalLength
  safeIntervalLength_positive := R.safeIntervalLength_positive
  collarWindowConstant := R.collarWindowConstant
  collarWindowConstant_positive := R.collarWindowConstant_positive
  ordinary := thickenOrdinaryRoom R.ordinary
  ordinaryDomainRequirements :=
    R.ordinaryDomainRequirements.map (complexOrdinaryProjection n ⁻¹' ·)

theorem mem_thicken_derivatives {m n k : ℕ} (R : PacketRequest m n k (0 : Space n))
    (w : List (ComplexDerivativeSlot (n + k))) :
    embedZeroSectionWord n k w ∈ (thickenPacketRequest R).derivatives ↔ w ∈ R.derivatives := by
  change (⟨embedZeroSectionWord n k, embedZeroSectionWord_injective n k⟩ :
      List (ComplexDerivativeSlot (n + k)) ↪
        List (ComplexDerivativeSlot ((n + 1) + k))) w ∈
    R.derivatives.map ⟨embedZeroSectionWord n k, embedZeroSectionWord_injective n k⟩ ↔
      w ∈ R.derivatives
  rw [Finset.mem_map']

/-- Pull an old request back along the zero section; its ordinary domain requirements are mapped as
its room is (preimages under the zero section). -/
def pullbackPacketRequest {m n k : ℕ}
    (R : PacketRequest m (n + 1) k (0 : Space (n + 1))) :
    PacketRequest m n k (0 : Space n) where
  labels := R.labels
  retainedJoins := R.retainedJoins
  domainUses := R.domainUses
  minimumSideWeight := R.minimumSideWeight
  minimumSideWeight_positive := R.minimumSideWeight_positive
  maximumJoinEpsilon := R.maximumJoinEpsilon
  maximumJoinEpsilon_positive := R.maximumJoinEpsilon_positive
  derivatives := pullbackDerivativeWords n k R.derivatives
  derivatives_sublist := R.derivatives_sublist.preimage_letters (embedZeroSectionSlot n k)
    (embedZeroSectionWord_injOn n k R.derivatives)
  transitions := R.transitions
  normalizations := R.normalizations
  jetOrder := R.jetOrder
  taylorOrder := R.taylorOrder
  backstep := R.backstep
  backstep_positive := R.backstep_positive
  angularBufferPowers := R.angularBufferPowers
  safeIntervalLength := R.safeIntervalLength
  safeIntervalLength_positive := R.safeIntervalLength_positive
  collarWindowConstant := R.collarWindowConstant
  collarWindowConstant_positive := R.collarWindowConstant_positive
  ordinary := pullbackOrdinaryRoom R.ordinary
  ordinaryDomainRequirements :=
    R.ordinaryDomainRequirements.map (complexOrdinarySection n ⁻¹' ·)

theorem pullback_refines_of_thicken {m n k : ℕ}
    (R : PacketRequest m n k (0 : Space n))
    (W : PacketRequest m (n + 1) k (0 : Space (n + 1)))
    (h : (thickenPacketRequest R).Refines W) :
    R.Refines (pullbackPacketRequest W) := by
  rcases h with ⟨hlabels, hjoins, hderiv, huses, hweight, heps, htrans, hnorm, hjet, htaylor,
      hback, hsmall, hlarge, hreq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    requirements_mem_map_preimage_of_leftInverse (complexOrdinarySection n)
      (complexOrdinaryProjection n) (complexOrdinaryProjection_section n) hreq⟩
  · simpa [thickenPacketRequest, pullbackPacketRequest] using hlabels
  · simpa [thickenPacketRequest, pullbackPacketRequest] using hjoins
  · intro w hw
    change w ∈ pullbackDerivativeWords n k W.derivatives
    exact (mem_pullbackDerivativeWords W.derivatives w).2
      (hderiv ((mem_thicken_derivatives R w).2 hw))
  · simpa [thickenPacketRequest, pullbackPacketRequest] using huses
  · simpa [thickenPacketRequest, pullbackPacketRequest] using hweight
  · simpa [thickenPacketRequest, pullbackPacketRequest] using heps
  · simpa [thickenPacketRequest, pullbackPacketRequest] using htrans
  · simpa [thickenPacketRequest, pullbackPacketRequest] using hnorm
  · simpa [thickenPacketRequest, pullbackPacketRequest] using hjet
  · simpa [thickenPacketRequest, pullbackPacketRequest] using htaylor
  · simpa [thickenPacketRequest, pullbackPacketRequest] using hback
  · intro z hz
    rw [← pullback_thicken_smaller R.ordinary]
    simp only [pullbackOrdinaryRoom, mem_preimage]
    have hsmall' : W.ordinary.smaller ⊆ (thickenOrdinaryRoom R.ordinary).smaller := by
      simpa [thickenPacketRequest] using hsmall
    apply hsmall'
    simpa [pullbackPacketRequest, pullbackOrdinaryRoom, mem_preimage] using hz
  · intro z hz
    rw [← pullback_thicken_larger R.ordinary]
    simp only [pullbackOrdinaryRoom, mem_preimage]
    have hlarge' : W.ordinary.larger ⊆ (thickenOrdinaryRoom R.ordinary).larger := by
      simpa [thickenPacketRequest] using hlarge
    apply hlarge'
    simpa [pullbackPacketRequest, pullbackOrdinaryRoom, mem_preimage] using hz

#print axioms embedZeroSectionIndex_injective
#print axioms embedZeroSectionSlot_injective
#print axioms embedZeroSectionWord_injective
#print axioms mem_pullbackDerivativeWords
#print axioms mem_thicken_derivatives
#print axioms thickenPacketRequest
#print axioms pullbackPacketRequest
#print axioms pullback_refines_of_thicken

end Hilbert16.OrdinaryProducers
