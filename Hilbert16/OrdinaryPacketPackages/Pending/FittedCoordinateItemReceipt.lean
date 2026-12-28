import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.ItemOrigins
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePrepareShape
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceHeldEntries
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
/-! # Held items of fitted ordinary coordinate and function preparations -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem initialPlan_sameShape (C : PacketCore Tag F n b)
    {R S : PacketRequest m n k b} (same : R.SameGrowthShape S) :
    (buildInitialSourcePlan C R).working.SameGrowthShape (buildInitialSourcePlan C S).working := by
  obtain ⟨labels, uses, transitions, words⟩ := same
  refine ⟨?_, ?_, transitions, words⟩
  · ext l
    simp only [mem_buildInitialSourcePlan_labels, labels, transitions]
  · rw [buildInitialSourcePlan_domainUses, buildInitialSourcePlan_domainUses]
    simp only [PacketRequest.mainBandUses, labels, uses, transitions]
    apply congrArg (fun added => S.domainUses ++ added)
    apply List.filter_congr
    intro u _
    have sameMem : u ∈ R.domainUses ↔ u ∈ S.domainUses := by rw [uses]
    by_cases paid : u ∈ S.domainUses
    · simp [paid, sameMem.mpr paid]
    · have previous : u ∉ R.domainUses := fun mem => paid (sameMem.mp mem)
      simp [paid, previous]

private theorem heldPreparationItems_of_items
    {L R L' R' : PacketRequest m n k b}
    (earlier : L.SameGrowthShape L') (later : R.SameGrowthShape R')
    (joins : L.retainedJoins = L'.retainedJoins)
    (earlierNormals : L.normalizations = L'.normalizations)
    (laterNormals : R.normalizations = R'.normalizations)
    (kept : HeldPreparationItems L R) : HeldPreparationItems L' R' := by
  obtain ⟨oldLabels, oldUses, oldTransitions, _⟩ := earlier
  obtain ⟨newLabels, newUses, newTransitions, _⟩ := later
  obtain ⟨⟨labels, uses, normals, parents, transitions⟩, entries⟩ := kept
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [joins, oldLabels, newLabels] using labels
  · simpa only [joins, oldUses, newUses] using uses
  · simpa only [joins, earlierNormals, laterNormals] using normals
  · simpa only [joins, oldTransitions, newTransitions, oldLabels] using parents
  · simpa only [joins, oldTransitions, newTransitions] using transitions
  · simpa only [HeldEntryPrefixes, HeldEntryPrefixes.At, joins, oldLabels, newLabels,
      oldUses, newUses, oldTransitions, newTransitions] using entries

/-- The selected base has paid the held items of the fitted source plan
followed by the coordinate requests. Room cuts preserve these items.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:101–127,291–313. -/
theorem fittedCoordinate_itemReceipt {C Q : PacketCore Tag F n b}
    {plan : ∀ R, PlannedPacketRequest C R} (V : PacketAvailability C plan)
    (radius : PacketRequest m n k b → ℝ) (positive : ∀ R, 0 < radius R)
    (prep : PacketRequest m n k b → PacketRequest m n k b)
    (shape : ∀ R, (prep R).SameGrowthShape
      (coordinateSource (buildInitialSourcePlan Q R).working))
    (normalizations : ∀ R, (prep R).normalizations = R.normalizations) :
    OverlayHistory.ItemReceipt V
      (fun R => (fittedSourcePlan Q R (radius R) (positive R)).working) prep := by
  constructor
  · intro h L _ kept j joined item asked touches
    let old := (buildInitialSourcePlan Q h.request).working
    let base := (V.state h.baseHistory).request
    have workingShape : h.workingRequest.SameGrowthShape old := ⟨rfl, rfl, rfl, rfl⟩
    have idempotent : (buildInitialSourcePlan Q old).working.SameGrowthShape old :=
      ⟨(buildInitialSourcePlan_items_idempotent Q h.request).1,
        (buildInitialSourcePlan_items_idempotent Q h.request).2, rfl, rfl⟩
    obtain ⟨oldLabels, oldUses, _, _⟩ := coordinatePrepare_sameShape
      (initialPlan_sameShape Q workingShape)
    obtain ⟨paidLabels, paidUses, _, _⟩ := coordinatePrepare_sameShape idempotent
    obtain ⟨hLabels, hUses, _, _⟩ := shape h.request
    obtain ⟨newLabels, newUses, newTransitions, _⟩ := shape L
    have paid := coordinateSource_heldItemsCovered (buildInitialSourcePlan_heldItemsCovered Q kept)
    have held : j ∈ (coordinateSource (buildInitialSourcePlan Q h.workingRequest).working).retainedJoins := joined
    refine Or.inl ?_
    cases item with
    | label l =>
      change l ∈ (prep L).labels at asked
      change l ∈ base.labels
      rw [newLabels] at asked
      have mem := paid.labels j held l asked touches
      change l ∈ (coordinatePrepare (buildInitialSourcePlan Q h.workingRequest).working).labels at mem
      rw [oldLabels, paidLabels] at mem
      apply h.prep_refines.1
      rw [hLabels]
      exact mem
    | use u =>
      change u ∈ (prep L).domainUses at asked
      change u ∈ base.domainUses
      rw [newUses] at asked
      have mem := paid.uses j held u asked touches
      change u ∈ (coordinatePrepare (buildInitialSourcePlan Q h.workingRequest).working).domainUses at mem
      rw [oldUses, paidUses] at mem
      apply h.prep_refines.2.2.2.1 u
      rw [hUses]
      exact mem
    | transition t =>
      change t ∈ (prep L).transitions at asked
      rw [newTransitions] at asked
      exact h.prep_refines.2.2.2.2.2.2.1 t
        (by rw [(shape h.request).2.2.1]; exact kept.earlierTransitions j joined t asked touches)
    | normalization r =>
      change r ∈ (prep L).normalizations at asked
      rw [normalizations L] at asked
      exact RequestItem.kept kept joined (.normalization r) asked touches
  · intro h L _ _ j _ t asked _ _
    have ht : t ∈ (buildInitialSourcePlan Q L).working.transitions := by
      rwa [(shape L).2.2.1] at asked
    right
    rw [(shape L).1]
    exact (coordinateSource_transition ht).1

  · intro h
    let base := (V.state h.baseHistory).request
    have paid := buildInitialSourcePlan_withZeros_refines Q h.request
    have savedLabels : fixedZeroLabels m ⊆ ((prep h.request).overlay base).labels := by
      change fixedZeroLabels m ⊆ (prep h.request).labels
      rw [(shape h.request).1]
      exact fun _ fixed => (coordinateSource_refines _).1 (paid.1 (Finset.mem_union_right _ fixed))
    have sameBand : C.firstBand = Q.firstBand :=
      Fin.ext (C.firstBand_zero.trans Q.firstBand_zero.symm)
    have savedUses : ∀ u ∈ fixedZeroUses C, u ∈ ((prep h.request).overlay base).domainUses := by
      intro u fixed
      have fixed' : u ∈ fixedZeroUses Q := by
        simpa only [fixedZeroUses, fixedZeroTerminalBackgroundUses, sameBand] using fixed
      change u ∈ (prep h.request).domainUses
      rw [(shape h.request).2.1]
      exact (coordinateSource_refines _).2.2.2.1 u (paid.2.2.2.1 u
        (List.mem_append_right _ fixed'))
    exact (withZeros_refines_of_paid C _ savedLabels savedUses).trans
      (PacketRequest.overlay_refines_right h.prep_refines)
  · intro h R _ kept
    let base := (V.state h.baseHistory).request
    let old := (buildInitialSourcePlan Q h.request).working
    let oldInput := (buildInitialSourcePlan Q h.workingRequest).working
    let newInput := (buildInitialSourcePlan Q R).working
    have workingShape : h.workingRequest.SameGrowthShape old := ⟨rfl, rfl, rfl, rfl⟩
    have idempotent : (buildInitialSourcePlan Q old).working.SameGrowthShape old :=
      ⟨(buildInitialSourcePlan_items_idempotent Q h.request).1,
        (buildInitialSourcePlan_items_idempotent Q h.request).2, rfl, rfl⟩
    obtain ⟨itemLabels, itemUses, itemTransitions, itemWords⟩ :=
      coordinatePrepare_sameShape (initialPlan_sameShape Q workingShape)
    obtain ⟨paidLabels, paidUses, paidTransitions, paidWords⟩ := coordinatePrepare_sameShape idempotent
    obtain ⟨oldLabels, oldUses, oldTransitions, oldWords⟩ := shape h.request
    have sourceShape : (coordinateSource oldInput).SameGrowthShape ((prep h.request).overlay base) :=
      ⟨itemLabels.trans (paidLabels.trans oldLabels.symm),
       itemUses.trans (paidUses.trans oldUses.symm),
       itemTransitions.trans (paidTransitions.trans oldTransitions.symm),
       itemWords.trans (paidWords.trans oldWords.symm)⟩
    have items := buildInitialSourcePlan_heldItemsCovered Q kept.items
    have entries := buildInitialSourcePlan_entryPrefixes Q kept.items kept.entries
    have paid : HeldPreparationItems (coordinateSource oldInput) (coordinateSource newInput) :=
      ⟨coordinateSource_heldItemsCovered items, coordinateSource_entryPrefixes items entries⟩
    obtain ⟨newLabels, newUses, newTransitions, newWords⟩ := shape R
    have newShape : (coordinateSource newInput).SameGrowthShape (prep R) :=
      ⟨newLabels.symm, newUses.symm, newTransitions.symm, newWords.symm⟩
    have reshaped := heldPreparationItems_of_items sourceShape newShape rfl rfl (normalizations R).symm paid
    exact reshaped.monoEarlier (withZeros_refines C _) Finset.Subset.rfl

#print axioms fittedCoordinate_itemReceipt

end Hilbert16.OrdinaryPacketPackages
