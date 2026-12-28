import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
/-! # The finite shape of a repeated source plan

Source: 03-separation.tex:91–147,191–205; 04-calculus.tex:101–158.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The source plan reads the finite lists of its request. -/
theorem buildInitialSourcePlan_sameShape (C : PacketCore Tag F n b)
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

/-- The reached overlay carries the finite lists of its source plan, so the
same plan of that overlay adds nothing. -/
theorem buildInitialSourcePlan_overlay_sameShape (C : PacketCore Tag F n b)
    (R Q : PacketRequest m n k b) (weight : ℝ) :
    let source := (buildInitialSourcePlan C R).working
    (buildInitialSourcePlan C ((source.raiseSideWeight weight).overlay Q)).working.SameGrowthShape
      (source.raiseSideWeight weight) := by
  intro source
  have same : ((source.raiseSideWeight weight).overlay Q).SameGrowthShape
      (buildInitialSourcePlan C R).working := ⟨rfl, rfl, rfl, rfl⟩
  have twice := buildInitialSourcePlan_items_idempotent C R
  obtain ⟨labels, uses, transitions, words⟩ := buildInitialSourcePlan_sameShape C same
  exact ⟨labels.trans twice.1, uses.trans twice.2, transitions, words⟩

/-- A request which pays the lists of a source plan has the fixed zero items of
every core on the same flag. -/
theorem fixedZeros_of_sourcePlan (C E : PacketCore Tag F n b) {R Q : PacketRequest m n k b}
    (labels : (buildInitialSourcePlan E R).working.labels ⊆ Q.labels)
    (uses : ∀ u ∈ (buildInitialSourcePlan E R).working.domainUses, u ∈ Q.domainUses) :
    fixedZeroLabels m ⊆ Q.labels ∧ ∀ u ∈ fixedZeroUses C, u ∈ Q.domainUses := by
  classical
  refine ⟨fun x fixed => labels ((buildInitialSourcePlan_withZeros_refines E R).1
    (Finset.mem_union_right _ fixed)), fun u fixed => ?_⟩
  have band : C.firstBand = E.firstBand := Fin.ext (C.firstBand_zero.trans E.firstBand_zero.symm)
  have fixed' : u ∈ fixedZeroUses E := by
    simpa only [fixedZeroUses, fixedZeroTerminalBackgroundUses, band] using fixed
  exact uses u (buildInitialSourcePlan_fixedZeroUse E R fixed')

#print axioms buildInitialSourcePlan_sameShape
#print axioms buildInitialSourcePlan_overlay_sameShape
#print axioms fixedZeros_of_sourcePlan

end Hilbert16.OrdinaryPacketPackages
