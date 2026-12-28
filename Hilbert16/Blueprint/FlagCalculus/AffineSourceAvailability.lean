import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.OneScaleAnchorFamilies
import Hilbert16.Blueprint.FlagCalculus.OneScaleFreeRules
import Hilbert16.Blueprint.FlagCalculus.OneScaleIndependentAnchors
import Hilbert16.Blueprint.FlagCalculus.OneScaleSelectedStates
import Hilbert16.Blueprint.FlagCalculus.OneScaleStateExtensions
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.SelectedStateEvaluations
import Hilbert16.Blueprint.FlagCalculus.TailAtlasWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Full selected-path availability from the original affine sources -/

noncomputable section

namespace Hilbert16.Blueprint

/-- The actual initial anchor families and their compatible extensions
construct a genuine history tree. Every state evaluates the SAME original
source atlas and uses the original selected ordinary functions at every
later finite request. Source: 03-separation.tex:78–112,1211–1287;
04-calculus.tex:34–77,95–158,704–794. -/
def affineSourceAvailability
    (C : PacketCore Unit singleFreeSignature 1 (0 : Space 1))
    (domain : C.realDomain = {x | 0 < x (Fin.natAdd 1 (0 : Fin 1))})
    (raw_coverage : ∀ sign α x, Nonempty (RepresentativeAt (C.raw sign α) () x))
    (raw_actual : ∀ sign α r x, x ∈ (C.raw sign α).domain r →
      (C.raw sign α).value r x = if α.2 = 0 then x (Fin.castAdd 1 (0 : Fin 1)) else 0)
    (background_zero : ∀ l, (C.backgroundAtlas l).asLaterTail =
      zeroLaterTailAtlas Unit singleFreeSignature 1 0 0)
    (logarithm_coverage : ∀ sign j l x, x (Fin.natAdd 1 (0 : Fin 1)) ∈ Complex.slitPlane →
      Nonempty (RepresentativeAt (C.logarithm sign j l) () x))
    (logarithm_value : ∀ sign j l r x, x ∈ (C.logarithm sign j l).domain r →
      (C.logarithm sign j l).value r x = Complex.log (x (Fin.natAdd 1 (0 : Fin 1))))
    (nocutoffs : IsEmpty C.Cutoff) :
    PacketAvailability C (fun R => (buildInitialSourcePlan C R).toPlannedPacketRequest) := by
  classical
  let next : ∀ (H : OneScaleSelectedState C) (R : PacketRequest 1 1 1 (0 : Space 1)),
      LaterRequestExtension (buildInitialSourcePlan C H.request).working R →
        OneScaleSelectedState C := fun H R later => Classical.choose (H.extension R later)
  have next_request : ∀ H R later, (next H R later).request = R :=
    fun H R later => (Classical.choose_spec (H.extension R later)).1
  have next_same : ∀ H R later, SamePacketPath H.test (next H R later).test :=
    fun H R later => (Classical.choose_spec (H.extension R later)).2.1
  have next_anchor : ∀ H R later, H.test.workingAnchor ≤ (next H R later).test.workingAnchor :=
    fun H R later => (Classical.choose_spec (H.extension R later)).2.2.1
  have next_joins : ∀ H R later j, j ∈ (buildInitialSourcePlan C H.request).working.retainedJoins →
      (next H R later).test.geometry.epsilon j = H.test.geometry.epsilon j ∧
        ∀ sign, ((next H R later).test.geometry.room sign j).good =
          (H.test.geometry.room sign j).good :=
    fun H R later => (Classical.choose_spec (H.extension R later)).2.2.2
  exact
    { History := OneScaleSelectedState C
      state := fun H => H.packetState raw_coverage raw_actual background_zero logarithm_coverage
        logarithm_value nocutoffs
      free_rules := fun H => H.followsFreeRules
      next := fun h R later _ => next h R later
      requested := by
        intro H R later _
        change R.Refines (buildInitialSourcePlan C (next H R later).request).working
        rw [next_request H R later]
        exact (buildInitialSourcePlan C R).refines
      compatible := by
        intro H R later _
        change LaterRequestExtension (buildInitialSourcePlan C H.request).working
          (buildInitialSourcePlan C (next H R later).request).working
        rw [next_request H R later]
        exact buildInitialSourcePlan_laterExtension C later
      initial_joins := fun _ => rfl
      extension_joins := by
        intro H R later _
        change (buildInitialSourcePlan C (next H R later).request).working.retainedJoins = R.retainedJoins
        rw [next_request H R later]
        rfl
      clock_expression := fun H => H.controlled.logarithm_comparisons 0
      gap_expressions := by
        intro H j l hjl
        have heq : j = l := Subsingleton.elim _ _
        subst l
        exact (lt_irrefl _ hjl).elim
      same_path := by
        intro H R later _
        change SamePacketPath (H.controlled.test ()) ((next H R later).controlled.test ())
        rw [H.controlled_test (), (next H R later).controlled_test ()]
        exact next_same H R later
      anchor := by
        intro H R later _
        change (H.controlled.test ()).workingAnchor ≤ ((next H R later).controlled.test ()).workingAnchor
        rw [H.controlled_test (), (next H R later).controlled_test ()]
        exact next_anchor H R later
      lifts := fun _ _ _ _ => Subsingleton.elim _ _
      joins := by
        intro H R later _ sign j hj
        change ((next H R later).controlled.test ()).geometry.epsilon j =
            (H.controlled.test ()).geometry.epsilon j ∧
          ∀ u, (((next H R later).controlled.test ()).geometry.room sign j).start < u →
            ((H.controlled.test ()).geometry.room sign j).start < u →
            (((next H R later).controlled.test ()).geometry.room sign j).good u =
              ((H.controlled.test ()).geometry.room sign j).good u
        rw [H.controlled_test (), (next H R later).controlled_test ()]
        exact ⟨(next_joins H R later j hj).1, fun u _ _ =>
          congrFun ((next_joins H R later j hj).2 sign) u⟩
      join_collars := fun _ _ _ _ _ j _ hm => absurd hm (by omega)
      collar_window := by
        intro H R later _
        change R.collarWindowConstant ≤
          (buildInitialSourcePlan C (next H R later).request).working.collarWindowConstant
        rw [next_request H R later]
        exact (buildInitialSourcePlan C R).collar_window
      through_anchors := by
        intro R T
        obtain ⟨A⟩ := oneScaleInitialAnchorFamily C domain raw_coverage background_zero
          logarithm_coverage logarithm_value nocutoffs (buildInitialSourcePlan C R) rfl T
        refine ⟨A.tests, fun i => A.selectedState i, ?_⟩
        intro i
        refine ⟨rfl, ?_, Subsingleton.elim _ _⟩
        exact heq_of_eq ((A.selectedState i).controlled_test ()) }

#print axioms affineSourceAvailability

end Hilbert16.Blueprint
