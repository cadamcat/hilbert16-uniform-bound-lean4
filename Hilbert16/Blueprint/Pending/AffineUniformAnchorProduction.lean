import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AffineSourceAvailability
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.OneScaleAnchorFamilies
import Hilbert16.Blueprint.FlagCalculus.OneScaleAnchorTests
import Hilbert16.Blueprint.FlagCalculus.OneScaleIndependentAnchors
import Hilbert16.Blueprint.FlagCalculus.OneScaleSelectedStates
import Hilbert16.Blueprint.FlagCalculus.OneScaleSourceBounds
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.TailAtlasWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
namespace Hilbert16.Blueprint

/-- Construct directly from the ORIGINAL source and availability, without
PacketData or the full-data witness. targets comes from the source regime.
For each R/T choose oneScaleInitialAnchorFamily; oneScaleAffineSourceBounds
bounds its ORIGINAL evaluations. Fixed geometry fills all common controls;
selectedState q supplies the actual history and controlled_test gives HEq.
This constructor can feed a strengthened Data field without a circular
appeal to completeAffineSourceData.
Source: 03-separation.tex:78–112,1335–1374;04-calculus.tex:704–794. -/
theorem affine_source_uniform_anchor_production
    (C : PacketCore Unit singleFreeSignature 1 (0 : Space 1))
    (domain : C.realDomain = {x | 0 < x (Fin.natAdd 1 (0 : Fin 1))})
    (regime : PacketRegimeWitness C)
    (raw_coverage : ∀ sign label x, Nonempty (RepresentativeAt (C.raw sign label) () x))
    (raw_actual : ∀ sign label r x, x ∈ (C.raw sign label).domain r →
      (C.raw sign label).value r x =
        if label.2 = 0 then x (Fin.castAdd 1 (0 : Fin 1)) else 0)
    (background_zero : ∀ l, (C.backgroundAtlas l).asLaterTail =
      zeroLaterTailAtlas Unit singleFreeSignature 1 0 0)
    (logarithm_coverage : ∀ sign j l x,
      x (Fin.natAdd 1 (0 : Fin 1)) ∈ Complex.slitPlane →
      Nonempty (RepresentativeAt (C.logarithm sign j l) () x))
    (logarithm_value : ∀ sign j l r x, x ∈ (C.logarithm sign j l).domain r →
      (C.logarithm sign j l).value r x =
        Complex.log (x (Fin.natAdd 1 (0 : Fin 1))))
    (nocutoffs : IsEmpty C.Cutoff) :
    Nonempty (UniformAnchorProduction C
      (fun R => (buildInitialSourcePlan C R).toPlannedPacketRequest)
      (affineSourceAvailability C domain raw_coverage raw_actual background_zero
        logarithm_coverage logarithm_value nocutoffs)) := by
  refine ⟨{
    targets := fun R => regime.targets_nonempty (buildInitialSourcePlan C R).working
    produce := fun R T => by
      let P := buildInitialSourcePlan C R
      obtain ⟨A⟩ := oneScaleInitialAnchorFamily C domain raw_coverage background_zero
        logarithm_coverage logarithm_value nocutoffs P rfl T
      let I := A.tests
      have hgeom : ∀ q,
          (I.family.test q).geometry.commonStart = (I.family.test q).path.start ∧
          (I.family.test q).geometry.sideWeight = A.geometry.sideWeight ∧
          (I.family.test q).geometry.polylogPower = A.geometry.polylogPower ∧
          (I.family.test q).geometry.bufferPower = A.geometry.bufferPower ∧
          (I.family.test q).geometry.epsilon = A.geometry.epsilon := by
        intro q
        rw [A.family]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨I, ⟨oneScaleAffineSourceBounds C 0 raw_coverage raw_actual background_zero P I⟩,
        ⟨{
          start := A.geometry.commonStart
          path_bound := fun q => le_max_of_le_left (I.family.test q).path_backstep
          polylogPower := A.geometry.polylogPower
          polylog_bound := fun q => le_of_eq (hgeom q).2.2.1
          bufferPower := A.geometry.bufferPower
          buffer_bound := fun q => le_of_eq (hgeom q).2.2.2.1
          sideWeight := A.geometry.sideWeight
          side_weight_bound := fun q => le_of_eq (hgeom q).2.1
          epsilon := A.geometry.epsilon
          epsilon_positive := A.geometry.epsilon_positive
          epsilon_fixed := fun q j => congr_fun (hgeom q).2.2.2.2 j
        }⟩, ?_⟩
      let history : ℕ → (affineSourceAvailability C domain raw_coverage raw_actual background_zero
        logarithm_coverage logarithm_value nocutoffs).History := fun q => A.selectedState q
      refine ⟨history, ?_⟩
      intro q
      refine ⟨rfl, ?_, Subsingleton.elim _ _⟩
      exact heq_of_eq ((A.selectedState q).controlled_test ())
  }⟩

end Hilbert16.Blueprint
