import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Availability
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Inverse
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
/-!
# Planned responses under an affine ordinary change

A new controlled family with seed evaluations is carried back to the old core;
the old planned response is carried forward again. The carried response has the
same inputs as the new family, and its cutoff jets agree with the seed because
expanding along the inverse change and back is the identity.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} (b c : Space n)
  (L : Space n ≃L[ℝ] Space n) {C : PacketCore Tag F n b}

theorem pull_push_ordinary_value {W : PacketRequest m n k b}
    (T : PacketTest F n c (pullRequest b c L W)) :
    (fun z => complexAffineOrdinary c b L.symm ((pushPacketTest b c L T).ordinary.value z)) =
      T.ordinary.value := by
  funext z
  change complexAffineOrdinary c b L.symm (complexAffineOrdinary b c L.symm.symm _) = _
  simp only [ContinuousLinearEquiv.symm_symm]
  exact complexAffineOrdinary_left_inv b c L _

/-- The retained determinations of a seed of the transported core, carried to
the old core along the carried test. -/
def pushFlagEvaluation {W : PacketRequest m n k b} {T : PacketTest F n c (pullRequest b c L W)}
    (E : PacketFlagEvaluation (affineCore b c L C) T) :
    PacketFlagEvaluation C (pushPacketTest b c L T) where
  lift := E.lift
  root_lifts := E.root_lifts
  background sign j l := pushLifted b c L (pushPacketTest_input b c L T) (E.background sign j l)
  logarithm sign j l := pushLifted b c L (pushPacketTest_input b c L T) (E.logarithm sign j l)
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := by
    intro sign j l z hz
    change expandJet L.symm (E.background sign j l).jet [] z = _
    rw [expandJet_nil]
    exact E.background_identity sign j l z hz
  logarithm_identity := by
    intro sign j l z hz
    change expandJet L.symm (E.logarithm sign j l).jet [] z = _
    rw [expandJet_nil]
    exact E.logarithm_identity sign j l z hz
  cutoffDomain := E.cutoffDomain
  cutoff r := pushLifted b c L (pushPacketTest_input b c L T) (E.cutoff r)

/-- The old response to the carried family, carried forward. -/
def pullResponse {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F c (pullRequest b c L W) ι}
    {E : ∀ i, PacketFlagEvaluation (affineCore b c L C) (A.test i)}
    (O : FlagPacketResponse (pushControlled b c L A) (fun i => pushFlagEvaluation b c L (E i))) :
    FlagPacketResponse A E where
  family := pullControlled b c L O.family
  evaluation i := pullEvaluation b c L (O.evaluation i)
  bounds := pullBounds b c L O.bounds
  same_inputs i := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := O.same_inputs i
    refine ⟨h1, h2, h3, h4, h5, ?_⟩
    change _ = fun z => complexAffineOrdinary c b L.symm ((O.family.test i).ordinary.value z)
    rw [← h6]
    exact (pull_push_ordinary_value b c L (A.test i)).symm
  domain_subset := O.domain_subset
  side_weight := O.side_weight
  side_power := O.side_power
  epsilon := O.epsilon
  contours := O.contours
  side_defining := O.side_defining
  cutoff_overlap := by
    intro i r word z hz hz'
    change expandJet L ((O.evaluation i).cutoff r).jet word z = ((E i).cutoff r).jet word z
    rw [expandJet_congr L (fun w => O.cutoff_overlap i r w z hz hz') word]
    exact expandJet_expandJet_symm L _ word z
  threshold := O.threshold
  threshold_expressions := O.threshold_expressions
  seed_coverage := O.seed_coverage
  retained_threshold_expressions := O.retained_threshold_expressions
  family_threshold_expressions := O.family_threshold_expressions
  family_ready := O.family_ready
  family_logarithm := O.family_logarithm
  full_forward_ray := O.full_forward_ray
  lifts := O.lifts

end Hilbert16.OrdinaryPacketPackages
