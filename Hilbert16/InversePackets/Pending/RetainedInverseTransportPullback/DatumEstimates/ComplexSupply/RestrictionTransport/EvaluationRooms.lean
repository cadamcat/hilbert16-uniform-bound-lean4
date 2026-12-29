import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.EvaluationRooms
import Hilbert16.OrdinaryPacketPackages.Restriction.Data
/-! # Admitted full evaluations under ordinary room restriction -/

noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The restricted admission class reads the original class on the exact full
base evaluations. Source: 04-calculus.tex:46–77,93–122,185–241; 05-elimination.tex:35–39. -/
def restrictionEvaluationRooms (D : ProductRoom C) (P : PacketData C)
    (W : PacketRegimeWitness D.core) (rooms : DatumEvaluationRooms C P) :
    DatumEvaluationRooms D.core (D.restrictedData P W) where
  accepts R ι A E := rooms.accepts (D.cut R) ι A (fun i => D.ofEval (E i))

/-- A response of the original datum to a family, at the original forms of the
retained determinations, is a response of the restricted datum: the same
narrowed family, the same full evaluations read in the restricted core, the
same bounds. This is the copy made by the restricted planned response, for any
response. Source: 04-calculus.tex:93–122,185–241; 05-elimination.tex:35–39. -/
def restrictionResponse (D : ProductRoom C) {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation D.core (A.test i)}
    (Rs : FlagPacketResponse (C := C) A (fun i => D.ofFlagEval (seed i))) :
    FlagPacketResponse (C := D.core) A seed where
  family := Rs.family
  evaluation := fun i => D.toEval (Rs.evaluation i)
  bounds := D.toDifferentiatedBounds Rs.bounds
  same_inputs := Rs.same_inputs
  domain_subset := Rs.domain_subset
  side_weight := Rs.side_weight
  side_power := Rs.side_power
  epsilon := Rs.epsilon
  contours := Rs.contours
  side_defining := Rs.side_defining
  cutoff_overlap := Rs.cutoff_overlap
  seed_coverage := Rs.seed_coverage
  threshold := Rs.threshold
  threshold_expressions := Rs.threshold_expressions
  retained_threshold_expressions := Rs.retained_threshold_expressions
  family_threshold_expressions := Rs.family_threshold_expressions
  family_ready := Rs.family_ready
  family_logarithm := Rs.family_logarithm
  full_forward_ray := Rs.full_forward_ray
  lifts := Rs.lifts

end Hilbert16.InversePackets.DatumEstimates
