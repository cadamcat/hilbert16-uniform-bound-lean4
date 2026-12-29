import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawCofinalTransportCertificate
/-! # Selecting test rows of a joint packet reply -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι κ : Type}
  {A T : ControlledPacketTests F b W ι} {Y : Fin s → FrameAtom C}

/-- Select rows of an actual reply and the fixed bounds on those rows.
Source: 03-separation.tex:91–112,149–204; 04-calculus.tex:46–77. -/
def FlagPacketResponse.selectRows {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (O : FlagPacketResponse A seed) (index : κ → ι) :
    FlagPacketResponse (A.reindex index) (fun j => seed (index j)) where
  family := O.family.reindex index
  evaluation := fun j => O.evaluation (index j)
  bounds := O.bounds.reindex index
  same_inputs := fun j => O.same_inputs (index j)
  domain_subset := fun j => O.domain_subset (index j)
  side_weight := fun j => O.side_weight (index j)
  side_power := fun j => O.side_power (index j)
  epsilon := fun j => O.epsilon (index j)
  contours := fun j => O.contours (index j)
  side_defining := fun j => O.side_defining (index j)
  cutoff_overlap := fun j => O.cutoff_overlap (index j)
  threshold := O.threshold
  threshold_expressions := O.threshold_expressions
  seed_coverage := fun j => O.seed_coverage (index j)
  retained_threshold_expressions := O.retained_threshold_expressions
  family_threshold_expressions := O.family_threshold_expressions
  family_ready := fun j => O.family_ready (index j)
  family_logarithm := fun j => O.family_logarithm (index j)
  full_forward_ray := fun j => O.full_forward_ray (index j)
  lifts := fun j => O.lifts (index j)

end Hilbert16.CleanRoom.JointGrowth
