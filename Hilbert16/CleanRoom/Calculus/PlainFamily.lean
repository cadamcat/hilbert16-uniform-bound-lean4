import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.SolvedThresholds
/-! # A family with rate and gap comparisons only

The threshold of a controlled family may list other comparisons besides the rates and the gaps. The bounds of an answered request
allow every comparison of the family, but the points of trials are ready for the rates and gaps alone. The same tests with the rate
and gap part of the threshold, at one level, are again a controlled family. The bounds of this family use common comparisons.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77`. -/

noncomputable section

namespace Hilbert16.CleanRoom.ScaleLoss

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

variable {A : ControlledPacketTests F b R ι} {L : ℝ}
  {growth : OrdinaryRoomGrowth A.test ⟨(rateGapPart A.threshold).comparisons ++ (farThreshold m L).comparisons⟩}

/-- Comparisons which a family lists are common when all comparisons of the family are. -/
theorem commonFar_of_listed {H : RateThreshold m} (common : CommonFar A A.threshold)
    (listed : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) : CommonFar A H := fun e he => by
  obtain ⟨t, ht, same⟩ := listed e he
  rw [same]
  exact common t ht

end Hilbert16.CleanRoom.ScaleLoss
