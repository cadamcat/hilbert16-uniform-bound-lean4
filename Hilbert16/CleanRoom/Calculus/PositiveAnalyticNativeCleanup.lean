import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCleanedStep
/-! # Cleaned transitions from a selected angular reply -/

noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q S : PacketRequest m n k b} {ι κ : Type}

/-- At a point of the reading fringe, the longer literal test reaches
below the point's signed height by its own collar.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,795–812`. -/
theorem referenceLowerCollar_of_literalRead {reading : PacketTest F n b R} {reference : PacketTest F n b Q}
    (fit : R.Refines Q) (literal : reading = reference.weaken fit)
    {sign : Bool} {j : Fin m} {z : ℂ} (fringe : z ∈ (reading.geometry.room sign j).fringe) :
    (reference.geometry.room sign j).good z.re - (reference.geometry.room sign j).collarWidth z.re <
      signedHeight sign z := by
  rw [literal] at fringe
  exact (reference.weaken_fringe_subset fit fringe).2.1

end Hilbert16.CleanRoom.PositiveAnalytic
