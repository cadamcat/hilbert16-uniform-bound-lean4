import Hilbert16.CleanRoom.Calculus.TrackedHistories
/-! # The phase word of the selected prefix calculation -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Once the phase word is paid, extending the selected child to the
required phase backstep preserves every word of the parent request.
Source: `03-separation.tex:1065–1111,1211–1224`; `04-calculus.tex:101–107,504–534`. -/
theorem withPhase_childRequestAt_derivatives (R : PacketRequest m n k b) (p : Fin m)
    (ell : Space m) (a ε : ℝ) (eps0 : 0 < ε) (step : ℝ) (phase : [] ∈ R.derivatives) :
    (withPhase (childRequestAt C R p ell a ε eps0) step).derivatives = R.derivatives := by
  change insert [] R.derivatives = R.derivatives
  exact Finset.insert_eq_of_mem phase

end Hilbert16.CleanRoom.JointGrowth
