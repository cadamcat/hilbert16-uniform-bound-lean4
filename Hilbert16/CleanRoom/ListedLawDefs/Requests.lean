import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Requests which pay a finite request

The payment of a finite request by a chosen request (`PaysFiniteRequest`), which the joint law
(`Hilbert16.CleanRoom.JointLaw`) and the law of a list both read; the theorems about it stay with the joint law.
Source: `03-separation.tex:91–112,142–172,191–204`; `04-calculus.tex:34–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- Besides refinement, the chosen request retains the angular buffers, pays
the smaller safe interval and keeps the larger collar window.
Source: 03-separation.tex:91–112,142–172,191–204; 04-calculus.tex:34–77. -/
structure PaysFiniteRequest (R W : PacketRequest m n k b) : Prop where
  refines : R.Refines W
  buffers : ∀ q ∈ R.angularBufferPowers, q ∈ W.angularBufferPowers
  safe : W.safeIntervalLength ≤ R.safeIntervalLength
  collar : R.collarWindowConstant ≤ W.collarWindowConstant

end Hilbert16.CleanRoom.JointGrowth
