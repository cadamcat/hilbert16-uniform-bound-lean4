import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
/-! # The phase word of the selected prefix calculation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The fitted first-band answer already contains the empty word used
for the phase on later rooms. Source: `03-separation.tex:91–112,1211–1224`. -/
theorem firstLeafRootRequest_paid_phaseWord {R W : PacketRequest m n k b} {ell : Space m}
    (paid : PaysFiniteRequest (firstLeafRootRequest F R ell) W) : [] ∈ W.derivatives :=
  paid.refines.2.2.1 (Finset.mem_union_right _ (Hilbert16.RootTargets.rootDerivativeWords_zeroth (n + k)))

/-- Once the phase word is paid, extending the selected child to the
required phase backstep preserves every word of the parent request.
Source: `03-separation.tex:1065–1111,1211–1224`; `04-calculus.tex:101–107,504–534`. -/
theorem withPhase_childRequestAt_derivatives (R : PacketRequest m n k b) (p : Fin m)
    (ell : Space m) (a ε : ℝ) (eps0 : 0 < ε) (step : ℝ) (phase : [] ∈ R.derivatives) :
    (withPhase (childRequestAt C R p ell a ε eps0) step).derivatives = R.derivatives := by
  change insert [] R.derivatives = R.derivatives
  exact Finset.insert_eq_of_mem phase

#print axioms firstLeafRootRequest_paid_phaseWord
#print axioms withPhase_childRequestAt_derivatives

end Hilbert16.CleanRoom.JointGrowth
