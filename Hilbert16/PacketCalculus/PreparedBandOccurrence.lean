import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Reading a polynomial at a covered occurrence of its prepared tuple -/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Hilbert16.Retest

/-- At each actual occurrence, the input domains and common band lifts
give a representative of the polynomial. At terminal depth the prepared
ordinary room already contains the coefficient evaluation.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,245–313. -/
theorem polyPreparedBandSources_main {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s)
    (W : PacketRequest m n k b) {T : PacketTest F n b (polyOrdinarySourceRequest A p W)}
    (E : PacketEvaluation C T) (source : ∀ i, PacketEvaluation (A.core i) T)
    (bands : ∀ i, (source i).lift = E.lift) {z : ℂ}
    (reads : ∀ i side label, T.MainDemandAt (polyOrdinarySourceRequest A p W) side label z →
      z ∈ (source i).domain side label)
    {sign : Bool} {α : PacketLabel m} (used : T.MainDemandAt W sign α z) :
    z ∈ (polyOrdinaryEvaluationOfPreparedBandSources A p W T E source bands).domain sign α := by
  have h := polyOrdinarySourceRequest_refines A p W
  apply polyOrdinaryOccurrence A p W h Set.Subset.rfl E source bands reads
  exact mainDemandAt_same_backstep T h rfl used

end Hilbert16.PacketCalculus
