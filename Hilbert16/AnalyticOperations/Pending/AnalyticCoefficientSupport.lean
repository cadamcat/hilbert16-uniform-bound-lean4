import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoefficientWeight
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoefficientWords
import Hilbert16.Blueprint.FlagCalculus.Analytic.PacketAnalyticCoefficient
import Hilbert16.Blueprint.FlagCalculus.Analytic.RegularPacketOperation
import Hilbert16.Blueprint.FlagCalculus.Analytic.TupleIncrementSupport
import Hilbert16.Blueprint.FlagCalculus.Analytic.TupleIncrementSupportPrefix
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.SupportAlgebra
noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Filter Set
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}
  {B : ∀ i, PositivePacketEstimates (A.core i)}

/-- A nonzero colored Taylor coefficient uses some ordered word from the
strict-positive increment support, so its exponent is a sum of that support. -/
private theorem packetAnalyticCoefficient_support_subset_closure
    (H : RegularPacketOperation A B) (sign : Bool) :
    Function.support (packetAnalyticCoefficient H sign) ⊆
      (AddSubmonoid.closure (tupleIncrementSupport A sign) :
        Set (Retest.FlagExponent m)) := by
  intro ν hν
  rw [Function.mem_support] at hν
  unfold packetAnalyticCoefficient at hν
  obtain ⟨word, hword, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
  have hmem : word ∈ Retest.coefficientWords (tupleIncrementSupport A sign) ν := by
    simpa [analyticCoefficientWords] using hword
  rw [← hmem.2]
  exact (AddSubmonoid.closure (tupleIncrementSupport A sign)).list_sum_mem
    (fun a ha => AddSubmonoid.subset_closure (hmem.1 a ha))

/-- Outside the additive closure there are no coefficient words: the
sum of any word in the strict-positive input support lies in its additive
closure. Thus the defining finite sum is empty. Apply `PrefixLeftFinite.mono`
and the existing strict-positive semigroup support theorem.
Source: `04-calculus.tex:245–285`. -/
theorem packetAnalyticCoefficient_prefix (H : RegularPacketOperation A B) (sign : Bool) :
    Retest.PrefixLeftFinite (Function.support (packetAnalyticCoefficient H sign)) := by
  exact ((tupleIncrementSupport_prefix A sign).addSubmonoid_closure
      (fun _ ha => ha.1)).mono
    (packetAnalyticCoefficient_support_subset_closure H sign)

end Hilbert16.AnalyticOperations
