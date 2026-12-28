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
import Hilbert16.Retest.Support
noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Filter Set
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}
  {B : ∀ i, PositivePacketEstimates (A.core i)}

/-- Every letter of an increment word is strictly positive, so the word sum
is nonnegative. The empty word sums to zero. -/
private lemma tupleIncrementWord_sum_nonneg (sign : Bool)
    {word : List (Retest.FlagExponent m)}
    (hletters : ∀ a ∈ word, a ∈ tupleIncrementSupport A sign) : 0 ≤ word.sum := by
  induction word with
  | nil => exact le_rfl
  | cons a word ih =>
    rw [List.sum_cons]
    refine add_nonneg ?_ (ih fun b hb => hletters b (List.mem_cons_of_mem a hb))
    have hmem := hletters a (List.mem_cons_self (a := a) (l := word))
    simp only [tupleIncrementSupport, Set.mem_ofPred_eq] at hmem
    exact le_of_lt hmem.1

/-- Every coefficient word is a list of strictly positive exponents,
so its sum is nonnegative. A negative requested exponent therefore has an
empty coefficient-word set, and the defining finite sum is zero.
Source: `04-calculus.tex:245–285,623–652`. -/
theorem packetAnalyticCoefficient_negative (H : RegularPacketOperation A B)
    (sign : Bool) (ν : Retest.FlagExponent m) (hν : ν < 0) :
    packetAnalyticCoefficient H sign ν = 0 := by
  rw [packetAnalyticCoefficient]
  refine Finset.sum_eq_zero fun word hword => ?_
  exfalso
  have hmem : word ∈ Retest.coefficientWords (tupleIncrementSupport A sign) ν :=
    (Retest.finite_coefficientWords (tupleIncrementSupport_prefix A sign).isPWO
      (fun _ h => h.1) ν).mem_toFinset.mp hword
  simp only [Retest.coefficientWords, Set.mem_ofPred_eq] at hmem
  have hnn : 0 ≤ ν := by
    rw [← hmem.2]
    exact tupleIncrementWord_sum_nonneg sign hmem.1
  exact not_lt_of_ge hnn hν

end Hilbert16.AnalyticOperations
