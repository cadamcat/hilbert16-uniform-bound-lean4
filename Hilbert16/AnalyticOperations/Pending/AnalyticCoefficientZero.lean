import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoefficientWeight
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoefficientWords
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Analytic.PacketAnalyticCoefficient
import Hilbert16.Blueprint.FlagCalculus.Analytic.PacketLimitTuple
import Hilbert16.Blueprint.FlagCalculus.Analytic.RegularPacketOperation
import Hilbert16.Blueprint.FlagCalculus.Analytic.TupleIncrementSupport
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

/-- A finite sum of strictly positive exponents is nonnegative. -/
private theorem strictPositive_sum_nonneg {d : ℕ} :
    ∀ l : List (Retest.FlagExponent d), (∀ b ∈ l, 0 < b) → 0 ≤ l.sum
  | [], _ => by simp
  | a :: t, h => by
    rw [List.sum_cons]
    exact add_nonneg (le_of_lt (h a List.mem_cons_self))
      (strictPositive_sum_nonneg t fun b hb => h b (List.mem_cons_of_mem a hb))

/-- A strictly positive word with nonpositive sum is empty. -/
private theorem strictPositive_eq_nil_of_sum_nonpos {d : ℕ} :
    ∀ l : List (Retest.FlagExponent d), (∀ b ∈ l, 0 < b) → l.sum ≤ 0 → l = []
  | [], _, _ => rfl
  | a :: t, h, hs => by
    rw [List.sum_cons] at hs
    exact False.elim <|
      lt_irrefl (0 : Retest.FlagExponent d)
        (lt_of_lt_of_le
          (add_pos_of_pos_of_nonneg (h a List.mem_cons_self)
            (strictPositive_sum_nonneg t fun b hb => h b (List.mem_cons_of_mem a hb)))
          hs)

/-- Strict positivity forces the only word summing to zero to be the
empty word. Its coloring type has one element, its product and factorial
are one, and its coordinate derivative is `H` itself. Simplify the finite
sum, retaining equality of full ordinary germs.
Source: `04-calculus.tex:245–285,623–652`. -/
theorem packetAnalyticCoefficient_zero (H : RegularPacketOperation A B) (sign : Bool) :
    packetAnalyticCoefficient H sign 0 =
      ((fun t : Space n => H.value (packetLimitTuple B (fun j => (t j : ℂ)))) :
        Germ (𝓝 b) ℂ) := by
  classical
  have hW : analyticCoefficientWords A sign 0 =
      {([] : List (Retest.FlagExponent m))} := by
    ext word
    rw [analyticCoefficientWords, Set.Finite.mem_toFinset, Finset.mem_singleton]
    change word ∈ Retest.coefficientWords (tupleIncrementSupport A sign) 0 ↔ word = []
    simp only [Retest.coefficientWords, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hletters, hsum⟩
      exact strictPositive_eq_nil_of_sum_nonpos word
        (fun a ha => (hletters a ha).1) (le_of_eq hsum)
    · rintro rfl
      exact ⟨fun _ ha => (List.not_mem_nil ha).elim, by simp⟩
  rw [packetAnalyticCoefficient, hW, Finset.sum_singleton]
  have : Unique (Fin (([] : List (Retest.FlagExponent m)).length) → Fin s) :=
    { default := Fin.elim0
      uniq := fun a => funext fun i => Fin.elim0 i }
  rw [Fintype.sum_unique]
  unfold analyticCoefficientWeight
  simp only [List.length_nil, List.ofFn_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    Fintype.prod_empty, mul_one]
  refine congrArg (fun f : Space n → ℂ => (f : Germ (𝓝 b) ℂ)) ?_
  funext t
  rw [show analyticCoordinateJet ([] : List (Fin s)) H.value = H.value from rfl]
  exact one_mul _

end Hilbert16.AnalyticOperations
