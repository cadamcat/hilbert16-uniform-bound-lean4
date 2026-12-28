import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Late arrays are closed under germ sums
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Unfold `germSum` and `arrayOfCoeff`: in the junk branch the array is `0` (empty
support); otherwise a nonzero coefficient `∑ᶠ j, c j * (M j).coeff ν` has a nonzero summand
(`finsum_eq_zero_of_forall_eq_zero` contrapositive), so `(M j).coeff ν ≠ 0` for some `j`. -/
/-- A germ sum of arrays late after `i` is late after `i`. -/
theorem ArrayLate.germSum {i : Fin m} {ι : Type*} (c : ι → ComplexOrdinaryGerm b)
    {M : ι → FlagArray m n b} (hM : ∀ j, ArrayLate i (M j)) : ArrayLate i (germSum c M) := by
  classical
  unfold ArrayLate Hilbert16.AdditiveA.germSum Hilbert16.OneRateLayers.arrayOfCoeff
  by_cases hsum : PrefixLeftFinite (Function.support fun ν => ∑ᶠ j, c j * (M j).coeff ν)
  · simp only [dif_pos hsum, Function.mem_support]
    intro ν hν l hl
    have hex : ∃ j, c j * (M j).coeff ν ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hν (finsum_eq_zero_of_forall_eq_zero hall)
    obtain ⟨j, hjc⟩ := hex
    have hjM : (M j).coeff ν ≠ 0 := by
      intro hzero
      simp [hzero] at hjc
    exact hM j ν (by simpa only [Function.mem_support] using hjM) l hl
  · simp [hsum]

end Hilbert16.AdditiveA
