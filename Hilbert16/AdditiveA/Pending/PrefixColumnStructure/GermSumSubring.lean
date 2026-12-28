import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Coefficient subrings and coefficientwise germ sums -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.Retest Hilbert16.OneRateLayers

/-- Unfold `germSum` and split the support condition in `arrayOfCoeff`.
The invalid-support branch is zero. In the other branch each coefficient
is a `finsum` of products in `S`; if its support is finite use the finite
sum and the subring closure fields, and otherwise it is zero.
No summability hypothesis is needed because both definitions explicitly
return zero in their respective invalid cases.
Source: `06-additive.tex:1713–1748`; `07-regular.tex:433–447`. -/
theorem germSum_coeff_mem_subring {m n : ℕ} {b : Space n} {ι : Type}
    (S : Subring (ComplexOrdinaryGerm b))
    (c : ι → ComplexOrdinaryGerm b) (M : ι → FlagArray m n b)
    (hc : ∀ i, c i ∈ S) (hM : ∀ i ν, (M i).coeff ν ∈ S) :
    ∀ ν, (germSum c M).coeff ν ∈ S := by
  classical
  intro ν
  unfold germSum arrayOfCoeff
  by_cases hlf : PrefixLeftFinite (Function.support fun μ => ∑ᶠ i, c i * (M i).coeff μ)
  · rw [dif_pos hlf]
    change (∑ᶠ i, c i * (M i).coeff ν) ∈ S
    exact finsum_induction (fun x => x ∈ S) S.zero_mem
      (fun x y hx hy => S.add_mem hx hy) (fun i => S.mul_mem (hc i) (hM i ν))
  · rw [dif_neg hlf, CoefficientArray.coeff_zero, Pi.zero_apply]
    exact S.zero_mem

end Hilbert16.AdditiveA
