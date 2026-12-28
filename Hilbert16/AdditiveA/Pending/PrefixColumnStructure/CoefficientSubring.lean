import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Formal arrays with coefficients in a fixed subring -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.Retest Hilbert16.OneRateLayers

/-- Each product in the coefficient convolution lies in `S`, and the
antidiagonal sum is finite, so the product coefficient lies in `S`. -/
private theorem coeff_mul_mem_subring {m n : ℕ} {b : Space n}
    (S : Subring (ComplexOrdinaryGerm b)) {x y : FlagArray m n b}
    (hx : ∀ ν, x.coeff ν ∈ S) (hy : ∀ ν, y.coeff ν ∈ S) (ν : FlagExponent m) :
    (x * y).coeff ν ∈ S := by
  rw [CoefficientArray.coeff_mul]
  exact S.sum_mem fun p _ => S.mul_mem (hx p.1) (hy p.2)

/-- The carrier consists of the arrays whose coefficients lie in `S`.
Zero, one, addition and negation follow from the coefficient formulas.
For multiplication unfold the coefficient convolution: a finitely
supported `finsum` is a finite sum of products in `S`, and otherwise
the `finsum` is zero. A small private lemma for membership of a `finsum`
in a subring can handle both cases once.
Source: `06-additive.tex:1713–1748`; `07-regular.tex:433–447`. -/
theorem coefficientArray_subring {m n : ℕ} {b : Space n}
    (S : Subring (ComplexOrdinaryGerm b)) :
    ∃ A : Subring (FlagArray m n b),
      ∀ x, x ∈ A ↔ ∀ ν, x.coeff ν ∈ S := by
  refine ⟨{
    carrier := {x | ∀ ν, x.coeff ν ∈ S}
    zero_mem' := fun ν => S.zero_mem
    one_mem' := by
      classical
      intro ν
      rw [CoefficientArray.coeff_one]
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    add_mem' := fun {x y} hx hy ν => S.add_mem (hx ν) (hy ν)
    neg_mem' := fun {x} hx ν => S.neg_mem (hx ν)
    mul_mem' := fun {x y} hx hy ν => coeff_mul_mem_subring S hx hy ν
  }, fun _ => Iff.rfl⟩

end Hilbert16.AdditiveA
