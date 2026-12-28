import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Holomorphic representatives on a common ordinary room -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.Retest Hilbert16.OneRateLayers
open scoped Topology

/-- An ordinary coefficient germ has a holomorphic representative on `U`
whose restriction to real points gives the specified real analytic germ. -/
def OrdinaryRepresentedOn {n : ℕ} {b : Space n}
    (U : Set (ComplexSpace n)) (c : ComplexOrdinaryGerm b) : Prop :=
  ∃ f : ComplexSpace n → ℂ, AnalyticOnNhd ℂ f U ∧
    ((fun t : Space n => f (complexify t)) : Germ (𝓝 b) ℂ) = c.val

/-- Use the coefficient germs represented on `U` as the carrier of a
subring. Constants represent zero and one. Add, negate and multiply the
chosen holomorphic functions for the remaining closure fields; the germ
equalities follow from the corresponding operations on `Germ` and the
subring coercion. No openness or neighbourhood premise on `U` is needed
for these algebraic closure assertions.
Source: `06-additive.tex:1713–1748`; `04-calculus.tex:90–109`. -/
theorem ordinaryRepresentedOn_subring {n : ℕ} {b : Space n}
    (U : Set (ComplexSpace n)) :
    ∃ S : Subring (ComplexOrdinaryGerm b),
      ∀ c, c ∈ S ↔ OrdinaryRepresentedOn U c := by
  refine ⟨{
    carrier := {c | OrdinaryRepresentedOn U c}
    zero_mem' := ?zero
    one_mem' := ?one
    add_mem' := ?add
    neg_mem' := ?neg
    mul_mem' := ?mul
  }, ?mem⟩
  case zero =>
    refine ⟨fun _ => 0, analyticOnNhd_const, ?_⟩
    change ((fun _ : Space n => (0 : ℂ)) : Germ (𝓝 b) ℂ) =
      (0 : ComplexOrdinaryGerm b).val
    exact Germ.coe_zero
  case one =>
    refine ⟨fun _ => 1, analyticOnNhd_const, ?_⟩
    change ((fun _ : Space n => (1 : ℂ)) : Germ (𝓝 b) ℂ) =
      (1 : ComplexOrdinaryGerm b).val
    exact Germ.coe_one
  case add =>
    rintro c d ⟨f, hf, hfval⟩ ⟨g, hg, hgval⟩
    refine ⟨f + g, hf.add hg, ?_⟩
    rw [Subring.coe_add, ← hfval, ← hgval]
    exact Germ.coe_add (fun t : Space n => f (complexify t))
      (fun t : Space n => g (complexify t))
  case neg =>
    rintro c ⟨f, hf, hfval⟩
    refine ⟨-f, hf.neg, ?_⟩
    rw [Subring.coe_neg, ← hfval]
    exact Germ.coe_neg (fun t : Space n => f (complexify t))
  case mul =>
    rintro c d ⟨f, hf, hfval⟩ ⟨g, hg, hgval⟩
    refine ⟨f * g, hf.mul hg, ?_⟩
    rw [Subring.coe_mul, ← hfval, ← hgval]
    exact Germ.coe_mul (fun t : Space n => f (complexify t))
      (fun t : Space n => g (complexify t))
  case mem =>
    intro c
    rfl

end Hilbert16.AdditiveA
