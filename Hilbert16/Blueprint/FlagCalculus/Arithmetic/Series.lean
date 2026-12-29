import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval

/-!
# `series`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Arithmetic`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

namespace PacketPolynomial

/-- Formal multiplication is Hahn convolution, with the original analytic
germs as coefficients. The output packet supplies the stronger prefix support. -/
def series {s : ℕ} (A : Fin s → Retest.CoefficientArray m (ComplexOrdinaryGerm b)) :
    PacketPolynomial s → HahnSeries (Retest.FlagExponent m) (ComplexOrdinaryGerm b)
  | .constant z => HahnSeries.single 0 (ComplexOrdinaryGerm.ofFun (fun _ => z) analyticAt_const)
  | .input i => (A i).toHahnSeries
  | .add f g => series A f + series A g
  | .mul f g => series A f * series A g
