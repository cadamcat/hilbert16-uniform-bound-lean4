import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.PacketData

/-!
# `eval`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Arithmetic`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

namespace PacketPolynomial

def eval {s : ℕ} : PacketPolynomial s → ComplexSpace s → ℂ
  | .constant z => fun _ => z
  | .input i => fun x => x i
  | .add f g => fun x => f.eval x + g.eval x
  | .mul f g => fun x => f.eval x * g.eval x
