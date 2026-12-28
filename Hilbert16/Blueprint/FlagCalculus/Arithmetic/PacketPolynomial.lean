import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData

/-!
# `PacketPolynomial`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Arithmetic`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Arithmetic here is raw: no positivity or boundedness is assumed. -/
inductive PacketPolynomial (s : ℕ) where
  | constant (z : ℂ)
  | input (i : Fin s)
  | add (f g : PacketPolynomial s)
  | mul (f g : PacketPolynomial s)
