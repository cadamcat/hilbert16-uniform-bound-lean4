import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.ExponentialMonomial.Raw
/-!
# Packet core of a fixed exponential monomial

Backgrounds, logarithms, cutoffs and the real regime are the original ones.
The central function is the first-band monomial, and the formal leaf array is
its leading single exponent.
Source: 04-calculus.tex:141–158,315–354.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Classical
open Hilbert16.Blueprint Hilbert16.PacketCalculus Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem packetRequest_refines_refl (R : PacketRequest m n k b) : R.Refines R :=
  ⟨subset_rfl, subset_rfl, subset_rfl, fun _ hu => hu, le_rfl, fun _ => le_rfl,
    fun _ ht => ht, subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩

end Hilbert16.ExponentialMonomial
