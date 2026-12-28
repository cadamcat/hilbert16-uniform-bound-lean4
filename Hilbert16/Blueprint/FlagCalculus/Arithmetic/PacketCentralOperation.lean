import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `PacketCentralOperation`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Arithmetic`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

namespace PacketPolynomial

end PacketPolynomial

/-- A local operation is an identity of independent-coordinate functions.
It therefore retains all their ambient jets, rather than only path values.
Source: 04-calculus.tex:95–109,280–313,623–650. -/
structure PacketCentralOperation {s : ℕ} {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (D : PacketCore Tag F n b) (H : ComplexSpace s → ℂ) where
  restriction : PacketRestriction C D
  input_room : ∀ i, D.realDomain ⊆ (A.core i).realDomain
  local_identity : ∀ r x, x ∈ D.central.domain r →
    ∃ (W : Set (ComplexSpace (n + k)))
      (rep : ∀ i, (A.core i).central.Representative),
      IsOpen W ∧ x ∈ W ∧ W ⊆ D.central.domain r ∧
      (∀ i, (A.core i).central.tag (rep i) = D.central.tag r ∧
        W ⊆ (A.core i).central.domain (rep i)) ∧
      Set.EqOn (D.central.value r)
        (fun y => H (fun i => (A.core i).central.value (rep i) y)) W
  real_identity : ∀ x hx,
    (D.realCentral x hx).value = H (fun i =>
      ((A.core i).realCentral x (input_room i hx)).value)
