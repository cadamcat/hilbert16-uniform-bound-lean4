import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `ZeroPrefixDerivativeIdentity`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Cleanup`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- The actual local zero-prefix derivative, including derivatives of the
raw function before its zero terminal leaves are canceled.
Source: 04-calculus.tex:513–537. -/
structure ZeroPrefixDerivativeIdentity (C D : PacketCore Tag F n b)
    (word : List (ComplexDerivativeSlot (n + k))) where
  local_identity : ∀ sign (j : Fin m) r x,
    x ∈ (D.raw sign ⟨j.castSucc, 0⟩).domain r →
    ∃ (W : Set (ComplexSpace (n + k)))
      (r' : (C.raw sign ⟨j.castSucc, 0⟩).Representative),
      IsOpen W ∧ x ∈ W ∧ W ⊆ (D.raw sign ⟨j.castSucc, 0⟩).domain r ∧
      (C.raw sign ⟨j.castSucc, 0⟩).tag r' = (D.raw sign ⟨j.castSucc, 0⟩).tag r ∧
      W ⊆ (C.raw sign ⟨j.castSucc, 0⟩).domain r' ∧
      Set.EqOn ((D.raw sign ⟨j.castSucc, 0⟩).value r)
        (complexIndependentJet word ((C.raw sign ⟨j.castSucc, 0⟩).value r')) W
