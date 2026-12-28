import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Subfamilies of the original controlled packet tests -/

namespace Hilbert16.Blueprint

/-- The same selection operation retains every ordinary-family control. -/
def ControlledFamily.reindex {n : ℕ} {b : Space n} {N : ℕ} {ι κ : Type}
    (A : ControlledFamily ι n b N) (index : κ → ι) : ControlledFamily κ n b N where
  test := fun i => A.test (index i)
  backgroundCount := A.backgroundCount
  background := fun i => A.background (index i)
  commonBound := A.commonBound
  commonBound_positive := A.commonBound_positive
  background_bound := fun i => A.background_bound (index i)
  smallJetModulus := A.smallJetModulus
  modulus_nonnegative := A.modulus_nonnegative
  modulus_zero := A.modulus_zero
  jet_bound := fun i => A.jet_bound (index i)
  individual_return := fun W hW hb i => A.individual_return W hW hb (index i)

@[simp] theorem ControlledPacketTests.reindex_test {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {ι κ : Type}
    (A : ControlledPacketTests F b R ι) (index : κ → ι) (i : κ) :
    (A.reindex index).test i = A.test (index i) := rfl

#print axioms ControlledPacketTests.reindex
#print axioms ControlledFamily.reindex

end Hilbert16.Blueprint
