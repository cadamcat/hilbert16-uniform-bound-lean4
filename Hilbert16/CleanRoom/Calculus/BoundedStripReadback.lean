import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
/-! # Bounded ordinary strips along selected continuations -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R W : PacketRequest m n k b} {ι κ : Type}
  {test : ι → PacketTest F n b R} {next : κ → PacketTest F n b W}

/-- The ordinary strip bound persists when the continuation keeps its
ordinary functions and domain there and reads them from a later cut.
Source: `03-separation.tex:91–112`, `04-calculus.tex:46–77`. -/
theorem BoundedTestStrips.readback (bounded : BoundedTestStrips test) (index : κ → ι)
    (value : ∀ i, (next i).ordinary.value = (test (index i)).ordinary.value)
    (domain : ∀ i, (test (index i)).ordinary.domain ⊆ (next i).ordinary.domain)
    (cut : ∀ i, (test (index i)).workingAnchor - R.backstep ≤ (next i).workingAnchor - W.backstep) :
    BoundedTestStrips next := by
  obtain ⟨width, M, width0, M0, strip⟩ := bounded
  refine ⟨width, M, width0, M0, fun i z past narrow => ?_⟩
  obtain ⟨inside, slope⟩ := strip (index i) z ((cut i).trans past) narrow
  exact ⟨domain i inside, value i ▸ slope⟩

/-- Selecting members preserves their ordinary strip bound. -/
theorem BoundedTestStrips.reindex (bounded : BoundedTestStrips test) (index : κ → ι) :
    BoundedTestStrips (fun i => test (index i)) :=
  bounded.readback index (fun _ => rfl) (fun _ _ h => h) (fun _ => le_rfl)

#print axioms BoundedTestStrips.readback
#print axioms BoundedTestStrips.reindex

end Hilbert16.CleanRoom
