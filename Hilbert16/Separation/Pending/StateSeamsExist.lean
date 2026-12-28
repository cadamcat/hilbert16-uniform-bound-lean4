import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Pending.StateSeamInputs
import Hilbert16.Separation.Pending.StateSeamsOfInputs
import Hilbert16.Separation.StateSeams
/-!
# Existence of the seam cutoffs of a state

Every state of the path supply has seam cutoffs at every join below any level:
the smooth cutoffs centred at its good contours, from the slope and width inputs.
Source: 03-separation.tex:270–294, 379–411.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Assembly: `exists_state_seams_of_inputs` with the inputs of `exists_state_seam_inputs` (which
need `horizontal_phase` and a rate-derivative bound of the path estimates).
Source: 03-separation.tex:270–294, 379–411. -/
theorem exists_state_seams {D : PacketData C} (V : PacketPathSupply C D) (h : V.History)
    (p : Fin m) :
    ∃ L : VanishingModulus, ∀ H : RateThreshold m,
      ∃ σ : StateSeams ((V.state h).family.test ()) H p, σ.loss = L :=
  exists_state_seams_of_inputs (V.state h) p (exists_state_seam_inputs V h p).1
    (exists_state_seam_inputs V h p).2

end Hilbert16.Separation
