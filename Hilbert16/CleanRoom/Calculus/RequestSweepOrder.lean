import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # The orders of a paired sweep request. -/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- At the same angles and backstep, pay both the working orders and the
real sweeps. The ordinary jet order also pays the old Taylor order. -/
def _root_.Hilbert16.Blueprint.PacketRequest.forSweepOrder (W : PacketRequest m n k b) (d : ℕ) :
    PacketRequest m n k b :=
  { W with jetOrder := max d (max W.jetOrder W.taylorOrder), taylorOrder := max d W.taylorOrder }

/-- The order enlargement keeps all other controls. -/
theorem _root_.Hilbert16.Blueprint.PacketRequest.refines_forSweepOrder (W : PacketRequest m n k b) (d : ℕ) :
    W.Refines (W.forSweepOrder d) :=
  ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h,
    subset_rfl, (le_max_left _ _).trans (le_max_right _ _), le_max_right _ _, le_rfl,
    subset_rfl, subset_rfl, fun _ h => h⟩

#print axioms Hilbert16.Blueprint.PacketRequest.refines_forSweepOrder

end Hilbert16.CleanRoom
