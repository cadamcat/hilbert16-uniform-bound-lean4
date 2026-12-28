import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexTubeField
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.PacketTests

/-!
# `complexTubeField_append`

One declaration of `Hilbert16.Blueprint.FlagCalculus.ComplexRootJets`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

namespace Packages

end Packages

@[simp]
theorem complexTubeField_append {p q : ℕ} (P : ComplexTubeEquation p q)
    (y : ComplexSpace p) (x : ComplexSpace q) :
    complexTubeField P (Fin.append y x) = P.equation (y, x) := by
  simp [complexTubeField]
