import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.TransverseCompAnalytic
/-!
# Transverse value at the center

A joint analytic map composed along the graph of an analytic profile root
takes the joint value at the center point. With the transverse derivative
as the joint map, this identifies the transverse function's center value
with the joint transverse derivative at the root point.
Source: 10-terminal.tex:199–218.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The composed transverse function agrees with the joint map at the center. -/
theorem transverse_comp_value
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (D : Space (N.profiles.count + 1) → ℝ)
    (R : Space N.profiles.count → ℝ)
    (Y₀ : Space N.profiles.count)
    (w₀ : Space (N.profiles.count + 1))
    (hpt : (Fin.snoc Y₀ (R Y₀) : Space (N.profiles.count + 1)) = w₀) :
    (fun Y : Space N.profiles.count =>
      D ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))) Y₀ = D w₀ :=
  congrArg D hpt

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.transverse_comp_value
