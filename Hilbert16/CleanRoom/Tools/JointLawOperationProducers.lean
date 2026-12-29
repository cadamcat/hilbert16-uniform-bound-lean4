import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.CleanRoom.Tools.JointLawGrowth
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
/-! # Polynomial and monomial laws on an accumulated list -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus

variable {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C} {Z : FrameAtom C}

abbrev polynomialGrowth (X : PacketTuple C s) (p : PacketPolynomial s) (D : DatumFamily Y)
    (context : Fin t) (input : Fin s → Fin t) :=
  framePolyGrowthBound X p (datumGrowth D ∘ input) (datumGrowth D context)

variable (X : PacketTuple C s) (p : PacketPolynomial s) (D : DatumFamily Y)
  (context : Fin t) (input : Fin s → Fin t)

end Hilbert16.CleanRoom.JointGrowth
