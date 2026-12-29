import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.CleanRoom.Calculus.AngularRestrictionPrecision
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.AngularSourceReserve
/-! # Physical source floors at fixed labels

The precision times the lower cost is read at the original label, for
all the words of the request. Restricting the request keeps this
physical charge. Source: 03-separation.tex:174–205; 04-calculus.tex:95–127,407–489.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.RequestBoundsRestriction Hilbert16.Blueprint.FrameEstimateRestriction
open Hilbert16.FramePolynomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- Each selected source pays its prescribed charge at its atom. -/
def HasAtomSourceCharge (B : UniformPacketBounds A E) (charge : PacketAtom C → ℝ) : Prop :=
  ∀ q : PacketSourceIndex B, charge q.atom ≤ q.term.precision * q.term.costLower

end Hilbert16.CleanRoom
