import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularCriticalPieceFloors
import Hilbert16.CleanRoom.Calculus.AngularLabelCharges
/-! # Charges of the original atoms in a coupled prefix

The label inventory is finite at a selected coupling and is fixed before
forming the numerical replies. Source: 03-separation.tex:521–700,959–1053;
04-calculus.tex:407–429,504–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- The selected raw atoms and the backgrounds use the prescribed physical rate. -/
def prefixPieceCharge (C : PacketCore Tag F n b) (labels : Finset (Bool × PacketLabel m))
    (r : ℝ) : PacketAtom C → ℝ := by
  classical
  exact fun a => match a with
    | .raw sign α => if (sign, α) ∈ labels then r else 0
    | .background _ _ _ => r
    | .backgroundRaw _ _ _ => 0
    | .logarithm _ _ _ => 0
    | .cutoff _ => 0

/-- A measured reply pays the original terms of every coupling in its finite inventory. -/
theorem OriginalCriticalPieceFloor.of_atomCharges (B : DifferentiatedPacketBounds A E)
    {p : Fin m} {ell : Space m} {labels : Finset (Bool × PacketLabel m)} {r : ℝ}
    (labelsRead : criticalPieceLabels p ell ⊆ labels)
    (charges : HasAtomSourceCharge B.toUniformPacketBounds (prefixPieceCharge C labels r)) :
    OriginalCriticalPieceFloor B p ell r := by
  classical
  apply OriginalCriticalPieceFloor.of_labels B
  · intro q α ht eq _ _ _ _
    have paid := charges q
    rw [eq] at paid
    simpa only [prefixPieceCharge, if_pos (labelsRead ht)] using paid
  · intro q _ atom _ _ _ _
    obtain ⟨l, eq⟩ := atom
    have paid := charges q
    rw [eq] at paid
    exact paid

#print axioms OriginalCriticalPieceFloor.of_atomCharges

end Hilbert16.CleanRoom
