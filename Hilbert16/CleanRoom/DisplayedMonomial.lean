import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawOperationDone
import Hilbert16.CleanRoom.Tools.JointLawOperationProducers
/-! # The displayed monomial on the retained real product -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination

namespace Calculation

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {X : Fin (s + 1) → PacketCore Tag F n b} {A : PacketRegimeWitness (X 0)}
  {v : Space (n + k) → ℝ} {spec : PacketCore Tag F n b → Prop}

/-- An operation with the record of its appended list is available to the interpreter. -/
theorem success {Z : PacketCore Tag F n b} (cut : PacketRestriction (X 0) Z)
    (inside : ∀ i, Inside (X i) Z.ordinaryDomain Z.freeDomain)
    (record : JointGrowth.RecordedAppend X Z inside)
    (value : ∀ x ∈ Z.realDomain, Z.realFunction x = (v x : ℂ)) (rule : spec Z) :
    (run X A v spec).isSome := by
  have found : ∃ K, Done X A v spec K := ⟨Z, done_of_core X A v spec cut inside record value rule⟩
  rw [run, dite_eq_left found]
  rfl

#print axioms success

end Calculation

end Hilbert16.CleanRoom
