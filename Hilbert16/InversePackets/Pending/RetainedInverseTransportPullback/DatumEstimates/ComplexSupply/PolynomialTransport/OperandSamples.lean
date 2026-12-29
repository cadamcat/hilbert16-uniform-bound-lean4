import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Atoms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.GermCopies
/-! # The finite operands of each nonterminal polynomial sample -/

noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial

open Filter Set Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
  Hilbert16.PacketCalculus.SourceDemand Hilbert16.CleanRoom
open scoped Topology

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} (X : PacketTuple C s)
  (maps : ∀ i, LooseEvaluationMap C (X.core i)) (p : PacketPolynomial s) (law : ComplexDatumLaw C)

theorem raw_owning_room {R : PacketRequest m n k b}
    {t : PacketTest F n b (sourcePlan X maps p law R).working} (E : PacketEvaluation C t)
    {z : ℂ} {side : Bool} {j : Fin m} {α : Space j.val}
    (old : z ∈ (evaluate X maps p law R E).domain side ⟨j.castSucc, α⟩) :
    z ∈ (t.geometry.room side j).domain := by
  have inside : z ∈ polyLabelRoom (t.weaken (to_source X maps p law R)) side ⟨j.castSucc, α⟩ :=
    old.1.1.2
  rw [polyLabelRoom_band, t.weaken_room_of_backstep (to_source X maps p law R) rfl side j] at inside
  exact inside

end Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial
