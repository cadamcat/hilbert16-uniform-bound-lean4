import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundaryInputs
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.ResidualOrigin
/-! # The residual coordinates of a fixed-ordinary-dimension prefix -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X : Endpoint source} {i : Fin (X.d+1)} {p : ℕ} {mode : Mode}

/-- The calibrated prefix is square with no exogenous independent
inputs, and keeps the original ordinary dimension. Its original
free embedding is therefore onto. -/
theorem BoundedPrefix.free_surjective (B : BoundedPrefix X i p mode) :
    Function.Surjective B.segment.retention.free := by
  have size := Fintype.card_congr B.layout.perm
  simp only [Fintype.card_fin,Nat.add_zero] at size
  have same : X.k = B.I.k := by rw [B.dimension,← B.segment.sameFree] at size; omega
  exact ((Fintype.bijective_iff_injective_and_card B.segment.retention.free).mpr
    ⟨B.segment.retention.free.injective,by simpa only [Fintype.card_fin] using same⟩).2

/-- Every consuming promotion in this prefix is a bounded residual.
The retained prefix cannot trace an added input to an original
independent free coordinate. -/
theorem BoundedPrefix.bounded_residual (B : BoundedPrefix X i p mode)
    {j l d : ℕ} {b : Space l} {r : Promotion l B.I.m B.I.k}
    {v : Option (PacketFormula d (l+1) B.I.m B.I.k)}
    (read : B.segment.changes[j]? = some (.promotion d b r v)) :
    ∃ a : Fin l, r.residual = .bounded a := by
  obtain ⟨pos,added,trace⟩ := B.segment.positions_of_valid B.regular.2.2.1 read
  cases h : r.residual with
  | bounded a => exact ⟨a,rfl⟩
  | free a =>
    rw [h] at trace
    have outsider := Retention.free_origin added trace
    exact (outsider (B.free_surjective a)).elim

#print axioms BoundedPrefix.free_surjective
#print axioms BoundedPrefix.bounded_residual

end Hilbert16.CleanRoom.InductionCases
