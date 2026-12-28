import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffinePosition
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AssignedAffine
import Hilbert16.CleanRoom.AssignedAt
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonInterior
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreshPositions
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetainedSwap
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Transport
/-! # The assigned values after the last interchange

The chronological instruction determines the old affine
change and its origins. The new one exchanges the last two
independent arguments while fixing the lower variables.
Source: `05-elimination.tex:254–269,319–332,710–724,917–926`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {u z : Space 1}
  {TU : Type} {MU NU KU dU : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {YU : Fin (dU + 1) → RealPacketField TU GU (NU + 1 + 1) (Fin.append (Fin.append bU z) u)}
  {BU : PacketRegimeWitness (YU 0).core}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + 1 + 1) (Fin.append (Fin.append bW z) u)}
  {BW : PacketRegimeWitness (YW 0).core} {time slot : ℕ → ℕ} {pw budget B depth a : ℕ}

set_option maxHeartbeats 3200000 in
theorem assignedAt.swap (calculus : Packages.FormulaPacketClosure source)
    (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
    (before : D.atStep a = HU.endpoint)
    (read : D.instructions[a]? = some (.affine (Fin.append (Fin.append bU z) u)
      (Fin.append (Fin.append bU u) z) (Replacement.swap NU)))
    {old : J.Earlier HU.endpoint} {new : I.Earlier HW.endpoint} {hk : I.k = KW}
    {after : HU.endpoint.Earlier D}
    {p : CommonInputs HU.endpoint HW.endpoint R.mode.fresh} {proj : CommonInputs J I 1}
    (prev : R.assignedAt new hk old after p proj time slot pw B (budget + 1) depth) :
    ∃ (YW' : Fin (dW + 1) → RealPacketField TW GW (NW + 1 + 1) (Fin.append (Fin.append bW u) z))
      (BW' : PacketRegimeWitness (YW' 0).core) (HW' : StageHistory source YW' BW')
      (hW : HW.endpoint.Earlier HW'.endpoint),
      HW'.endpoint.instructions = HW.endpoint.instructions ++
        [.affine (Fin.append (Fin.append bW z) u) (Fin.append (Fin.append bW u) z) (Replacement.swap NW)] ∧
      HW.endpoint.AnchorsKept HW'.endpoint hW ∧
      ∃ (YU' : Fin (dU + 1) → RealPacketField TU GU (NU + 1 + 1) (Fin.append (Fin.append bU u) z))
        (BU' : PacketRegimeWitness (YU' 0).core) (HU' : StageHistory source YU' BU'),
        D.atStep (a + 1) = HU'.endpoint ∧
        ∃ (old' : J.Earlier HU'.endpoint) (after' : HU'.endpoint.Earlier D)
          (p' : CommonInputs HU'.endpoint HW'.endpoint R.mode.fresh),
          R.assignedAt (new.trans hW) hk old' after' p' proj time slot pw B budget depth := by
  have move := D.each_affine _ _ read
  rw [before] at move
  obtain ⟨c, A, ok, points, eq, next⟩ :=
    move _ _ _ _ rfl
  obtain ⟨_, _, hc, hA⟩ := Instruction.affine.inj eq
  have ec : Fin.append (Fin.append bU u) z = c := eq_of_heq hc
  have eA : Replacement.swap NU = A := eq_of_heq hA
  subst c A
  have later := D.atStep_earlier (a + 1)
  rw [← next] at later
  obtain ⟨c', A', ret, YW', BW', HW', S, _, changes, _, _, kept, row⟩ :=
    assignedAt.affine (after := later) calculus HU HW _ _ ok points prev
  obtain ⟨hc', hA'⟩ := ret.exchange prev.row.2.2.1 p.count
  subst c' A'
  refine ⟨YW', BW', HW', S.earlier, ?_, kept, ?_⟩
  · rw [← S.expands, changes]
    rfl
  · exact ⟨_, _, HU.move (.affine _ _ _) ok points, next.symm, _, later, _, row⟩

#print axioms assignedAt.swap

end Hilbert16.CleanRoom.LiftRequest
