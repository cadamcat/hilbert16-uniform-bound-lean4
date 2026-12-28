import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreshMiddle
import Hilbert16.CleanRoom.GraphSelection
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PassivePosition
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StableStep
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.AssignedPassive
import Hilbert16.CleanRoom.Tools.Sel.AssignedSwap
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Transport
/-! # The two intermediate moves of a one-coordinate replacement, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:254–269,319–332,710–724,917–926`.  -/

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
  {YU : Fin (dU + 1) → RealPacketField TU GU (NU + 1) (Fin.append bU z)}
  {BU : PacketRegimeWitness (YU 0).core}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + 1) (Fin.append bW z)}
  {BW : PacketRegimeWitness (YW 0).core} {time slot : ℕ → ℕ} {pw budget B depth a : ℕ}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 3200000 in

theorem assignedAtSel.insert_swap (calculus : Packages.FormulaPacketClosure source)
    (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
    (before : D.atStep a = HU.endpoint)
    (enter : D.instructions[a]? = some (.passive u))
    (read : D.instructions[a + 1]? = some (.affine (Fin.append (Fin.append bU z) u)
      (Fin.append (Fin.append bU u) z) (Replacement.swap NU)))
    {old : J.Earlier HU.endpoint} {new : I.Earlier HW.endpoint} {hk : I.k = KW}
    {after : HU.endpoint.Earlier D}
    {p : CommonInputs HU.endpoint HW.endpoint R.mode.fresh} {proj : CommonInputs J I 1}
    (prev : R.assignedAtSel fr new hk old after p proj time slot pw B (budget + 2) depth) :
    ∃ (YW' : Fin (dW + 1) → RealPacketField TW GW (NW + 1 + 1) (Fin.append (Fin.append bW u) z))
      (BW' : PacketRegimeWitness (YW' 0).core) (HW' : StageHistory source YW' BW')
      (hW : HW.endpoint.Earlier HW'.endpoint),
      HW'.endpoint.instructions = HW.endpoint.instructions ++
        [.passive u, .affine (Fin.append (Fin.append bW z) u)
          (Fin.append (Fin.append bW u) z) (Replacement.swap NW)] ∧
      (∀ {O : Endpoint source} (dim : I.k = O.k),
        O.StableThrough HW.endpoint (fun j => Fin.cast dim (R.retention.free (fr j)))
          (R.ambientReferenceTransverse ∘ I.indexAt HW.endpoint new) pw →
        O.StableThrough HW'.endpoint (fun j => Fin.cast dim (R.retention.free (fr j)))
          (R.ambientReferenceTransverse ∘ I.indexAt HW'.endpoint (new.trans hW)) pw) ∧
      ∃ (YU' : Fin (dU + 1) → RealPacketField TU GU (NU + 1 + 1) (Fin.append (Fin.append bU u) z))
        (BU' : PacketRegimeWitness (YU' 0).core) (HU' : StageHistory source YU' BU'),
        D.atStep (a + 2) = HU'.endpoint ∧
        ∃ (old' : J.Earlier HU'.endpoint) (after' : HU'.endpoint.Earlier D)
          (p' : CommonInputs HU'.endpoint HW'.endpoint R.mode.fresh),
          R.assignedAtSel fr (new.trans hW) hk old' after' p' proj time slot pw B budget depth := by
  have move := D.each_passive _ _ enter
  rw [before] at move
  obtain ⟨v, hv, ok, points, next⟩ := move 1 u rfl
  have later := D.atStep_earlier (a + 1)
  rw [← next] at later
  obtain ⟨Y₁, B₁, H₁, h₁, first, _, _, kept, row⟩ :=
    assignedAtSel.passive (after := later) calculus HU HW u v hv ok points prev
  obtain ⟨Y₂, B₂, H₂, h₂, last, keep, result⟩ :=
    assignedAtSel.swap calculus (HU.move (.passive _ u v hv) ok points) H₁ next.symm read row
  refine ⟨Y₂, B₂, H₂, h₁.trans h₂, ?_, ?_, result⟩
  · rw [last, first, List.append_assoc]
    rfl
  intro O dim stable
  have pos := prev.row.2.2.2.2.2.2.1.mono fun _ hi => hi.1
  have pos' := row.row.2.2.2.2.2.2.1.mono fun _ hi => hi.1
  have step : O.StableThrough H₁.endpoint (fun j => Fin.cast dim (R.retention.free (fr j)))
      (R.ambientReferenceTransverse ∘ I.indexAt H₁.endpoint (new.trans h₁)) pw := by
    rw [Endpoint.indexAt_trans new h₁]
    intro U init final eq
    exact stable.extend_kept kept (Endpoint.one_step_length first).le pos init final eq
  rw [Endpoint.indexAt_trans (new.trans h₁) h₂]
  intro U init final eq
  exact step.extend_kept keep (Endpoint.one_step_length last).le pos' init final eq

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedAtSel.insert_swap
