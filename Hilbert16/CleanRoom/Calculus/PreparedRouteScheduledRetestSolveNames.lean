import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSolveMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.RealPacketContraction
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # The retained names through a prepared regular square -/

set_option autoImplicit false

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T TU TW : Type} {m k n MU KU NU MW KW NW dU dW q : ℕ}
  {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F n b}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {bU : Space NU} {bW : Space NW} {u : Space q}
  {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW u)}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}
  {freeU : Fin k ↪o Fin KU} {freeW : Fin k ↪o Fin KW}
  {HU : ScheduledPreparedChain source freeU YU BU} {HW : ScheduledPreparedChain source freeW YW BW}
  (p : ScheduledPreparedRetention HU.endpoint HW.endpoint)

variable {idx : Fin q → Fin (dU + 1)} {regularU : Stage.Regular YU idx}
  {regularW : Stage.Regular YW (p.slot ∘ idx)}
  (old : ScheduledPreparedRegularStep (Stage.system YU idx HU.solverReady regularU) YU BU)
  (new : ScheduledPreparedRegularStep (Stage.system YW (p.slot ∘ idx) HW.solverReady regularW) YW BW)

/-- A passive insertion precedes the retained independent ordinary
block and fixes the final block of unknowns.
Source: `04-calculus.tex:1121–1133`; `05-elimination.tex:254–269,319–332`. -/
theorem split_unknowns (pass : p.Passive) :
    ∃ σ : Fin NU ↪ Fin NW, (∀ i, bW (σ i) = bU i) ∧
      (∀ i, (σ i).val = (NW - NU) + i.val) ∧
      (∀ i, p.ordinary (Fin.castAdd q i) = Fin.castAdd q (σ i)) ∧
      ∀ j, p.ordinary (Fin.natAdd NU j) = Fin.natAdd NW j := by
  have dimension : NU + q ≤ NW + q := by
    let embedding : Fin (NU + q) ↪ Fin (NW + q) := p.ordinary
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding embedding
  let σ₀ (i : Fin NU) : Fin NW := ⟨NW - NU + i.val, by have := i.isLt; omega⟩
  have growing : StrictMono σ₀ := fun i j lt => Nat.add_lt_add_left lt _
  let σ : Fin NU ↪ Fin NW := ⟨σ₀, growing.injective⟩
  have kept (i : Fin NU) : p.ordinary (Fin.castAdd q i) = Fin.castAdd q (σ i) := by
    apply Fin.ext
    have read := pass.1 (Fin.castAdd q i)
    simp only [ScheduledPreparedChain.endpoint, Fin.val_castAdd] at read ⊢
    change _ = NW - NU + i.val
    omega
  refine ⟨σ, ?_, fun _ => rfl, kept, ?_⟩
  · intro i
    have read := p.base (Fin.castAdd q i)
    change (Fin.append bW u) (p.ordinary (Fin.castAdd q i)) = (Fin.append bU u) (Fin.castAdd q i) at read
    rw [kept] at read
    simpa only [Fin.append_left] using read
  · intro j
    apply Fin.ext
    have read := pass.1 (Fin.natAdd NU j)
    simp only [ScheduledPreparedChain.endpoint, Fin.val_natAdd] at read ⊢
    omega

/-- After the selected solves the retained scale, free and scalar
names agree with their previous names. Only the unknowns are erased.
Source: `04-calculus.tex:1107–1137`; `05-elimination.tex:254–269,319–332`. -/
def afterSolve (σ : Fin NU ↪ Fin NW) (base : ∀ i, bW (σ i) = bU i) :
    ScheduledPreparedRetention (HU.implicit idx HU.solverReady regularU old).endpoint
      (HW.implicit (p.slot ∘ idx) HW.solverReady regularW new).endpoint where
  node := p.node
  free := p.free
  ordinary := σ
  slot := p.slot
  zero := p.zero
  base := base
  original := p.original
  originalFree := p.originalFree
  freeNode := p.freeNode
  dependent := p.dependent
  coefficients := p.coefficients
  unused := p.unused

theorem afterSolve_passive (pass : p.Passive)
    (σ : Fin NU ↪ Fin NW) (base : ∀ i, bW (σ i) = bU i)
    (shift : ∀ i, (σ i).val = (NW - NU) + i.val)
    (kept : ∀ i, p.ordinary (Fin.castAdd q i) = Fin.castAdd q (σ i))
    (unknown : ∀ j, p.ordinary (Fin.natAdd NU j) = Fin.natAdd NW j) :
    (p.afterSolve old new σ base).Passive := by
  refine ⟨shift, ?_⟩
  change ∀ j : Fin NW, j ∉ range σ → bW j = 0
  intro j fresh
  have outside : Fin.castAdd q j ∉ range p.ordinary := by
    rintro ⟨i, eq⟩
    induction i using Fin.addCases with
    | left i =>
      have h := (kept i).symm.trans eq
      exact fresh ⟨i, Fin.castAdd_injective _ _ h⟩
    | right i =>
      have h := congrArg Fin.val ((unknown i).symm.trans eq)
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h
      omega
  have read := pass.2 (Fin.castAdd q j) outside
  change (Fin.append bW u) (Fin.castAdd q j) = 0 at read
  simpa only [Fin.append_left] using read

/-- Erasing the common unknown block commutes with the selected
retained projection.
Source: `04-calculus.tex:1121–1133`; `05-elimination.tex:254–269,319–332`. -/
theorem afterSolve_erase (σ : Fin NU ↪ Fin NW) (base : ∀ i, bW (σ i) = bU i)
    (kept : ∀ i, p.ordinary (Fin.castAdd q i) = Fin.castAdd q (σ i))
    (x : Space ((NW + q) + KW)) :
    (p.afterSolve old new σ base).project (eraseGraphState x) = eraseGraphState (p.project x) := by
  let w := eraseGraphState (n := NW) (k := KW) (q := q) x
  let y : Space ((NU + q) + KU) := p.project x
  change Fin.append (fun i : Fin NU => w (Fin.castAdd KW (σ i)))
      (fun i : Fin KU => w (Fin.natAdd NW (p.free i))) =
    eraseGraphState (n := NU) (k := KU) (q := q) y
  funext j
  induction j using Fin.addCases with
  | left i =>
    simp only [Fin.append_left, w, y, eraseGraphState]
    change x (Fin.castAdd KW (Fin.castAdd q (σ i))) =
      (Fin.append (fun j : Fin (NU + q) => x (Fin.castAdd KW (p.ordinary j)))
        (fun j : Fin KU => x (Fin.natAdd (NW + q) (p.free j)))) (Fin.castAdd KU (Fin.castAdd q i))
    rw [Fin.append_left, kept]
  | right i =>
    let f : Fin KU ↪o Fin KW := p.free
    let retained : Fin (NU + q) ↪ Fin (NW + q) := p.ordinary
    simp only [Fin.append_right, w, y, eraseGraphState]
    change Fin.append (fun j : Fin NW => x (Fin.castAdd KW (Fin.castAdd q j)))
        (fun j : Fin KW => x (Fin.natAdd (NW + q) j)) (Fin.natAdd NW (f i)) =
      Fin.append (fun j : Fin (NU + q) => x (Fin.castAdd KW (retained j)))
        (fun j : Fin KU => x (Fin.natAdd (NW + q) (f j))) (Fin.natAdd (NU + q) i)
    simp only [Fin.append_right]

theorem afterSolve_graphInput (σ : Fin NU ↪ Fin NW) (base : ∀ i, bW (σ i) = bU i)
    (kept : ∀ i, p.ordinary (Fin.castAdd q i) = Fin.castAdd q (σ i))
    (unknown : ∀ j, p.ordinary (Fin.natAdd NU j) = Fin.natAdd NW j)
    (x : Space (NW + KW)) (v : Space q) :
    p.project (realOrdinaryGraphInput x v) =
      realOrdinaryGraphInput ((p.afterSolve old new σ base).project x) v := by
  let f : Fin KU ↪o Fin KW := p.free
  let retained : Fin (NU + q) ↪ Fin (NW + q) := p.ordinary
  have kept' (i : Fin NU) : retained (Fin.castAdd q i) = Fin.castAdd q (σ i) := kept i
  have unknown' (i : Fin q) : retained (Fin.natAdd NU i) = Fin.natAdd NW i := unknown i
  let y : Space (NU + KU) := Fin.append (fun i : Fin NU => x (Fin.castAdd KW (σ i)))
    (fun i : Fin KU => x (Fin.natAdd NW (f i)))
  let z : Space ((NW + q) + KW) := realOrdinaryGraphInput x v
  change Fin.append (fun i : Fin (NU + q) => z (Fin.castAdd KW (retained i)))
      (fun i : Fin KU => z (Fin.natAdd (NW + q) (f i))) =
    realOrdinaryGraphInput (n := NU) (k := KU) y v
  have ord (i : Fin NU) : packetOrdinaryInput y i = packetOrdinaryInput x (σ i) := by
    change y (Fin.castAdd KU i) = x (Fin.castAdd KW (σ i))
    exact Fin.append_left _ _ _
  have free (i : Fin KU) : packetFreeInput y i = packetFreeInput x (f i) := by
    change y (Fin.natAdd NU i) = x (Fin.natAdd NW (f i))
    exact Fin.append_right _ _ _
  unfold realOrdinaryGraphInput
  funext j
  induction j using Fin.addCases with
  | left j =>
    simp only [Fin.append_left]
    change Fin.append (Fin.append (packetOrdinaryInput x) v) (packetFreeInput x)
        (Fin.castAdd KW (retained j)) = Fin.append (packetOrdinaryInput y) v j
    rw [Fin.append_left]
    induction j using Fin.addCases with
    | left i => rw [kept', Fin.append_left, Fin.append_left, ord]
    | right i => rw [unknown', Fin.append_right, Fin.append_right]
  | right i =>
    simp only [Fin.append_right]
    change Fin.append (Fin.append (packetOrdinaryInput x) v) (packetFreeInput x)
        (Fin.natAdd (NW + q) (f i)) = packetFreeInput y i
    rw [Fin.append_right, free]

#print axioms split_unknowns
#print axioms afterSolve_passive
#print axioms afterSolve_erase
#print axioms afterSolve_graphInput

end Hilbert16.CleanRoom.ScheduledPreparedRetention
