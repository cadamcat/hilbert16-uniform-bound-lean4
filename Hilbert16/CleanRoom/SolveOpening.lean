import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PromotionResponse
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.ThicknessEquation
import Hilbert16.CleanRoom.ThicknessSolve
/-! # The initial transverse equation after a square solve

The additional thickness coordinate lies before the block
of unknowns. A promotion instead carries a signed identity
of the input maps. Both are retained on the actual solved
chart at its selected indices.
Source: `05-elimination.tex:254–262,319–332,345–381`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {Tag : Type} {M N K d q : ℕ} {G : FlagSignature M K} {c : Space N} {v : Space q}
  {Z : Fin (d + 1) → RealPacketField Tag G (N + q) (Fin.append c v)}
  {B : PacketRegimeWitness (Z 0).core} {time : ℕ → ℕ}

theorem openingEquation.solve (H : StageHistory source Z B) {h : I.Earlier H.endpoint}
    (eq : R.openingEquation h time) (fresh : R.mode.fresh = 1 → 0 < N)
    (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Z idx)
    (ok : (Stage.solveWithRaws Z B idx H.ready reg).isSome)
    (s : ℕ → ℕ) (strict : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Z B idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a)))) :
    R.openingEquation (h.trans (H.implicit_earlier idx reg ok s strict along)) (time ∘ s) := by
  unfold openingEquation at eq ⊢
  cases mode : R.mode with
  | thickness =>
    rw [mode] at eq
    obtain ⟨j, recorded⟩ := eq
    let l : Fin N := ⟨0, fresh (by rw [mode]; rfl)⟩
    have same : j = Fin.castAdd q l := Fin.ext recorded.1
    subst j
    exact ⟨l, recorded.solve H idx reg ok s strict along⟩
  | promotion =>
    rw [mode] at eq
    exact PromotionEquation.extend eq (H.implicit_earlier idx reg ok s strict along)

#print axioms openingEquation.solve

end Hilbert16.CleanRoom.LiftRequest
