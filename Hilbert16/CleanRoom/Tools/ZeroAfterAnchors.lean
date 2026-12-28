import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ZeroAdjustAnchors
import Hilbert16.CleanRoom.Transport
/-! # Corrections which vanish on some places, read on the anchors

A correction moves the anchors by its offset at the same index. So every
correction from a given instruction index on vanishes on a set of places once
the anchors do not move on these places across each such correction. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Endpoint

private theorem read_anchors_congr {U V : Endpoint source} (h : U = V) (a : ℕ) (i : InputPlace) :
    i.read (U.anchors.point a) = i.read (V.anchors.point a) := by
  subst h
  rfl

/-- The anchors do not move on the places of `S` across any correction at an
instruction index from `L` on. -/
def StillAfter (E : Endpoint source) (L : ℕ) (S : InputPlace → Prop) : Prop :=
  ∀ c, L ≤ c → E.instructions[c]? = some .adjust → ∀ a (i : InputPlace), S i →
    i.read ((E.atStep (c+1)).anchors.point a) = i.read ((E.atStep c).anchors.point a)

/-- The condition passes to the chart before one more operation. -/
theorem StillAfter.of_step {U V : Endpoint source} {L : ℕ} {S : InputPlace → Prop} {i : Instruction}
    (g : U.Earlier V) (instr : V.instructions = U.instructions ++ [i]) (h : V.StillAfter L S) :
    U.StillAfter L S := by
  intro c hc read a j hj
  have lenU : U.instructions.length = U.path.length := by simp [Endpoint.instructions]
  have lt : c < U.instructions.length := by
    by_contra hge
    push_neg at hge
    rw [List.getElem?_eq_none hge] at read
    cases read
  have readV : V.instructions[c]? = some .adjust := by
    rw [instr, List.getElem?_append_left lt]
    exact read
  have e1 : V.atStep (c+1) = U.atStep (c+1) := g.atStep_le (by omega)
  have e0 : V.atStep c = U.atStep c := g.atStep_le (by omega)
  rw [← read_anchors_congr e1, ← read_anchors_congr e0]
  exact h c hc readV a j hj

set_option backward.isDefEq.respectTransparency false in
/-- Every correction from `L` on vanishes on `S` when the anchors do not move on
`S` across it. -/
theorem zeroAfter_of_still {L : ℕ} {S : InputPlace → Prop} :
    ∀ E : Endpoint source, E.StillAfter L S → E.history.chain.ZeroAfter L S := by
  intro E
  rcases E with ⟨Tag,M,K,N,d,G,c,Y,B,⟨free,H⟩⟩
  change (StageHistory.mk free H).endpoint.StillAfter L S → H.ZeroAfter L S
  induction H with
  | start O _ => exact fun _ => trivial
  | @absorb _ _ _ _ Y B H r f adm ok pos can ih =>
    intro h
    exact ih (h.of_step (Endpoint.at_last_step ((StageHistory.mk free H).absorb_path f adm ok pos can)).choose
      ((StageHistory.mk free H).absorb_instructions f adm ok pos can))
  | move H Mv ok points ih =>
    intro h
    exact ih (h.of_step ((StageHistory.mk free H).move_earlier Mv ok points)
      ((StageHistory.mk free H).move_instructions Mv ok points))
  | @implicit _ _ _ _ b u Y B H idx r reg ok s hs along ih =>
    intro h
    exact ih (h.of_step ((StageHistory.mk free H).implicit_earlier idx reg ok s hs along)
      ((StageHistory.mk free H).implicit_instructions idx reg ok s hs along))
  | @adjust _ _ _ _ Y' B' H offset small fixed ok ih =>
    intro h
    let H₀ := StageHistory.mk free H
    have g := H₀.adjust_earlier offset small fixed ok
    have instr := H₀.adjust_instructions offset small fixed ok
    refine ⟨ih (h.of_step g instr), fun hL a i hi => ?_⟩
    have len₀ : H₀.endpoint.instructions.length = H₀.endpoint.path.length := by
      simp [Endpoint.instructions]
    have lenE : (H₀.adjust offset small fixed ok).endpoint.path.length = H₀.endpoint.path.length + 1 := by
      have l := congrArg List.length instr
      simp only [Endpoint.instructions, List.length_map, List.length_append, List.length_singleton] at l
      exact l
    have read : (H₀.adjust offset small fixed ok).endpoint.instructions[H₀.endpoint.path.length]? =
        some .adjust := by
      rw [instr, List.getElem?_append_right (by omega), len₀, Nat.sub_self]
      rfl
    have move := h H₀.endpoint.path.length hL read a i hi
    have e1 : (H₀.adjust offset small fixed ok).endpoint.atStep (H₀.endpoint.path.length + 1) =
        (H₀.adjust offset small fixed ok).endpoint := by
      rw [← lenE]
      exact Endpoint.atStep_length _
    have e0 : (H₀.adjust offset small fixed ok).endpoint.atStep H₀.endpoint.path.length = H₀.endpoint := by
      rw [g.atStep_le le_rfl]
      exact Endpoint.atStep_length _
    change i.read (((H₀.adjust offset small fixed ok).endpoint.atStep (H₀.endpoint.path.length + 1)).anchors.point a) =
      i.read (((H₀.adjust offset small fixed ok).endpoint.atStep H₀.endpoint.path.length).anchors.point a) at move
    rw [read_anchors_congr e1, read_anchors_congr e0] at move
    have anchorsE : (H₀.adjust offset small fixed ok).endpoint.anchors.point =
        fun a => B'.point a + offset a := ok.choose_spec
    rw [anchorsE] at move
    change i.read (B'.point a + offset a) = i.read (B'.point a) at move
    rw [InputPlace.read_add] at move
    linarith
  | narrow H U W cut inside ih =>
    intro h
    exact ih (h.of_step ((StageHistory.mk free H).narrow_earlier U W cut inside)
      ((StageHistory.mk free H).narrow_instructions U W cut inside))
  | subsequence H s hs ih =>
    intro h
    exact ih (h.of_step ((StageHistory.mk free H).subsequence_earlier s hs)
      ((StageHistory.mk free H).subsequence_instructions s hs))

#print axioms Endpoint.StillAfter.of_step
#print axioms Endpoint.zeroAfter_of_still

end Endpoint

end Hilbert16.CleanRoom
