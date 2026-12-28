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
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.EachStep
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.WrittenSlot
/-! # The stage immediately following a store

Read both endpoints of the store in the chronological
history. The smaller domain and the shift of the sequence
are the ones selected by that history.
Source: `05-elimination.tex:48–58,254–269,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E : Endpoint source}

def storedStep (U W : Endpoint source) (i : Instruction) : Prop :=
  ∀ f : U.Expression, i = .absorb f →
    ∃ (adm : Stage.wellFormed U.slots U.anchors f) (ok : (U.history.packet f).isSome)
      (pos : ((U.history.packet f).get ok).Positive) (can : Stage.canStore U.slots U.anchors f ok),
      (U.history.absorb f adm ok pos can).endpoint = W

theorem each_store (E : Endpoint source) : E.EachStep storedStep := by
  rcases E with ⟨Tag, m, k, n, d, G, c, Y, B, ⟨free, H⟩⟩
  change H.endpoint.EachStep _
  induction H with
  | start O _ =>
    intro j i h
    change ([] : List Instruction)[j]? = some i at h
    simp at h
  | @absorb _ _ _ _ Y B H r f adm ok pos can ih =>
    let s (a : ℕ) := a + (Stage.store_tail Y B f ok r can).choose
    refine ih.append (.absorb f) id s rfl ?_
    intro _ g eq
    obtain rfl : f = g := by cases eq; rfl
    exact ⟨adm, ok, pos, can, rfl⟩
  | move H M _ _ ih =>
    refine ih.append M.instruction (M.input k) id rfl ?_
    intro _ _ eq
    cases M <;> cases eq
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ _ ih =>
    let J := (Stage.solveWithRaws Y B idx r reg).get ok
    exact ih.append (.solve b u idx) J.input s rfl (fun _ _ h => by cases h)
  | adjust H _ _ _ _ ih =>
    exact ih.append .adjust id id rfl (fun _ _ h => by cases h)
  | narrow H U W _ _ ih =>
    exact ih.append (.narrow U W) id id rfl (fun _ _ h => by cases h)
  | subsequence H s _ ih =>
    exact ih.append .select id s rfl (fun _ _ h => by cases h)

theorem stored_at_position (q : Position source (E.n + E.k)) (hq : q ∈ E.path) :
    storedStep q.before (E.atStep (q.before.path.length + 1)) q.instruction := by
  have step := E.each_store _ _ (before_instruction hq)
  rw [show q.before.instructions.length = q.before.path.length from List.length_map _,
    (before_earlier hq).atStep_length] at step
  exact step

#print axioms each_store
#print axioms stored_at_position

end Hilbert16.CleanRoom.Endpoint
