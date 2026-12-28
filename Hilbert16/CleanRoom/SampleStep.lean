import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.EachStep
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Transport
/-! # The sampling operations of the chronological list

Read the selected sequence, adjustment or restriction from
the history of the center calculation. None of these three
operations adds a slot or solves an equation.
Source: `05-elimination.tex:43–58,254–269,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E : Endpoint source}

def Instruction.sample : Instruction → Prop
  | .select | .adjust | .narrow .. => True
  | _ => False

namespace Endpoint

def sampling (U W : Endpoint source) : Prop :=
  (∃ (s : ℕ → ℕ) (strict : StrictMono s), (U.history.subsequence s strict).endpoint = W) ∨
  (∃ (offset : ℕ → Space (U.n + U.k)) (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd U.n (U.history.oldFree i)) = 0)
    (ok : RegimeAt (U.slots 0).core (fun a => U.anchors.point a + offset a)),
      (U.history.adjust offset small fixed ok).endpoint = W) ∨
  (∃ (S : Set (Space U.n)) (B : Set (Space U.k)) (cut : Stage.cuttable U.slots S B)
    (points : ∀ a, U.anchors.point a ∈ productSet S B),
      (U.history.narrow S B cut points).endpoint = W)

theorem each_sample (E : Endpoint source) : E.EachStep (fun U W i => i.sample → sampling U W) := by
  rcases E with ⟨Tag, m, k, n, d, G, c, Y, B, ⟨free, H⟩⟩
  change H.endpoint.EachStep _
  induction H with
  | start O _ =>
    intro j i h
    change ([] : List Instruction)[j]? = some i at h
    simp at h
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    let s (a : ℕ) := a + (Stage.store_tail Y B f ok r can).choose
    exact ih.append (.absorb f) id s rfl (fun _ h => False.elim h)
  | move H M _ _ ih =>
    refine ih.append M.instruction (M.input k) id rfl ?_
    intro _ h
    cases M <;> exact False.elim h
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ _ ih =>
    let J := (Stage.solveWithRaws Y B idx r reg).get ok
    exact ih.append (.solve b u idx) J.input s rfl (fun _ h => False.elim h)
  | adjust H offset small fixed ok ih =>
    exact ih.append .adjust id id rfl (fun _ _ => .inr (.inl ⟨offset, small, fixed, ok, rfl⟩))
  | narrow H U W cut points ih =>
    exact ih.append (.narrow U W) id id rfl (fun _ _ => .inr (.inr ⟨U, W, cut, points, rfl⟩))
  | subsequence H s strict ih =>
    exact ih.append .select id s rfl (fun _ _ => .inl ⟨s, strict, rfl⟩)

end Endpoint

theorem Segment.sample_at {X I : Endpoint source} (V : Segment X I E)
    {t : ℕ} {c : Change I.m I.k} (hc : V.changes[t]? = some c)
    {a : Instruction} (one : c.instructions = [a]) (sample : a.sample) :
    (V.stage t).sampling (V.stage (t + 1)) := by
  have length := V.boundary_succ hc
  rw [one, List.length_singleton] at length
  have read := V.instruction_inside hc le_rfl (by omega : V.boundary t < V.boundary (t + 1))
  rw [Nat.sub_self, one] at read
  rw [stage, stage, length]
  exact E.each_sample _ a read sample

#print axioms Endpoint.each_sample
#print axioms Segment.sample_at

end Hilbert16.CleanRoom
