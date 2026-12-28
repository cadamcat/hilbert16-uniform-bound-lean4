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
import Hilbert16.CleanRoom.SampleStep
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Transport
/-! # The affine step at an actual pair of boundaries

The origin and linear map of the instruction determine
the ordinary dimensions, and the next endpoint is the
computed change of coordinates.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:254–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E : Endpoint source}

namespace Endpoint

def affineStep (U W : Endpoint source) (i : Instruction) : Prop :=
  ∀ (l : ℕ) (b c : Space l) (A : Space l ≃L[ℝ] Space l), i = .affine b c A →
    ∃ (c' : Space U.n) (A' : Space U.n ≃L[ℝ] Space U.n)
      (ok : ((Move.affine U.b c' A').calculate U.slots).isSome)
      (points : RegimeAt (((Move.affine U.b c' A').slots U.slots ok) 0).core
        ((Move.affine U.b c' A').sample U.k U.anchors.point)),
      i = .affine U.b c' A' ∧ (U.history.move (.affine U.b c' A') ok points).endpoint = W

theorem each_affine (E : Endpoint source) : E.EachStep affineStep := by
  rcases E with ⟨Tag, m, k, n, d, G, c, Y, B, ⟨free, H⟩⟩
  change H.endpoint.EachStep _
  induction H with
  | start O _ =>
    intro j i h
    change ([] : List Instruction)[j]? = some i at h
    simp at h
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    let s (a : ℕ) := a + (Stage.store_tail Y B f ok r can).choose
    exact ih.append (.absorb f) id s rfl (fun _ _ _ _ _ h => by cases h)
  | move H M ok points ih =>
    refine ih.append M.instruction (M.input k) id rfl ?_
    intro _ _ _ _ _ eq
    cases M with
    | affine b c L => exact ⟨c, L, ok, points, rfl, rfl⟩
    | _ => cases eq
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ _ ih =>
    let J := (Stage.solveWithRaws Y B idx r reg).get ok
    exact ih.append (.solve b u idx) J.input s rfl (fun _ _ _ _ _ h => by cases h)
  | adjust H _ _ _ _ ih =>
    exact ih.append .adjust id id rfl (fun _ _ _ _ _ h => by cases h)
  | narrow H U W _ _ ih =>
    exact ih.append (.narrow U W) id id rfl (fun _ _ _ _ _ h => by cases h)
  | subsequence H s _ ih =>
    exact ih.append .select id s rfl (fun _ _ _ _ _ h => by cases h)

end Endpoint

theorem Segment.affine_at {X I : Endpoint source} (V : Segment X I E)
    {t l : ℕ} {b c : Space l} {A : Space l ≃L[ℝ] Space l}
    (hc : V.changes[t]? = some (.affine b c A)) :
    (V.stage t).affineStep (V.stage (t + 1)) (.affine b c A) := by
  have length := V.boundary_succ hc
  change V.boundary (t + 1) = V.boundary t + 1 at length
  have read := V.instruction_inside hc le_rfl (by omega : V.boundary t < V.boundary (t + 1))
  rw [Nat.sub_self] at read
  rw [stage, stage, length]
  exact E.each_affine _ _ read

#print axioms Endpoint.each_affine
#print axioms Segment.affine_at

end Hilbert16.CleanRoom
