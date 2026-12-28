import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AssignedPassive
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.EachStep
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Transport
/-! # The stage inserting a block of independent arguments

The instruction specifies the limiting unknowns. Read the
actual sampling sequence and the following chart from the
history, before any equation is imposed.
Source: `05-elimination.tex:254–269,319–332,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E : Endpoint source}

namespace Endpoint

def passiveStep (U W : Endpoint source) (i : Instruction) : Prop :=
  ∀ (q : ℕ) (v : Space q), i = .passive v →
    ∃ (u : ℕ → Space q) (hu : Tendsto u atTop (𝓝 v))
      (ok : ((Move.passive U.b v u hu).calculate U.slots).isSome)
      (points : RegimeAt (((Move.passive U.b v u hu).slots U.slots ok) 0).core
        ((Move.passive U.b v u hu).sample U.k U.anchors.point)),
      (U.history.move (.passive U.b v u hu) ok points).endpoint = W

theorem each_passive (E : Endpoint source) : E.EachStep passiveStep := by
  rcases E with ⟨Tag, m, k, n, d, G, c, Y, B, ⟨free, H⟩⟩
  change H.endpoint.EachStep _
  induction H with
  | start O _ =>
    intro j i h
    change ([] : List Instruction)[j]? = some i at h
    simp at h
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    let s (a : ℕ) := a + (Stage.store_tail Y B f ok r can).choose
    exact ih.append (.absorb f) id s rfl (fun _ _ _ h => by cases h)
  | move H M ok points ih =>
    refine ih.append M.instruction (M.input k) id rfl ?_
    intro _ q v eq
    cases M with
    | passive b z u hu =>
      obtain ⟨rfl, same⟩ := Instruction.passive.inj eq
      obtain rfl := eq_of_heq same
      exact ⟨u, hu, ok, points, rfl⟩
    | _ => cases eq
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ _ ih =>
    let J := (Stage.solveWithRaws Y B idx r reg).get ok
    exact ih.append (.solve b u idx) J.input s rfl (fun _ _ _ h => by cases h)
  | adjust H _ _ _ _ ih =>
    exact ih.append .adjust id id rfl (fun _ _ _ h => by cases h)
  | narrow H U W _ _ ih =>
    exact ih.append (.narrow U W) id id rfl (fun _ _ _ h => by cases h)
  | subsequence H s _ ih =>
    exact ih.append .select id s rfl (fun _ _ _ h => by cases h)

end Endpoint

theorem CommonInputs.unique_of_retains {U W : Endpoint source} {extra : ℕ}
    (p q : CommonInputs U W extra) (hp : p.retains) (hq : q.retains) : p = q := by
  have eq : p.ordinary = q.ordinary := Function.Embedding.ext fun i => Fin.ext ((hp i).trans (hq i).symm)
  cases p
  cases q
  cases eq
  rfl

#print axioms Endpoint.each_passive
#print axioms CommonInputs.unique_of_retains

end Hilbert16.CleanRoom
