import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.EachStep
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PrefixBounds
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
import Hilbert16.CleanRoom.TubeSolve
/-! # The independent trial test at every solve of the history

The two stages of any solve instruction are its actual preceding history
and its extension by the selected implicit graph. Thus the tube estimate
at a chronological position is reduced to admission of the solved power
ball at that position.
Source: `05-elimination.tex:319–332,425–435,528–573,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Endpoint

/-- Identify a solve by the two histories it joins. -/
def SolveAt (U V : Endpoint source) (i : Instruction) : Prop :=
  ∀ (l q d : ℕ) (c : Space l) (u : Space q) (idx : Fin q → Fin (d + 1)), i = .solve c u idx →
    ∃ (Tag : Type) (M K : ℕ) (G : FlagSignature M K)
      (Y : Fin (d + 1) → RealPacketField Tag G (l + q) (Fin.append c u))
      (B : PacketRegimeWitness (Y 0).core) (H : StageHistory source Y B)
      (reg : Stage.Regular Y idx) (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome)
      (s : ℕ → ℕ) (strict : StrictMono s)
      (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
        (fun a => eraseGraphState (B.point (s a)))),
      U = H.endpoint ∧ V = (H.implicit idx reg ok s strict along).endpoint

theorem each_solve (E : Endpoint source) : E.EachStep SolveAt := by
  rcases E with ⟨Tag, m, k, n, d, G, c, Y, B, ⟨free, H⟩⟩
  change H.endpoint.EachStep _
  induction H with
  | start O _ =>
    intro j i h
    change ([] : List Instruction)[j]? = some i at h
    simp at h
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    let s (a : ℕ) := a + (Stage.store_tail Y B f ok r can).choose
    exact ih.append (.absorb f) id s rfl (fun _ _ _ _ _ _ _ h => nomatch h)
  | move H M _ _ ih =>
    refine ih.append M.instruction (M.input k) id rfl ?_
    intro _ _ _ _ _ _ _ h
    cases M <;> cases h
  | @implicit Tag n d q b u Y B H idx r reg ok s strict along ih =>
    let J := (Stage.solveWithRaws Y B idx r reg).get ok
    refine ih.append (.solve b u idx) J.input s rfl ?_
    intro _ n' q' d' b' u' idx' h
    obtain ⟨rfl, rfl, rfl, h₁, h₂, h₃⟩ := Instruction.solve.inj h
    obtain rfl := eq_of_heq h₁
    obtain rfl := eq_of_heq h₂
    obtain rfl := eq_of_heq h₃
    exact ⟨Tag, m, k, G, Y, B, H.endpoint.history, reg, ok, s, strict, along, rfl, rfl⟩
  | adjust H _ _ _ _ ih =>
    exact ih.append .adjust id id rfl (fun _ _ _ _ _ _ _ h => nomatch h)
  | narrow H U W _ _ ih =>
    exact ih.append (.narrow U W) id id rfl (fun _ _ _ _ _ _ _ h => nomatch h)
  | subsequence H s _ ih =>
    exact ih.append .select id s rfl (fun _ _ _ _ _ _ _ h => nomatch h)

end Endpoint

namespace Segment

variable {X I E : Endpoint source}

theorem tube_at (C : Segment X I E) (ρ : ℕ → ℝ) (order : ℕ) (D : PrefixData I) (i j : ℕ)
    (unit : ∀ᶠ a in atTop, 0 < C.hitScale ρ a ∧ C.hitScale ρ a ≤ 1)
    {l q d : ℕ} {c : Space l} {u : Space q} {idx : Fin q → Fin (d + 1)}
    (ins : E.instructions[j]? = some (.solve c u idx))
    (old : I.Earlier (E.atStep (j + 1)))
    (tail : (E.atStep (j + 1)).Earlier E)
    (room : C.HitRoom (E.atStep (j + 1)) tail ρ (D.powers (i + 1)).availableSource) :
    C.Tube (E.atStep j) (E.atStep (j + 1)) ρ order D i l idx := by
  obtain ⟨_, _, _, _, _, _, H, reg, ok, s, strict, along, pre, post⟩ :=
    E.each_solve j _ ins l q d c u idx rfl
  revert old tail room
  rw [pre, post]
  exact fun old tail room => C.tube_of_implicit H idx reg ok s strict along ρ order D i old tail unit room

end Segment

#print axioms Endpoint.each_solve
#print axioms Segment.tube_at

end Hilbert16.CleanRoom
