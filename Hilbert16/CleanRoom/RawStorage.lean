import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.RawInvariant
import Hilbert16.CleanRoom.RawMove
import Hilbert16.CleanRoom.RawSelections
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.RealRestriction
import Hilbert16.CleanRoom.RegimeGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawGrowthReaders
import Hilbert16.CleanRoom.Tools.JointLawStoreCut
/-! # Storing an expression of arbitrary order on a common product -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M K l d : ℕ} {G : FlagSignature M K} {c : Space l}
  {Y : Fin (d+1) → RealPacketField Tag G l c} {B : PacketRegimeWitness (Y 0).core}
  (H : RawStack source Y B)

include H

/-- All the old slots can be restricted at once, independently of
their orders, because they share the same real domain and lifts.
Source: `04-calculus.tex:223–241,1068–1105`. -/
theorem cuttable (U : Set (Space l)) (V : Set (Space K)) (sub : Inside (Y 0).core U V)
    (points : ∀ a, B.point a ∈ productSet U V) : Stage.cuttable Y U V :=
  H.ready.cuttable B U V sub points

/-- The selected tail enters the actual room of the result. The
new entry and every old operand are then available on that room.
Source: `04-calculus.tex:223–241,623–652,1068–1105`. -/
theorem storage (f : PacketFormula (d+1) l M K) (ok : (f.interpret Y B).isSome) :
    ∃ cut : Stage.canStore Y B f ok, ∃ s : ℕ → ℕ, StrictMono s ∧
      RegimeAt (Stage.store Y B f ok cut 0).core (B.point ∘ s) := by
  have result := H.result f (Option.some_get ok).symm
  have enters := PacketFormula.result_tail Y B result
  have cut : Stage.canStore Y B f ok := JointGrowth.ordinary_store result
  refine ⟨cut,regimeAt_of_free_tail B _ B.point ?_ B.ordinary_converges (fun _ _ => rfl)⟩
  rw [Stage.store_domain]
  exact enters

theorem ordinary_of_pull
    (moves : ∀ {l' : ℕ} {b' : Space l'} (M : Move c b'), M.RawPull Y) :
    H.Ordinary :=
  H.ordinary_iff.mpr ⟨moves,H.cuttable⟩

#print axioms cuttable
#print axioms storage
#print axioms ordinary_of_pull

end Hilbert16.CleanRoom.RawStack
