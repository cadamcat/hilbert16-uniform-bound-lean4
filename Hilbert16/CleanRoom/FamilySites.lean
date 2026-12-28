import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.InitialEquations
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OpeningProfiles
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedSites
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.WidthTuples
/-! # The common analytic tuples of all thickness lifts

The first two entries use the prescribed width and the
permutation. After them, the old tuples are read in the last
ordinary inputs, together with the common reciprocal tuple
and the enlarged coordinate tuples for promotions.
Source: `05-elimination.tex:264–281,295–317,403–435,474–493,660–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {fixed : PrefixData J}

def thicknessArguments (w : StageWidth I) (u : ℝ) (fixed : PrefixData J) :
    ℕ → List AnalyticProfile
  | 0 => I.argumentList w.unit
  | 1 => []
  | a + 2 => replayArguments u fixed a

theorem orderedThrough.all_sites (calculus : Packages.FormulaPacketClosure source)
    (history : R.orderedThrough V C.changes.length) (thick : R.mode.fresh = 1)
    (valid : ∀ i c, V.changes[i]? = some c → V.validChange i c)
    (paired : ∀ a, AnalyticSite.signatures (V.sites (V.shape.length - C.shape.length + a))
      (replayArguments R.mode.baseValue fixed a)) :
    ∀ a, AnalyticSite.signatures (V.sites a)
      (thicknessArguments R.width R.mode.baseValue fixed a) := by
  obtain ⟨first, next⟩ := history.initial_sites calculus thick
  have count := (history.initial_equations thick valid).2.2
  rintro (_ | _ | a)
  · exact first
  · exact next
  · have tail := paired a
    rw [count, Nat.add_comm 2 a] at tail
    exact tail

#print axioms orderedThrough.all_sites

end Hilbert16.CleanRoom.LiftRequest
