import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticSource
import Hilbert16.CleanRoom.AnalyticWindows
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputLabels
import Hilbert16.CleanRoom.LaterInputs
import Hilbert16.CleanRoom.LaterWindows
import Hilbert16.CleanRoom.LetterEstimates
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.WindowFits
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.PacketCalculus.OutputEstimates
/-! # Joint input demands for all analytic transitions and independent derivatives -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d s : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : RawStack source Y B)
  {fs : Fin s → PacketFormula (d+1) N M K} {f : ComplexSpace s → ℂ}
  {U : Set (ComplexSpace s)}
  (ok : ∀ i, (H.packet (fs i)).isSome) (adm : Stage.wellFormed Y B (.analytic s f U fs))

open Hilbert16.AnalyticOperations

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
  {R R' : PacketRequest M N K c}

open Hilbert16.PacketCalculus

/-- The extra words are ambient derivatives of the independent
input functions. They do not consume additional path derivatives.
Source: `04-calculus.tex:95–109,245–285,632–652`. -/
def analyticDemand (R : PacketRequest M N K c) (r : ℕ) : PacketPlan R := by
  let W := H.analyticWindows ok adm laws R
  let I := H.inputPlan ok adm laws W.working
  have closed : SublistClosed (jetWords (N+K) r) := fun _ h _ sub =>
    mem_jetWords.mpr (sub.length_le.trans (mem_jetWords.mp h))
  exact { working := { I.working with
            derivatives := I.working.derivatives ∪ jetWords (N+K) r
            derivatives_sublist := I.working.derivatives_sublist.union closed }
          refines := W.refines.trans (I.refines.trans
            ⟨Subset.rfl,Subset.rfl,Finset.subset_union_left,fun _ h => h,
              le_rfl,fun _ => le_rfl,fun _ h => h,Subset.rfl,le_rfl,le_rfl,
              le_rfl,Subset.rfl,Subset.rfl,fun _ h => h⟩) }

theorem demand_paid (R : PacketRequest M N K c) (r : ℕ) :
    (H.inputPlan ok adm laws (H.analyticWindows ok adm laws R).working).working.Refines
      (H.analyticDemand ok adm laws R r).working :=
  ⟨Subset.rfl,Subset.rfl,Finset.subset_union_left,fun _ h => h,
    le_rfl,fun _ => le_rfl,fun _ h => h,Subset.rfl,le_rfl,le_rfl,
    le_rfl,Subset.rfl,Subset.rfl,fun _ h => h⟩

theorem demand_word (R : PacketRequest M N K c) {r : ℕ}
    (w : List (ComplexDerivativeSlot (N+K))) (size : w.length ≤ r) :
    w ∈ (H.analyticDemand ok adm laws R r).working.derivatives :=
  Finset.mem_union_right _ (mem_jetWords.mpr size)

theorem demand_refines {r r' : ℕ} (ref : R.Refines R') (le : r ≤ r') :
    (H.analyticDemand ok adm laws R r).working.Refines
      (H.analyticDemand ok adm laws R' r').working := by
  obtain ⟨l,j,d,rest⟩ := H.inputPlan_refines ok adm laws (H.window_refines ok adm laws ref)
  refine ⟨l,j,?_,rest⟩
  intro w hw
  rcases Finset.mem_union.mp hw with old | more
  · exact Finset.mem_union_left _ (d old)
  · exact H.demand_word ok adm laws R' w ((mem_jetWords.mp more).trans le)

theorem demand_later {r r' : ℕ} (later : LaterRequestExtension R R') (le : r ≤ r') :
    LaterRequestExtension (H.analyticDemand ok adm laws R r).working
      (H.analyticDemand ok adm laws R' r').working :=
  ⟨H.demand_refines ok adm laws later.1 le,later.2⟩

theorem demand_argument (i : Fin s) (r r' : ℕ)
    (fit : OrdinaryRoomFits (H.analyticSource ok adm laws) R R') :
    OrdinaryRoomFits (H.cutArgument ok adm i)
      (H.analyticDemand ok adm laws R r).working
      (H.analyticDemand ok adm laws R' r').working :=
  H.window_argument ok adm laws i fit

#print axioms analyticDemand
#print axioms demand_word
#print axioms demand_later
#print axioms demand_argument

end Hilbert16.CleanRoom.RawStack
