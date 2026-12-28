import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchoredMap
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.MapProperties
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Through
/-! # Exact elimination at the initial scalar -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

theorem Reached.elim {p : Endpoint source → Prop} {goal : Prop}
    (h : Reached source p) (finish : ∀ E, p E → goal) : goal := by
  obtain ⟨_, _, _, _, _, _, _, _, _, H, hH⟩ := h
  exact finish H.endpoint hH

/-- The selected last chart is the end of one finite construction
from the actual prepared scalar.
Source: `05-elimination.tex:623–626,687–690,1098–1125`. -/
def ExactAtRoot (source : RootCertificate P A) : Prop :=
  Reached source.prepared fun E =>
    E.history.Through ∧ E.n ≤ n ∧ E.field.core.tree.array.IsZero

/-- The exact branch is applied at slot zero of the starting chart.
No new independent variables are needed at that starting step.
Source: `05-elimination.tex:618–626,687–690`. -/
theorem exact_at_root (source : RootCertificate P A) (pos : P.Positive)
    (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (zero : ∀ a, P.value (A.point a) = 0)
    (assertion : Packages.EliminationRecursion source) : ExactAtRoot source := by
  let X := (StageHistory.start (Origin.initial (source := source.prepared) pos record)).endpoint
  have hits : X.history.Through := StageHistory.through_start source.prepared pos record
  have hzero : ∀ a, X.samples 0 a = 0 := zero
  have out := (assertion n X rfl 0).1 hzero
  apply Reached.elim out
  intro I hI
  apply Reached.elim hI
  intro E hE
  obtain ⟨C, hC, _, dim, vanished, through, _⟩ := hE
  have slot : C.outputSlot 0 hC.slots = 0 := by
    apply Fin.ext
    change (C.retention.slot 0).val = 0
    exact congrArg Fin.val C.retention.zero
  rw [slot] at vanished
  apply E.reached
  exact ⟨through hits, dim, vanished⟩

/-- The starting preparation affects neither its actual values nor
any of the chart inputs, scales and anchors. Source:
`04-calculus.tex:34–39`, `05-elimination.tex:1098–1125`. -/
def Endpoint.mapToRoot (source : RootCertificate P A) (E : Endpoint source.prepared)
    (hits : E.history.Through) : AnchoredPacketMap P A E.field where
  map := E.history.input
  analytic := E.history.analytic
  admissible x hx := (E.history.evaluation x hx).1
  actual_pullback x hx := (E.history.evaluation x hx).2
  oldNode := E.history.oldNode
  oldFree := E.history.oldFree.toEmbedding
  free_node := E.history.free_node
  free_input x _ := E.history.free_input x
  current_scale := E.history.chain.scales
  anchors := E.anchors
  subsequence := E.history.index
  strictMono := E.history.strict
  exact_hit := hits

#print axioms exact_at_root
#print axioms Endpoint.mapToRoot

end Hilbert16.CleanRoom
