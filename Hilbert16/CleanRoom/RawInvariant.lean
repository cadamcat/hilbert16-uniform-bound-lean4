import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OldList
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RawMove
import Hilbert16.CleanRoom.RawPullback
import Hilbert16.CleanRoom.RawReady
import Hilbert16.CleanRoom.RawReadyGraph
import Hilbert16.CleanRoom.RawSolve
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StackCoherence
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # The common chart after every operation in a finite raw library -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M K l d : ℕ} {G : FlagSignature M K} {c : Space l}
  {Y : Fin (d+1) → RealPacketField Tag G l c} {B : PacketRegimeWitness (Y 0).core}
  (H : RawStack source Y B)

include H in
/-- Each prefix has a positive contextual scalar and the entire
library uses the same flag, lifts and domains. Derivatives and
expressions of negative order remain available on this chart.
Source: `04-calculus.tex:185–241,1068–1105`. -/
theorem ready : Stage.RawReady Y := by
  induction H with
  | start H => exact H.ready.raw
  | carry H idx reg ok fs formed sub strict along =>
    exact (H.rawLibrary idx reg ok fs formed).ready (H.positive 0)
  | store earlier f adm ok cut sub strict along ih => exact ih.append _ f ok cut
  | move earlier M built sub strict along ih =>
    exact ⟨built.listed _ _,built.choose_spec.2.2.1,
      built.choose_spec.1,built.choose_spec.2.1⟩
  | narrow earlier U W cut points ih => exact ih.narrow U W cut
  | select earlier sub strict ih => exact ih
  | solve earlier idx ready reg built fs formed sub strict along ih =>
    exact (built.library fs formed).ready ih.2.1

include H in
theorem result (f : PacketFormula (d+1) l M K) {Q : RealPacketField Tag G l c}
    (ok : f.interpret Y B = some Q) :
    Result (fun i => (Y i).core) B (f.value Y) Q :=
  H.ready.result B f ok

include H in
theorem identifies : ∀ᶠ p in atTop, Identifies Y p := by
  let law := H.ready.1.complex
  let order (i) := (law i).choose.coherenceOrder
  filter_upwards [eventually_ge_atTop (Finset.univ.sup order)] with p hp i
  exact ⟨(law i).choose,(law i).choose_spec,⟨coherenceAt (law i) p
    ((Finset.le_sup (f := order) (Finset.mem_univ i)).trans hp)⟩⟩

theorem coherent : ∀ᶠ p in atTop, H.Coherent p := by
  induction H with
  | start H => exact eventually_ge_atTop H.endpoint.stackOrder
  | carry H _ _ _ _ _ _ _ _ => exact eventually_ge_atTop H.endpoint.stackOrder
  | store earlier _ _ _ _ _ _ _ ih =>
    simpa only [Coherent] using ih.and earlier.identifies
  | move earlier _ _ _ _ _ ih =>
    simpa only [Coherent] using ih.and earlier.identifies
  | narrow earlier _ _ _ _ ih =>
    simpa only [Coherent] using ih.and earlier.identifies
  | select earlier _ _ ih =>
    simpa only [Coherent] using ih.and earlier.identifies
  | solve earlier _ _ _ _ _ _ _ _ _ ih =>
    simpa only [Coherent] using ih.and earlier.identifies

/-- A common coherence order for all preceding and current raw
operands is fixed before the choice of a subsequent budget.
Source: `04-calculus.tex:223–241,927–939,1068–1087`. -/
theorem common_order : ∃ p, H.Coherent p ∧ Identifies Y p :=
  (H.coherent.and H.identifies).exists

#print axioms ready
#print axioms result
#print axioms common_order

end Hilbert16.CleanRoom.RawStack
