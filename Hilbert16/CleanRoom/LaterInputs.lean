import Hilbert16.AnalyticOperations.SourceDomains.Lists
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticAdmission
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticRequests
import Hilbert16.CleanRoom.AnalyticSource
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputLabels
import Hilbert16.CleanRoom.NewInputs
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TerminalRefinement
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
/-! # Preservation of the earlier analytic input requests -/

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

theorem inputPlan_refines (ref : R.Refines R') :
    (H.inputPlan ok adm laws R).working.Refines (H.inputPlan ok adm laws R').working := by
  obtain ⟨hl,hj,hd,hu,rest⟩ := ref
  refine ⟨?_,hj,hd,?_,rest⟩
  · intro x hx
    obtain ⟨y,hy,pay⟩ := (H.inputPlan_label ok adm laws x).mp hx
    exact (H.inputPlan_label ok adm laws x).mpr ⟨y,hl hy,pay⟩
  · intro u h
    obtain ⟨v,hv,pay⟩ := (H.inputPlan_use ok adm laws u).mp h
    exact (H.inputPlan_use ok adm laws u).mpr ⟨v,hu _ hv,pay⟩

theorem inputPlan_growth (grow : R.GrowthExtension R') :
    (H.inputPlan ok adm laws R).working.GrowthExtension
      (H.inputPlan ok adm laws R').working :=
  ⟨H.inputPlan_refines ok adm laws grow.refines,grow.retainedJoins,grow.derivatives,
    grow.maximumJoinEpsilon,grow.normalizations,grow.jetOrder,grow.taylorOrder,grow.backstep,
    grow.angularBufferPowers,grow.safeIntervalLength,grow.collarWindowConstant⟩

theorem inputPlan_later (later : LaterRequestExtension R R') :
    LaterRequestExtension (H.inputPlan ok adm laws R).working
      (H.inputPlan ok adm laws R').working :=
  ⟨H.inputPlan_refines ok adm laws later.1,later.2⟩

/-- The enlarged request still fits every terminal argument.
Old domains are retained, and new uses are paid for by their
own entry in the list of ordinary domains.
Source: `03-separation.tex:91–112,1146–1162`, `04-calculus.tex:95–134`. -/
theorem fitsTerminal_later (fit : H.fitsTerminal ok adm R) (ref : R.Refines R')
    (ext : OrdinaryRoomFits (H.analyticSource ok adm laws) R R') :
    H.fitsTerminal ok adm R' := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,smaller,_⟩ := ref
  intro u hu main
  by_cases seen : u ∈ R.domainUses
  · exact smaller.trans (fit u seen main)
  have pay : H.terminalRoom ok adm (u.sign,u.label) ∈ H.analyticUses ok adm laws u := by
    unfold analyticUses
    rw [ite_eq_left main]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  exact (smaller.trans subset_closure).trans (ext.2.2 _ (.inr (.inr ⟨u,hu,seen,pay⟩)))

#print axioms inputPlan_refines
#print axioms inputPlan_growth
#print axioms inputPlan_later
#print axioms fitsTerminal_later

end Hilbert16.CleanRoom.RawStack
