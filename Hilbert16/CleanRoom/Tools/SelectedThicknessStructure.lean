import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CorrespondingSites
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EquationRange
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FinalCharges
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontGerms
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionMatch
import Hilbert16.CleanRoom.InteriorPowers
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.MatchedRows
import Hilbert16.CleanRoom.MatchedSublist
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixInterval
import Hilbert16.CleanRoom.PrefixProfiles
import Hilbert16.CleanRoom.ReciprocalGrowth
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedSites
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.InstructionMatch
import Hilbert16.CleanRoom.Tools.Sel.InteriorPowers
import Hilbert16.CleanRoom.Tools.Sel.MatchedRows
import Hilbert16.CleanRoom.Tools.Sel.MatchesThrough
import Hilbert16.CleanRoom.Tools.Sel.PrefixTests
import Hilbert16.CleanRoom.Tools.Sel.Relative
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The structural profile of the selected thickness correction

The ordered equations and analytic argument tuples come from the actual
chronological replay on the selected slice. The fully frozen monomial
bounds are restrictions of those on the selected slice.
Source: 05-elimination.tex:319–332,439–493,649–673.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw order accuracy offset kF : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E O Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {W : Segment X I Z} {slot : ℕ → ℕ} {fr : Fin kF → Fin X.k}
  {hk : I.k = O.k} [X.CoversRoot fr]

/-- Every equation and analytic site of the structural profile is supplied
by the same selected replay used for the input comparisons. -/
theorem finalSelection.structure_on_slice (selection : R.finalSelection V W E R.ambientReferenceTransverse pw)
    (init : I.Earlier O) (tail : E.Earlier Z)
    (stable : O.StableThrough Z (fun j => Fin.cast hk (W.retention.free (fr j)))
      (W.hitScale R.ambientReferenceTransverse) pw)
    (matched : R.matchesThroughSel fr V O slot pw order accuracy offset C.changes.length)
    (tests : R.testsThroughSel fr V O pw order accuracy offset C.changes.length)
    (thick : R.mode.fresh = 1) :
    (∀ a, W.equations (W.shape.length - C.shape.length + a) =
      (C.equations a).map (GermTuple.front R.mode.baseValue)) ∧
    ∀ a, AnalyticSite.corresponds R.mode.baseValue (J.replayProfiles R.mode.baseValue C.shape a)
      (C.sites a) (W.sites (W.shape.length - C.shape.length + a)) := by
  obtain ⟨sub, same⟩ := selection.shape
  have through (U : Endpoint source) (start : O.Earlier U) (last : U.Earlier E) :
      R.continuationSel fr W U pw := ⟨⟨_,selection.2.1⟩,last.trans tail,O,hk,init,start,stable⟩
  have size := matched.1
  rw [C.structuralIndex_last] at size
  constructor
  · intro a
    have count := (congrArg List.length same).trans size
    rw [count, Nat.add_sub_cancel]
    apply Segment.equations_after count
    intro i hi c hc active
    obtain ⟨j, _, eq, _, _, _, _, comp, _⟩ := tests W tail sub through i hi c hc active
    rw [← eq]
    exact comp thick active
  · intro a
    have result := (matched.2 W tail sub through slot (fun _ _ => rfl) a).2 thick
    rw [Position.active_sites, C.prefixInterval_full, C.prefixProfiles_last] at result
    rw [same, size, Nat.add_sub_cancel, selection.sites]
    exact result

/-- The selected width bounds also hold on the whole retained freeze. -/
theorem interiorPowersSel.full_freeze {h : I.Earlier E} {dim : I.k = E.k}
    (powers : R.interiorPowersSel fr h dim pw) : R.interiorPowers h dim pw := by
  refine ⟨powers.1, ?_⟩
  intro same ν B moderate lower
  obtain ⟨c,hc,ev⟩ := powers.2 same ν B moderate lower
  exact ⟨c,hc,ev.mono fun a ha x hx => ha x ⟨hx.1, fun j => hx.2 (fr j)⟩⟩

#print axioms finalSelection.structure_on_slice
#print axioms interiorPowersSel.full_freeze

end Hilbert16.CleanRoom.LiftRequest
