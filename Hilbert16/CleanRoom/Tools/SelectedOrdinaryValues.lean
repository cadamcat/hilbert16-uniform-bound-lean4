import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AssignedReadings
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.OrdinaryJetsValue
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.AssignedReadings
import Hilbert16.CleanRoom.Tools.Sel.AssignedSlots
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Tools.ThicknessOrdinaryReadings
import Hilbert16.CleanRoom.TrackedRegime
/-! # Ordinary readings of the assigned history on a selected slice

The scalar comparisons at ordinary variations come from the same
chronological assignment as the comparisons on its selected free slice.
Source: 05-elimination.tex:264–281,319–332,439–493.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k e r accuracy budget B pw depth kF : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source} {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {time slot : ℕ → ℕ} {p : CommonInputs D E R.mode.fresh} {proj : CommonInputs J I 1}
  {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

/-- The actual final assignment gives both the ordinary input error
and the ordinary scalar error of every stored lower field, including
those supplied by the reverse Taylor stores at the opening. -/
theorem assignedAtSel.ordinary_values (calculus : Packages.FormulaPacketClosure source)
    (values : R.assignedAtSel fr V.earlier V.sameFree C.earlier (.inl rfl : D.Earlier D) p proj time slot pw B budget depth)
    (fit : readingBudget pw B (accuracy+1) ≤ budget) :
    R.ordinaryInputs V.earlier C.earlier p proj accuracy ∧
    ∃ τ : Fin (D.d+1) → Fin (E.d+1), (∀ i, (τ i).val = slot i.val) ∧
      ∀ i, R.OrdinaryComparison p accuracy (D.slots i).value (E.slots (τ i)).value := by
  have enough := (readingBudget.ge _ _ _).trans fit
  refine ⟨ordinaryInputJets.inputs calculus values.equation (values.ordinary 0 (accuracy+1) (by omega)),?_⟩
  obtain ⟨τ,index,read⟩ := values.readings calculus fit
  obtain ⟨_,_,_,_,_,room,s,track⟩ := values.row.test_inputs values.power
  have inside : ∀ᶠ i in atTop, p.project (E.anchors.point i) ∈ D.field.core.realDomain := by
    have hit := values.row.2.2.2.2.1
    filter_upwards [hit] with i hi
    rw [hi]
    exact Endpoint.Earlier.inside (Or.inl rfl : D.Earlier D) _ (D.anchors.admissible _)
  refine ⟨τ,index,fun i => ?_⟩
  exact ordinaryJets.values calculus values.equation track inside (read i 0 (accuracy+1) (by omega)).2


/-- The selected correction and the ordinary field readings use the same
preceding assignment and the same exact opening equation. -/
theorem assignedAtSel.thickness_ordinary_readings {Z O : Endpoint source} {W : Segment X I Z}
    (values : R.assignedAtSel fr V.earlier V.sameFree C.earlier (.inl rfl : D.Earlier D) p proj time slot pw B budget depth)
    (tail : E.Earlier Z) (selected : R.finalSelection V W O R.ambientReferenceTransverse pw)
    (retain : V.retention = R.retention) (reads : V.InitialReadings)
    (calculus : Packages.FormulaPacketClosure source) (fit : readingBudget pw B (accuracy+1) ≤ budget) :
    R.ThicknessOrdinaryReadings W pw accuracy := by
  obtain ⟨ordinary, τ, _, read⟩ := values.ordinary_values (V := V) calculus fit
  have tests := values.row.test_inputs values.power
  obtain ⟨s, track⟩ := tests.2.2.2.2.2.2
  exact ⟨E,O,V,tail,time,s,p,proj,selected,selected.sameCalculatedFields tail,retain,reads,values.equation,
    values.row.2.2.1,values.row.2.2.2.1,ordinary,track,tests.admitted,τ,read⟩

#print axioms assignedAtSel.thickness_ordinary_readings

#print axioms assignedAtSel.ordinary_values

end Hilbert16.CleanRoom.LiftRequest
