import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AllChanges
import Hilbert16.CleanRoom.AssignedAt
import Hilbert16.CleanRoom.AssignedPrefix
import Hilbert16.CleanRoom.AssignedReadings
import Hilbert16.CleanRoom.AssignedSlots
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.CenterOrders
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonInterior
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.GeneratedCharges
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedEstimates
import Hilbert16.CleanRoom.LiftedProfile
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.MatchesThrough
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.OrdinaryJetsValue
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.PairedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixTests
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.SelectionFree
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.TrackedRegime
/-! # The ordinary comparisons before the final anchor correction

At each ordinary variation the estimates use the width at that
variation. Retain the completed assignment as well as the actual
corrected result, so a uniform bound proved on the preceding ordinary
room can be used after the anchors have been corrected. Source:
`05-elimination.tex:264–281,319–332,439–493,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k e r order accuracy budget B pw depth : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E O : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {V : Segment X I E} {time slot : ℕ → ℕ} {p : CommonInputs D E R.mode.fresh}
  {proj : CommonInputs J I 1} {old : Powers}

/-- The actual final assignment gives both the ordinary input error
and the ordinary scalar error of every stored lower field, including
those supplied by the reverse Taylor stores at the opening. -/
theorem assignedAt.ordinary_values (calculus : Packages.FormulaPacketClosure source)
    (values : R.assignedAt V.earlier V.sameFree C.earlier (.inl rfl : D.Earlier D) p proj time slot pw B budget depth)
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

set_option maxHeartbeats 3200000 in
/-- The actual corrected lift still provides the assigned ordinary
comparison on its preceding chart. Both are from the same lifted
calculation, and the final two steps retain the very same fields. -/
theorem assignedPrefix.corrected_ordinary (calculus : Packages.FormulaPacketClosure source)
    (moderate : R.Moderate old order)
    (unit : ∀ δ ∈ (R.width.unit.exposed I.instructions).exponents, R.admissibleOrder δ)
    (done : R.assignedPrefix (liftRadius old) B order accuracy C.changes.length budget)
    (paid : liftBudget old order accuracy ≤ budget) (member : ℕ)
    (active : R.mode.fresh = 1 ∨ (promotionThreshold old order ≤ member ∧ R.SchurAt old (max order 2 + 1) member)) :
    Reached source fun Z =>
      ∃ (W : Segment X I Z) (e' r' : ℕ) (M : Layout W e' r') (profile : PrefixData I),
        R.keeps M ∧ R.Comparisons W R.ambientReferenceTransverse (fun _ => liftRadius old)
          (fun _ => liftRadius old) order accuracy ∧
        moderateOutput W R.ambientReferenceTransverse ∧
        PrefixInvariant W profile R.ambientReferenceTransverse order ∧
        M.Bounds (W.hitScale R.ambientReferenceTransverse) order (profile.powers profile.shape.length) none ∧
        R.correction M R.ambientReferenceTransverse old (profile.powers profile.shape.length)
          (promotionThreshold old order) accuracy ∧ W.StoredStart ∧ W.ReadsRoom ∧
        ∃ (E : Endpoint source) (V : Segment X I E) (O : Endpoint source) (tail : E.Earlier Z)
          (time slot : ℕ → ℕ) (p : CommonInputs D E R.mode.fresh) (proj : CommonInputs J I 1) (depth : ℕ),
          R.finalSelection V W O R.ambientReferenceTransverse (liftRadius old) ∧ E.SameCalculatedFields Z ∧
          R.assignedAt V.earlier V.sameFree C.earlier (.inl rfl : D.Earlier D) p proj time slot
            (liftRadius old) B budget depth ∧ V.InitialReadings ∧
          V.retention = R.retention ∧ V.clock = R.clock := by
  obtain ⟨_, _, _, _, _, _, _, _, _, H, V, O, dim, time, slot, offset, depth,
    lift, matched, tests, current⟩ := done
  rw [C.stage_last] at current
  obtain ⟨_, _, p, proj, values⟩ := current
  have ordered := lift.2.2.2.1
  have row := values.row.boundary (V := V) ordered.1 ordered.2.1
  obtain ⟨T', m', k', n', d', F', b', Y', B', H', W, e', r', M, tail, kept, selection, compare,
    tubes, valid, stored, lower, estimate⟩ := lifted_estimates calculus moderate lift row paid member
  have start := lift.2.2.2.2.2.2.1
  have fixed := selection.original_free moderate.1.1 start tail row
  have charges := selection.moderate_output calculus moderate unit start tail values.inside values.generated
  obtain ⟨bounds, corrected⟩ := estimate active
  obtain ⟨profile, ok, powers⟩ := kept.profile calculus compare.1 stored valid fixed charges bounds
  rw [← powers] at bounds corrected
  have liftRoom : V.ReadsRoom := lift.2.2.2.2.2.2.2.2.2.1
  exact ⟨T',m',k',n',d',F',b',Y',B',H',W,e',r',M,profile,kept,compare,charges,ok,bounds,corrected,
    stored,liftRoom.later tail (selection.2.1.1.trans ordered.1.symm) (Segment.uncut_of_final selection.1),
    _,V,O,tail,time,slot,p,proj,depth,selection,selection.sameCalculatedFields tail,values,
    lift.1,ordered.1,ordered.2.1⟩

#print axioms assignedAt.ordinary_values
#print axioms assignedPrefix.corrected_ordinary

end Hilbert16.CleanRoom.LiftRequest
