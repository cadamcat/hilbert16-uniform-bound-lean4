import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AllChanges
import Hilbert16.CleanRoom.AssignedAt
import Hilbert16.CleanRoom.AssignedPrefix
import Hilbert16.CleanRoom.AssignedReadings
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.CenterOrders
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonCharge
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonInterior
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.FixedUnitPower
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedEstimates
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionEquationRead
import Hilbert16.CleanRoom.Tools.PromotionOrdinaryReceipt
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.Retest.PrefixSupport
/-! # The corrected promotion and its full ordinary comparison

The common charge bound is fixed before the replay precision. The
backwards Taylor budget also pays the ordinary comparison of the
selected lower member. The corrected layout and the earlier
ordinary tests come from this same actual lifted calculation.
Source: `05-elimination.tex:439–493,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k r order accuracy precision member : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C 1 r}
  (R : LiftRequest X I L) {old : Powers}

set_option maxHeartbeats 3200000 in
/-- The actual one-residual promotion can meet the prescribed
record correction and any independently requested ordinary precision. -/
theorem corrected_promotion_ordinary_full (calculus : Packages.FormulaPacketClosure source)
    (promoted : R.mode.promoted = 1) (moderate : R.Moderate old order)
    (schur : R.SchurAt old (max order 2+1) member) (threshold : promotionThreshold old order ≤ member)
    (calibrated : R.Calibrated) (calibratedAt : R.CalibratedAt (promotionThreshold old order + accuracy)) :
    Reached source fun Z =>
      ∃ (W : Segment X I Z) (M : Layout W 0 (r+1)) (profile : PrefixData I),
        R.keeps M ∧ R.Corrected M R.ambientReferenceTransverse old (profile.powers profile.shape.length) accuracy ∧
        PrefixInvariant W profile R.ambientReferenceTransverse order ∧
        M.Bounds (W.hitScale R.ambientReferenceTransverse) order (profile.powers profile.shape.length) none ∧
        W.StoredStart ∧ W.ReadsRoom ∧ LiftRequest.moderateOutput W R.ambientReferenceTransverse ∧
        ∃ (E : Endpoint source) (V : Segment X I E) (O : Endpoint source) (tail : E.Earlier Z)
          (time : ℕ → ℕ) (p : CommonInputs D E R.mode.fresh) (proj : CommonInputs J I 1),
          R.finalSelection V W O R.ambientReferenceTransverse (liftRadius old) ∧ E.SameCalculatedFields Z ∧
          V.InitialReadings ∧ V.retention = R.retention ∧ V.clock = R.clock ∧
          R.openingEquation V.earlier time ∧ p.retains ∧ (∀ i, (proj.ordinary i).val = i.val) ∧
          R.ordinaryInputs V.earlier C.earlier p proj precision ∧
          Tracks D.anchors.point D.b (p.project ∘ E.anchors.point) time ∧
          (∀ᶠ i in atTop, p.project (E.anchors.point i) = D.anchors.point (time i)) ∧
          (∀ᶠ i in atTop, p.project (E.anchors.point i) ∈ D.field.core.realDomain) ∧
          ∃ τ : Fin (D.d+1) → Fin (E.d+1),
            ∀ i, R.OrdinaryComparison p precision (D.slots i).value (E.slots (τ i)).value := by
  obtain ⟨B,low⟩ := moderate.common_charge (R.reference_scale calculus).1
  let pw := liftRadius old
  let budget := max (liftBudget old order accuracy) (readingBudget pw (B+B) (precision+1))
  have room : 1 ≤ pw := (Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_right _ _)
  have done := assignedPrefix.through_all (pw := pw) calculus moderate low (le_max_left _ _) room
    (t := C.changes.length) le_rfl accuracy budget
  have unit : ∀ δ ∈ (R.width.unit.exposed I.instructions).exponents, R.admissibleOrder δ := by
    intro δ mem neg
    have paid := R.unit_moderate δ mem neg
    have bound := (R.center_charge_of_start calculus paid).neg
    rwa [neg_neg] at bound
  have all := assignedPrefix.corrected_ordinary calculus moderate unit done (le_max_left _ _) member
    (Or.inr ⟨threshold,schur⟩)
  apply Reached.elim all
  intro Z hZ
  apply Z.reached
  obtain ⟨W,e',r',M,profile,keeps,compare,moderate',invariant,bounds,correction,stored,liftRoom,E,V,O,tail,time,slot,p,proj,depth,selection,same,values,reads,retain,clock⟩ := hZ
  obtain ⟨sel,counts⟩ := keeps
  have exo := counts.1
  have records := counts.2.1
  rw [promoted] at exo records
  have zero : e' = 0 := by omega
  subst e'
  subst r'
  obtain ⟨inputs,τ,_,read⟩ := values.ordinary_values (V := V) calculus (le_max_right _ _ : readingBudget pw (B+B) (precision+1) ≤ budget)
  have exactInputs : ∀ᶠ i in atTop, p.project (E.anchors.point i) = D.anchors.point (time i) := by
    filter_upwards [values.row.2.2.2.2.1] with i hi
    exact hi.trans (congrFun (D.inputAt_self (Or.inl rfl : D.Earlier D)) (D.anchors.point (time i)))
  have track : Tracks D.anchors.point D.b (p.project ∘ E.anchors.point) time :=
    (Tracks.self values.row.1.tendsto_atTop D.anchors.ordinary_converges).congr exactInputs
  have inside : ∀ᶠ i in atTop, p.project (E.anchors.point i) ∈ D.field.core.realDomain :=
    exactInputs.mono fun i hi => by rw [hi]; exact D.anchors.admissible (time i)
  exact ⟨W,M,profile,⟨sel,counts⟩,(correction calibrated).2 accuracy le_rfl calibratedAt,invariant,bounds,stored,liftRoom,moderate',
    E,V,O,tail,time,p,proj,selection,same,reads,retain,clock,values.equation,values.row.2.2.1,values.row.2.2.2.1,inputs,track,exactInputs,inside,τ,read⟩

set_option maxHeartbeats 3200000 in
/-- The actual one-residual promotion can meet the prescribed
record correction and any independently requested ordinary precision. -/
theorem corrected_promotion_ordinary (calculus : Packages.FormulaPacketClosure source)
    (promoted : R.mode.promoted = 1) (moderate : R.Moderate old order)
    (schur : R.SchurAt old (max order 2+1) member) (threshold : promotionThreshold old order ≤ member)
    (calibrated : R.Calibrated) (calibratedAt : R.CalibratedAt (promotionThreshold old order + accuracy)) :
    Reached source fun Z =>
      ∃ (W : Segment X I Z) (M : Layout W 0 (r+1)) (profile : PrefixData I),
        R.keeps M ∧ R.Corrected M R.ambientReferenceTransverse old (profile.powers profile.shape.length) accuracy ∧
        PrefixInvariant W profile R.ambientReferenceTransverse order ∧
        M.Bounds (W.hitScale R.ambientReferenceTransverse) order (profile.powers profile.shape.length) none ∧
        W.StoredStart ∧ ∃ (E : Endpoint source) (V : Segment X I E) (O : Endpoint source) (tail : E.Earlier Z)
          (time : ℕ → ℕ) (p : CommonInputs D E R.mode.fresh) (proj : CommonInputs J I 1),
          R.finalSelection V W O R.ambientReferenceTransverse (liftRadius old) ∧ E.SameCalculatedFields Z ∧
          V.InitialReadings ∧ V.retention = R.retention ∧ V.clock = R.clock ∧
          R.openingEquation V.earlier time ∧ p.retains ∧ (∀ i, (proj.ordinary i).val = i.val) ∧
          R.ordinaryInputs V.earlier C.earlier p proj precision ∧
          ∃ τ : Fin (D.d+1) → Fin (E.d+1),
            ∀ i, R.OrdinaryComparison p precision (D.slots i).value (E.slots (τ i)).value := by
  apply Reached.elim (R.corrected_promotion_ordinary_full (precision := precision) calculus promoted moderate schur threshold calibrated calibratedAt)
  intro Z hZ
  apply Z.reached
  obtain ⟨W,M,profile,keeps,correction,invariant,bounds,stored,_,_,E,V,O,tail,time,p,proj,selection,same,reads,retain,clock,equation,retains,lower,inputs,_,_,_,τ,read⟩ := hZ
  exact ⟨W,M,profile,keeps,correction,invariant,bounds,stored,E,V,O,tail,time,p,proj,selection,same,reads,retain,clock,equation,retains,lower,inputs,τ,read⟩

#print axioms corrected_promotion_ordinary_full
#print axioms corrected_promotion_ordinary

end Hilbert16.CleanRoom.LiftRequest
