import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorModeration
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftOpenSelect
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotionDirect
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.ThicknessReference
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.CompletedComparedSection
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.MatchedSectionGeometry
import Hilbert16.CleanRoom.Tools.PhysicalCenterModerate
import Hilbert16.CleanRoom.Tools.PhysicalCenterWidth
import Hilbert16.CleanRoom.Tools.PhysicalLiftCalibration
import Hilbert16.CleanRoom.Tools.PhysicalReplayModeration
import Hilbert16.CleanRoom.Tools.PhysicalRetestedLowerLayout
import Hilbert16.CleanRoom.Tools.PhysicalSelectedBounds
import Hilbert16.CleanRoom.Tools.PhysicalSelectedCenterUnit
import Hilbert16.CleanRoom.Tools.PhysicalThicknessRequest
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.UnboundedVisible
import Hilbert16.CleanRoom.Tools.WidthPowerTransfer
import Hilbert16.CleanRoom.TrackAmbientHit
import Hilbert16.Retest.PrefixSupport
/-! # The calibrated bounded-ratio request on the completed physical charts -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Z I E W' U' Z' I' D : Endpoint source}
  {S : Segment Z I E} {V : Segment Z' I' D}

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The synchronized physical replay of a bounded-ratio center
gives a genuinely calibrated order-one thickness. The full lower
terminal bounds and all paid monomial factors pass to the actual
leading root on its new physical chart. -/
theorem bounded_request_on_physical_replay_with_receipts
    (L : Layout S 0 r) (ok : L.Regular) (j : Fin (Z.d+1))
    (nz : ¬ (E.slots (S.outputSlot j ok.1.slots)).core.tree.array.IsZero)
    (unit : E.UnitAt (S.outputSlot j ok.1.slots))
    (control : ∀ order : ℕ, ∃ D : PrefixData I, L.Controlled D
      (fun a => min 1 |Z.samples j (S.clock a)|) order none)
    (vanish : Tendsto (E.samples (S.outputSlot j ok.1.slots)) atTop (𝓝 0))
    (l : ℕ) (hl : 0 < l) (w : ℕ → ℝ)
    (t v : ℕ → ℕ) (ht : StrictMono t) (hv : StrictMono v)
    (u : ℝ) (ratio : Tendsto (fun a => w (S.index (t (v a))) /
      centerScale E (S.outputSlot j ok.1.slots) nz l (t (v a))) atTop (𝓝 u))
    (secW : SectionOf W' Z') (secU : SectionOf U' I')
    (q : Retention W' U') (starts : q.Starts id) (pass : q.Passive) (count : W'.d = U'.d)
    (insert : q.sameInsertion V.retention)
    (physical : ∀ a, W'.anchors.point a secW.transverseIndex = w (S.index (t a)))
    (hits : V.Hits) (clock : V.clock = id) (idx : V.index = v)
    (refZ : Z.SelectedFields Z' (S.index ∘ t))
    (refI : I.FieldsAt I' (S.atStart ∘ E.anchors.point ∘ t) (I.indexAt E S.earlier ∘ t))
    (refE : E.SelectedFields D (t ∘ v))
    (input : HEq V.input S.input) (map : HEq V.atStart S.atStart)
    (changes : HEq V.changes S.changes) (position : HEq V.retention.position S.retention.position)
    (oldFree : HEq V.oldFree S.oldFree)
    (names : ∀ M, Factors.named M I'.instructions = Factors.named M I.instructions)
    (calculus : Packages.FormulaPacketClosure source)
    (valid : ∀ j c, V.changes[j]? = some c → V.validChange j c) :
    ∃ (L' : Layout V 0 r) (R : LiftRequest W' U' L') (floor : ThicknessFloor (U'.d+1) I'.n U'.m U'.k),
      L'.Regular ∧ R.center = secW ∧ R.augmented = secU ∧ R.retention = q ∧ R.clock = id ∧
      R.mode = .thickness (0 : Space I'.n) (fun _ => u) floor ∧ floor.power = 1 ∧
      R.Calibrated ∧
      (∀ a, R.referenceIndex a = v a) ∧
      (∀ a, R.referenceTransverse a = centerScale E (S.outputSlot j ok.1.slots) nz l (t (v a))) ∧
      (∀ order : ℕ, ∃ powers : Powers, R.Moderate powers order) ∧
      R.width.unit = .const 1 ∧
      Tendsto (fun a => R.physicalWidth (R.referenceIndex a) / R.referenceTransverse a) atTop (𝓝 u) ∧
      HEq L'.records L.records ∧ HEq L'.exogenous L.exogenous ∧
      HEq L'.anchor (L.anchor ∘ (t ∘ v)) ∧ HEq L'.square (L.square ∘ (t ∘ v)) ∧
      HEq L'.domain (L.domain ∘ (t ∘ v)) ∧ HEq L'.output (L.output ∘ (t ∘ v)) := by
  let i := S.outputSlot j ok.1.slots
  let σ := centerScale E i nz l
  let ρ := fun a => min 1 |Z.samples j (S.clock a)|
  have hs := ht.comp hv
  have clockEq : (S.index ∘ t) ∘ V.index = S.index ∘ (t ∘ v) := by
    rw [idx]
    rfl
  obtain ⟨L',perm,records,exogenous,anchor,square,output,domain,reg⟩ :=
    L.completed_paired_replay ok calculus (t ∘ v) hs refZ refI refE hits clockEq input map changes position oldFree
  have regular := reg valid
  obtain ⟨i',nz',same,unit',sampleEq,scaleEq⟩ := refE.center_unit hs i nz unit l
  have vanish' : Tendsto (D.samples i') atTop (𝓝 0) := by
    rw [sampleEq]
    exact vanish.comp hs.tendsto_atTop
  have strict' := unit'.strict_of_vanishing nz' vanish'
  have strict := unit.strict_of_vanishing nz vanish
  let h := secU.2.2.2.1.trans V.earlier
  obtain ⟨width,pure,widthReg,widthModerate,readWidth⟩ := h.root_monomial_width i' nz' strict' l hl
  obtain ⟨R,floor,center,aug,ret,tick,read,mode,power⟩ :=
    LiftRequest.matched_thickness_request L' secW secU q starts pass count insert clock width widthReg widthModerate (fun _ => u)
  have secClock : U'.indexAt I' secU.2.2.2.1 = id :=
    (secU.2.2.2.1.actual_single secU.2.2.2.2).section_clock rfl _
  have referenceIndex (a : ℕ) : R.referenceIndex a = v a := by
    unfold LiftRequest.referenceIndex LiftRequest.centerIndex
    rw [secClock,← idx]
    unfold Segment.index
    rw [clock]
  have widthEq (a : ℕ) : R.referenceTransverse a = σ (t (v a)) := by
    rw [← R.zeroHit_width,mode,Transverse.power,power,pow_one,read]
    change width.current U' (U'.inputAt D (R.augmented.2.2.2.1.trans V.earlier) (D.anchors.point a)) = _
    rw [aug,readWidth,scaleEq]
    rfl
  have physicalRead : ∀ᶠ a in atTop, R.physicalWidth (R.referenceIndex a) = w (S.index (t (v a))) := by
    filter_upwards [R.referenceIndex_strictMono.tendsto_atTop.eventually R.starts.project_anchors] with a ha
    rw [ret,tick,referenceIndex] at ha
    have read := congrFun ha secW.transverseIndex
    have last := (q.matched_section_geometry V.retention secW secU pass insert).2.1
    have index : q.ordinary (Fin.cast secW.1.symm (Fin.last Z'.n)) =
        Fin.cast secU.1.symm (Fin.last I'.n) := Fin.ext last
    change q.project (U'.anchors.point (v a)) secW.transverseIndex = W'.anchors.point (v a) secW.transverseIndex at read
    rw [SectionOf.transverseIndex,Retention.project,Fin.append_left,index] at read
    rw [LiftRequest.physicalWidth,referenceIndex,read]
    exact physical _
  have refPos : ∀ᶠ a in atTop, 0 < R.referenceTransverse a := Eventually.of_forall fun a => by
    rw [widthEq]
    exact centerScale_pos _ _ _ _ _
  have ratio' : Tendsto (fun a => R.physicalWidth (R.referenceIndex a) / R.referenceTransverse a) atTop (𝓝 ((fun _ : Fin 1 => u) 0)) := by
    refine ratio.congr' ?_
    filter_upwards [physicalRead] with a read
    rw [read,widthEq]
  have calibrated := R.calibrated_thickness_from_reference calculus mode power refPos ratio'
  have sampleSize (a : ℕ) : S.hitScale ρ a = min 1 |E.samples i a| := by
    change min 1 |Z.samples j (S.index a)| = _
    rw [Segment.samples_hit S ok.1 j a]
  have smaller : ∀ᶠ a in atTop, 0 < R.referenceTransverse a ∧ R.referenceTransverse a ≤ 1 ∧
      0 < (S.hitScale ρ ∘ (t ∘ v)) a ∧
      R.referenceTransverse a ^ (2*l+1) ≤ (S.hitScale ρ ∘ (t ∘ v)) a := by
    filter_upwards [hs.tendsto_atTop.eventually (centerScale_controls_unit E i nz strict hl unit)] with a ha
    rw [widthEq,Function.comp_apply, sampleSize]
    exact ha
  have nameEq : HEq (Factors.named I'.m I'.instructions) (Factors.named I.m I.instructions) := by
    obtain ⟨BI,HI,rfl,_,_,_⟩ := refI
    exact heq_of_eq (names I.m)
  have pureWidth : R.width.unit = .const 1 := by rw [read]; exact pure
  refine ⟨L',R,floor,regular,center,aug,ret,tick,mode,power,calibrated,referenceIndex,widthEq,?_,
    pureWidth,ratio',records,exogenous,anchor,square,domain,output⟩
  intro order
  obtain ⟨profile,controlled⟩ := control (max order 2+1)
  have oldBounds := controlled.2.2.2.2
  have paid : S.chargesAtHits ρ := by
    intro γ member
    exact controlled.2.1.moderate_at_hit (Eventually.of_forall fun a => le_min zero_le_one (abs_nonneg _)) γ member
  have paid' := Hilbert16.CleanRoom.Segment.charges_on_paired_references (C := V) paid (t ∘ v) hs refI refE nameEq changes map
  have bounds := Layout.bounds_on_selected_maps refZ (t ∘ v) hs anchor square domain output oldBounds
  refine ⟨(profile.powers profile.shape.length).weakenWidth (2*l+1),
    R.moderate_of_terminal_power regular bounds paid' smaller⟩

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The calibrated request with its terminal moderation receipt. -/
theorem bounded_request_on_physical_replay
    (L : Layout S 0 r) (ok : L.Regular) (j : Fin (Z.d+1))
    (nz : ¬ (E.slots (S.outputSlot j ok.1.slots)).core.tree.array.IsZero)
    (unit : E.UnitAt (S.outputSlot j ok.1.slots))
    (control : ∀ order : ℕ, ∃ D : PrefixData I, L.Controlled D
      (fun a => min 1 |Z.samples j (S.clock a)|) order none)
    (vanish : Tendsto (E.samples (S.outputSlot j ok.1.slots)) atTop (𝓝 0))
    (l : ℕ) (hl : 0 < l) (w : ℕ → ℝ)
    (t v : ℕ → ℕ) (ht : StrictMono t) (hv : StrictMono v)
    (u : ℝ) (ratio : Tendsto (fun a => w (S.index (t (v a))) /
      centerScale E (S.outputSlot j ok.1.slots) nz l (t (v a))) atTop (𝓝 u))
    (secW : SectionOf W' Z') (secU : SectionOf U' I')
    (q : Retention W' U') (starts : q.Starts id) (pass : q.Passive) (count : W'.d = U'.d)
    (insert : q.sameInsertion V.retention)
    (physical : ∀ a, W'.anchors.point a secW.transverseIndex = w (S.index (t a)))
    (hits : V.Hits) (clock : V.clock = id) (idx : V.index = v)
    (refZ : Z.SelectedFields Z' (S.index ∘ t))
    (refI : I.FieldsAt I' (S.atStart ∘ E.anchors.point ∘ t) (I.indexAt E S.earlier ∘ t))
    (refE : E.SelectedFields D (t ∘ v))
    (input : HEq V.input S.input) (map : HEq V.atStart S.atStart)
    (changes : HEq V.changes S.changes) (position : HEq V.retention.position S.retention.position)
    (oldFree : HEq V.oldFree S.oldFree)
    (names : ∀ M, Factors.named M I'.instructions = Factors.named M I.instructions)
    (calculus : Packages.FormulaPacketClosure source)
    (valid : ∀ j c, V.changes[j]? = some c → V.validChange j c) :
    ∃ (L' : Layout V 0 r) (R : LiftRequest W' U' L') (floor : ThicknessFloor (U'.d+1) I'.n U'.m U'.k),
      L'.Regular ∧ R.center = secW ∧ R.augmented = secU ∧ R.retention = q ∧ R.clock = id ∧
      R.mode = .thickness (0 : Space I'.n) (fun _ => u) floor ∧ floor.power = 1 ∧
      R.Calibrated ∧
      (∀ a, R.referenceIndex a = v a) ∧
      (∀ a, R.referenceTransverse a = centerScale E (S.outputSlot j ok.1.slots) nz l (t (v a))) ∧
      ∀ order : ℕ, ∃ powers : Powers, R.Moderate powers order := by
  obtain ⟨L',R,floor,regular,center,aug,ret,tick,mode,power,calibrated,index,scale,moderate,_⟩ :=
    bounded_request_on_physical_replay_with_receipts L ok j nz unit control vanish l hl w t v ht hv u ratio
      secW secU q starts pass count insert physical hits clock idx refZ refI refE input map changes position oldFree names calculus valid
  exact ⟨L',R,floor,regular,center,aug,ret,tick,mode,power,calibrated,index,scale,moderate⟩

#print axioms bounded_request_on_physical_replay_with_receipts
#print axioms bounded_request_on_physical_replay

end Hilbert16.CleanRoom.InductionCases
