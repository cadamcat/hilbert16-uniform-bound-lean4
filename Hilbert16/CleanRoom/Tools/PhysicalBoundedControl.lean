import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonCorrection
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FixedUnitPower
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotionDirect
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.PhysicalBoundedRequest
import Hilbert16.CleanRoom.Tools.PhysicalCenterModerate
import Hilbert16.CleanRoom.Tools.PhysicalCenterWidth
import Hilbert16.CleanRoom.Tools.PhysicalControlledReplay
import Hilbert16.CleanRoom.Tools.PhysicalLiftCalibration
import Hilbert16.CleanRoom.Tools.PhysicalReplayGeometry
import Hilbert16.CleanRoom.Tools.PhysicalReplayModeration
import Hilbert16.CleanRoom.Tools.PhysicalSelectedCenterUnit
import Hilbert16.CleanRoom.Tools.PhysicalThicknessRequest
import Hilbert16.CleanRoom.Tools.PrefixWidthTransfer
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.UnboundedVisible
import Hilbert16.CleanRoom.Tools.WidthPowerTransfer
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
/-- The full fixed lower profile on the physical width selected before
the request for comparison precision. -/
theorem bounded_request_on_physical_replay_with_control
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
    (geo : S.ReplayGeometry V) (free : HEq V.retention.free S.retention.free)
    (kept : I'.AnchorsKept D V.earlier)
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
      ∀ order : ℕ, ∃ fixed : PrefixData I',
        L'.Controlled fixed R.centerClockWidth (max order 2+1) none := by
  obtain ⟨L',R,floor,regular,center,aug,ret,tick,mode,power,calibrated,index,scale,moderate,
    pure,physicalRatio,records,exogenous,anchor,square,domain,output⟩ :=
    bounded_request_on_physical_replay_with_receipts L ok j nz unit control vanish l hl w t v ht hv u ratio
      secW secU q starts pass count insert physical hits clock idx refZ refI refE input map changes position oldFree names calculus valid
  refine ⟨L',R,floor,regular,center,aug,ret,tick,mode,power,calibrated,index,scale,moderate,pure,physicalRatio,?_⟩
  let i := S.outputSlot j ok.1.slots
  let ρ := fun a => min 1 |Z.samples j (S.clock a)|
  let baseWidth := LiftRequest.onClock (I'.indexAt D V.earlier) (S.hitScale ρ ∘ (t ∘ v))
  have htv := ht.comp hv
  have clockEq : (S.index ∘ t) ∘ V.index = S.index ∘ (t ∘ v) := by
    rw [idx]
    rfl
  have nameEq : HEq (Factors.named I'.m I'.instructions) (Factors.named I.m I.instructions) := by
    obtain ⟨BI,HI,rfl,_,_,_⟩ := refI
    exact heq_of_eq (names I.m)
  have oldWidth : V.hitScale baseWidth = S.hitScale ρ ∘ (t ∘ v) := by
    funext a
    exact LiftRequest.onClock_at _ (Endpoint.indexAt_strictMono V.earlier).injective _ a
  have newWidth : V.hitScale R.centerClockWidth = R.referenceTransverse := by
    funext a
    rw [Segment.hitScale,Function.comp_apply,R.centerClockWidth_at,LiftRequest.referenceTransverse,mode,Transverse.power,power,pow_one]
  have sampleSize (a : ℕ) : S.hitScale ρ a = min 1 |E.samples i a| := by
    change min 1 |Z.samples j (S.index a)| = _
    rw [Segment.samples_hit S ok.1 j a]
  have smaller : ∀ᶠ a in atTop, 0 < V.hitScale R.centerClockWidth a ∧ V.hitScale R.centerClockWidth a ≤ 1 ∧
      0 < V.hitScale baseWidth a ∧ V.hitScale baseWidth a ≤ 1 ∧
      V.hitScale R.centerClockWidth a ^ (2*l+1) ≤ V.hitScale baseWidth a := by
    filter_upwards [htv.tendsto_atTop.eventually (centerScale_controls_unit E i nz (unit.strict_of_vanishing nz vanish) hl unit)] with a ha
    rw [newWidth,oldWidth,scale,Function.comp_apply,sampleSize]
    exact ⟨ha.1,ha.2.1,ha.2.2.1,min_le_left _ _,ha.2.2.2⟩
  intro order
  obtain ⟨D₀,old⟩ := control (max order 2+1)
  obtain ⟨D',controlled⟩ := geo.controlled_replay calculus old regular refZ refI refE htv changes position
    free map nameEq clockEq oldWidth (smaller.mono fun _ h => ⟨h.2.2.1,h.2.2.2.1⟩)
    records exogenous anchor square domain output
  obtain ⟨h,profile,recs,exos,bounds⟩ := controlled
  exact ⟨D'.weakenWidth (2*l+1),h,profile.weakenWidth smaller,recs,exos,
    bounds.weakenWidth (smaller.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩)⟩

#print axioms bounded_request_on_physical_replay_with_control

end Hilbert16.CleanRoom.InductionCases
