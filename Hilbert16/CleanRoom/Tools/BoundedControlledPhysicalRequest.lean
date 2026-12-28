import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedReferenceValidChange
import Hilbert16.CleanRoom.Tools.MatchedSectionGeometry
import Hilbert16.CleanRoom.Tools.PhysicalBoundedControl
import Hilbert16.CleanRoom.Tools.PhysicalCenterDecay
import Hilbert16.CleanRoom.Tools.PhysicalPairedAdmission
import Hilbert16.CleanRoom.Tools.PhysicalReplayGeometry
import Hilbert16.CleanRoom.Tools.PhysicalRetestedCenterReplay
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.UnboundedVisible
import Hilbert16.Retest.PrefixSupport
/-! # The bound-ratio request assembled at the original physical hits -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Z I E : Endpoint source}

private theorem no_scaling_admission_for_control {Z' I' E' : Endpoint source} {S : Segment Z I E}
    {V : Segment Z' I' E'} {x : ℕ → Space (I.n+I.k)} {t : ℕ → ℕ}
    (ref : I.FieldsAt I' x t) (changes : HEq V.changes S.changes)
    (noScaling : ∀ (index : ℕ) (c : Change I.m I.k), S.changes[index]? = some c →
      match c with | .scaling .. => False | _ => True) :
    ∀ index d l' (b : Space l') (u : Space 1) (γ : Space I'.m)
      (strict : 0 < exponentOfCoordinates I'.m γ) p positive
      (corr : Option (PacketFormula d (l'+1) I'.m I'.k)),
      V.changes[index]? = some (.scaling d b u γ strict p positive corr) →
      V.ReferenceAdmission index (.scaling d b u γ strict p positive corr) := by
  obtain ⟨B,H,rfl,_,_,_⟩ := ref
  intro index d l' b u γ strict p positive corr read
  rw [eq_of_heq changes] at read
  exact False.elim (noScaling _ _ read)

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A completed retested center without scaling changes gives the
actual bounded-ratio request at the original physical hits, once
the old relative primitive rows have been specified. The original
structural prefix is retained, and the lift can use any requested
order of terminal comparison. -/
theorem projected.bounded_request_with_control_no_scaling {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) (hp : 0 < p)
    (S : Segment Z I E) (L : Layout S 0 r) (ok : L.Regular)
    (nz : ¬ (E.slots (S.outputSlot j ok.1.slots)).core.tree.array.IsZero)
    (unit : E.UnitAt (S.outputSlot j ok.1.slots))
    (control : ∀ order : ℕ, ∃ D : PrefixData I, L.Controlled D
      (fun a => min 1 |Z.samples j (S.clock a)|) order none)
    (retest : S.retention.chronological S.clock)
    (g : Retention Z.first I.first) (u₀ : ℕ → ℕ) (primitive : g.Primitive u₀)
    (ins : S.retention.sameInsertion g)
    (rows : ∀ i, i ∉ range S.retention.node → i ∉ range I.F.freeNode →
      ∃ f : Space (I.n-Z.n) → ℝ, AnalyticAt ℝ f 0 ∧ EndRow I.first (I.n-Z.n) f i.val)
    (noScaling : ∀ (index : ℕ) (c : Change I.m I.k), S.changes[index]? = some c →
      match c with | .scaling .. => False | _ => True)
    (calculus : Packages.FormulaPacketClosure source)
    (refs : Fin r ↪ Fin (I.n+I.k)) (added : References S refs)
    (basePick : ℕ → ℕ) (hbase : StrictMono basePick) (u : ℝ)
    (ratio : Tendsto (fun a => w (S.index (basePick a)) /
      centerScale E (S.outputSlot j ok.1.slots) nz l (basePick a)) atTop (𝓝 u)) :
    Reached source fun W' => Reached source fun U' => Reached source fun Z' => Reached source fun I' =>
      Reached source fun D =>
      ∃ (C : Segment X X W') (V : Segment Z' I' D) (L' : Layout V 0 r)
        (R : LiftRequest W' U' L') (t v : ℕ → ℕ)
        (floor : ThicknessFloor (U'.d+1) I'.n U'.m U'.k),
        C.Plain ∧ C.Hits ∧ (∀ c ∈ C.changes, c.Structural) ∧ L'.Regular ∧
        StrictMono t ∧ StrictMono v ∧ (∃ extra : ℕ → ℕ, StrictMono extra ∧ t = basePick ∘ extra) ∧
        C.index = s ∘ S.index ∘ t ∧ V.index = v ∧ R.clock = id ∧
        R.mode = .thickness (0 : Space I'.n) (fun _ => u) floor ∧ floor.power = 1 ∧
        R.Calibrated ∧
        (∀ a, R.referenceIndex a = v a) ∧
        (∀ a, R.referenceTransverse a = centerScale E (S.outputSlot j ok.1.slots) nz l (t (v a))) ∧
        (∀ order : ℕ, ∃ powers : Powers, R.Moderate powers order) ∧
        R.width.unit = .const 1 ∧
        Tendsto (fun a => R.physicalWidth (R.referenceIndex a) / R.referenceTransverse a) atTop (𝓝 u) ∧
        (∀ order : ℕ, ∃ fixed : PrefixData I',
          L'.Controlled fixed R.centerClockWidth (max order 2+1) none) ∧
        I'.AnchorsKept D V.earlier ∧
        R.retention.position R.center.transverseIndex = R.augmented.transverseIndex ∧
        ∃ (Y : Endpoint source) (z : Fin Y.n) (prior : Y.Earlier W') (oldPrior : Y.Earlier Z),
          axis X i p Y z ∧
          (∀ a, Y.inputAt W' prior (W'.anchors.point a) =
            Y.anchors.point (Y.indexAt Z oldPrior (S.index (t a)))) ∧
          (∀ x ∈ W'.field.core.realDomain,
            ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
              (Y.inputAt W' prior x) = x R.center.transverseIndex) ∧
          (∀ i : Fin (Y.n+Y.k), i ≠ Fin.castAdd Y.k z →
            ∃ j : Fin (W'.n+W'.k), j ≠ R.center.transverseIndex ∧ ∀ x, Y.inputAt W' prior x i = x j) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,HW,_,_,_,_,_,_,_,_,_,HU,_,_,_,_,_,_,_,_,_,HZ,_,_,_,_,_,_,_,_,_,HI,
    _,_,_,_,_,_,_,_,_,HD,C,V,q,t,v,refs',secW,secU,Cp,Ch,Cst,qstart,qchron,Vstart,qins,Vh,ht,hv,
    chosen,Cidx,Vclock,Vindex,refZ,refI,refE,kept,input,map,changes,position,oldFree,node,free,
    refsEq,added',names,stages,physical,geo,regularGeometry⟩ :=
    h.physical_retested_replay_with_regular_geometry hp S ok.1 retest ⟨g,u₀,primitive,ins⟩ calculus refs added basePick hbase
  let W' := HW.endpoint
  let U' := HU.endpoint
  let Z' := HZ.endpoint
  let I' := HI.endpoint
  let D := HD.endpoint
  have validNew : ∀ index c, V.changes[index]? = some c → V.validChange index c := by
    apply Hilbert16.CleanRoom.Segment.valid_on_paired_references ok.1 retest g u₀ primitive ins rows ok.2.2.1
      calculus refZ refI changes node free position stages
    exact no_scaling_admission_for_control refI changes noScaling
  have samples : Tendsto (E.samples (S.outputSlot j ok.1.slots)) atTop (𝓝 0) := by
    refine (h.center_vanishes.comp ok.1.strict.tendsto_atTop).congr fun a => ?_
    exact (Segment.samples_hit S ok.1 j a).symm
  obtain ⟨extra,hq,eq⟩ := chosen
  have ratio' : Tendsto (fun a => w (S.index (t (v a))) /
      centerScale E (S.outputSlot j ok.1.slots) nz l (t (v a))) atTop (𝓝 u) := by
    rw [eq]
    exact ratio.comp (hq.comp hv).tendsto_atTop
  obtain ⟨L',R,floor,regular,center,aug,ret,tick,mode,power,calibrated,index,scale,moderate,pure,physicalRatio,controlled⟩ :=
    bounded_request_on_physical_replay_with_control L ok j nz unit control samples l h.2.2.2.1 w t v ht hv u ratio'
      secW secU q qstart.starts qchron.2.1 qstart.count qins physical Vh Vclock Vindex refZ refI refE input map changes position oldFree names geo free kept calculus validNew
  have trans : R.retention.position R.center.transverseIndex = R.augmented.transverseIndex := by
    rw [ret,center,aug]
    have last := (q.matched_section_geometry V.retention secW secU qchron.2.1 qins).2.1
    have read : q.ordinary (Fin.cast secW.1.symm (Fin.last Z'.n)) =
        Fin.cast secU.1.symm (Fin.last I'.n) := Fin.ext last
    change q.position (Fin.castAdd W'.k (Fin.cast secW.1.symm (Fin.last Z'.n))) =
        Fin.castAdd U'.k (Fin.cast secU.1.symm (Fin.last I'.n))
    rw [Retention.position,Fin.addCases_left,read]
  apply HW.endpoint.reached
  apply HU.endpoint.reached
  apply HZ.endpoint.reached
  apply HI.endpoint.reached
  apply HD.endpoint.reached
  refine ⟨C,V,L',R,t,v,floor,Cp,Ch,Cst,regular,ht,hv,⟨extra,hq,eq⟩,Cidx,Vindex,tick,mode,power,
    calibrated,index,scale,moderate,pure,physicalRatio,controlled,kept,trans,?_⟩
  rw [center]
  exact regularGeometry

#print axioms projected.bounded_request_with_control_no_scaling

end Hilbert16.CleanRoom.InductionCases
