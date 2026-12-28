import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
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
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedCopyAdmission
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedResponseCopy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedLayoutAssembly
import Hilbert16.CleanRoom.Tools.CompletedReferenceValidChange
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.CopiedStartRoom
import Hilbert16.CleanRoom.Tools.MatchedSectionGeometry
import Hilbert16.CleanRoom.Tools.PhysicalBoundedControl
import Hilbert16.CleanRoom.Tools.PhysicalReplayGeometry
import Hilbert16.CleanRoom.Tools.PromotionFinalRoom
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
import Hilbert16.CleanRoom.Tools.ScalingRegroupControl
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.UnboundedVisible
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The bounded-ratio request on the copy of a closed response

A response on a closed start, seen from the section of the parent and with its
scalings read as thicknesses, is copied onto the matched section. The copy keeps
every admission, given that the free residual partials of the response vanish
along the regimes of its stages; and it carries the calibrated bounded-ratio
request at the selected physical hits.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:100–131,233–269,383–401,750–803`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- The free residual partials of a calculation on a closed start vanish along the
regimes of its stages: an added dependent node of the first chart has a background
which does not depend on the fresh free inputs, and the retained nodes are read
through the regime of the start. Source: `05-elimination.tex:100–131,233–269,295–332`. -/
def ClosedResidualsFixed (source : RootCertificate P A) : Prop :=
  ∀ {X I E : Endpoint source} (B : Segment X I E), B.retention.Closed B.clock → B.retention.NoQuietStores →
    (∀ j c, B.changes[j]? = some c → B.validChange j c) → B.FreeResidualsFixed

variable {source : RootCertificate P A}

namespace Endpoint

/-- The center scale of a selected product cut is read along its selection. -/
theorem selectedCut_centerScale (E : Endpoint source) {s : ℕ → ℕ} (hs : StrictMono s) {U : Set (Space E.n)}
    {V : Set (Space E.k)} (cut : Stage.cuttable E.slots U V) (points : ∀ a, E.anchors.point (s a) ∈ productSet U V)
    (i : Fin (E.d+1)) (nz : ¬ (E.slots i).core.tree.array.IsZero) (l : ℕ) :
    InductionCases.centerScale (E.selectedCut hs cut points).endpoint i nz l =
      InductionCases.centerScale E i nz l ∘ s := by
  let Z := (E.selectedCut hs cut points).endpoint
  have nz' : ¬ (Z.slots i).core.tree.array.IsZero := nz
  let ν := Z.firstExponent i nz'
  let μ := E.firstExponent i nz
  have firstNew : FirstPairedExponent (Z.slots i).core ν := (first_paired_exponent _ nz').choose_spec
  have firstOld : FirstPairedExponent (Z.slots i).core μ := (first_paired_exponent (E.slots i).core nz).choose_spec
  have same : ν = μ := by
    apply le_antisymm
    · by_contra! h
      obtain ⟨s,nonzero⟩ := firstOld.1
      exact nonzero (firstNew.2 s _ (lt_of_not_ge h))
    · by_contra! h
      obtain ⟨s,nonzero⟩ := firstNew.1
      exact nonzero (firstOld.2 s _ (lt_of_not_ge h))
  have maps := E.readingSegment_maps hs cut points
  have anchor (a : ℕ) : Z.anchors.point a = E.anchors.point (s a) := by
    have h := (E.readingSegment_hits hs cut points).exact_hit a
    have inp : (E.readingSegment hs cut points).input = id := by
      rw [(E.readingSegment_plain hs cut points).input, maps.1]
    have idx : (E.readingSegment hs cut points).index = s := by
      change id ∘ E.indexAt Z (E.readingSegment hs cut points).earlier = s
      rw [maps.2]
      rfl
    rw [inp, idx] at h
    exact h
  have scaleEq (a : ℕ) : Z.field.scale (Z.anchors.point a) = E.field.scale (Z.anchors.point a) := by
    obtain ⟨hm, read⟩ := (E.readingSegment hs cut points).earlier.current
    funext i
    have r := read _ (Z.anchors.admissible a) i
    rw [show E.inputAt Z (E.readingSegment hs cut points).earlier = id from maps.1] at r
    exact r.symm
  funext a
  unfold InductionCases.centerScale Endpoint.leadingSize
  simp only [Function.comp_apply]
  congr 1
  change Z.field.monomial ν (Z.anchors.point a) = E.field.monomial μ (E.anchors.point (s a))
  unfold RealPacketField.monomial
  rw [scaleEq a, anchor a, same]
  rfl

end Endpoint

namespace InductionCases

private theorem no_scaling_admission {X X' I I' E E' : Endpoint source} {S : Segment X I E}
    {V : Segment X' I' E'} {x : ℕ → Space (I.n+I.k)} {t : ℕ → ℕ}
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

variable {W J Z I E : Endpoint source}

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The calibrated bounded-ratio request on the copy of the response seen from
the section of the parent, with its scalings read as thicknesses.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:100–131,233–269,383–401,750–803`. -/
theorem closed_copy_request (calculus : Packages.FormulaPacketClosure source)
    (fixed : ClosedResidualsFixed source)
    (S : Segment Z I E) (hits : S.Hits) (closed : S.retention.Closed S.clock) (quiet : S.retention.NoQuietStores)
    (sect : SectionOf W J) (pick : J.Earlier Z) (tail : List Instruction)
    (steps : Z.instructions = J.instructions ++ tail) (only : ∀ i ∈ tail, i = .select)
    (x : ℕ → Space (W.n+W.k)) (w : ℕ → ℝ) (small : Tendsto w atTop (𝓝 0))
    (track : Tracks W.anchors.point W.b x (W.indexAt Z (sect.2.2.2.1.trans pick)))
    (physical : ∀ i, x i (Fin.castAdd W.k (Fin.cast sect.1.symm (Fin.last J.n))) = w i)
    (unchanged : ∀ i l, l ≠ Fin.castAdd W.k (Fin.cast sect.1.symm (Fin.last J.n)) →
      x i l = W.inputAt Z (sect.2.2.2.1.trans pick) (Z.anchors.point i) l)
    (admitted : ∀ᶠ i in atTop, x i ∈ W.field.core.realDomain)
    {test : ℕ → Prop} (condition : ∀ᶠ i in atTop, test i)
    (basePick : ℕ → ℕ) (hbase : StrictMono basePick)
    {K U₁ E' : Endpoint source} (before : K.Earlier I) (sec₁ : SectionOf U₁ K) {rest : List Instruction}
    (restSteps : I.instructions = K.instructions ++ rest) (restFront : ∀ i ∈ rest, i.Front)
    (T : Segment E E E') (plainT : T.Plain) (hitsT : T.Hits)
    (B : Segment J J Z) (plainB : B.Plain)
    (Wr : Segment J K E') (ins : S.retention.sameInsertion Wr.retention)
    (count : J.d = K.d) (clock : Wr.index = B.index ∘ (S.extend T).index)
    (closedWr : Wr.retention.Closed Wr.clock) (quietWr : Wr.retention.NoQuietStores)
    {r' : ℕ} (M : Layout Wr 0 r') (okM : M.Regular) (iJ : Fin (J.d+1))
    (controlM : ∀ order : ℕ, ∃ D : PrefixData K,
      M.Controlled D (fun a => min 1 |J.samples iJ (Wr.clock a)|) order none)
    (units : ∀ᶠ a in atTop, 0 < Wr.hitScale (fun a => min 1 |J.samples iJ (Wr.clock a)|) a ∧
      Wr.hitScale (fun a => min 1 |J.samples iJ (Wr.clock a)|) a ≤ 1)
    (nzW : ¬ (E'.slots (Wr.outputSlot iJ okM.1.slots)).core.tree.array.IsZero)
    (unitW : E'.UnitAt (Wr.outputSlot iJ okM.1.slots))
    (vanishW : Tendsto (E'.samples (Wr.outputSlot iJ okM.1.slots)) atTop (𝓝 0))
    (l : ℕ) (hl : 0 < l) (w' : ℕ → ℝ) (physW : ∀ a, w' (Wr.index a) = w ((S.extend T).index a)) (u : ℝ)
    (ratioW : Tendsto (fun a => w' (Wr.index (basePick a)) /
      centerScale E' (Wr.outputSlot iJ okM.1.slots) nzW l (basePick a)) atTop (𝓝 u))
    (roomWr : Wr.KeepsRoom (fun a => min 1 |J.samples iJ (Wr.clock a)|)) :
    ∃ (W' U' Z' K' D : Endpoint source) (q : Retention W' U') (hW : W.Earlier W') (c : ℕ → ℕ)
      (secW : SectionOf W' Z') (secU : SectionOf U' K') (V : Segment Z' K' D) (v₁ : ℕ → ℕ)
      (L₂ : Layout V 0 r') (R : LiftRequest W' U' L₂) (floor : ThicknessFloor (U'.d+1) K'.n U'.m U'.k),
      StrictMono c ∧ (∃ extra : ℕ → ℕ, StrictMono extra ∧ c = basePick ∘ extra) ∧ q.Closed id ∧
      W.FieldsAt W' (x ∘ (S.extend T).index ∘ c)
        (W.indexAt Z (sect.2.2.2.1.trans pick) ∘ (S.extend T).index ∘ c) ∧
      HEq (W.inputAt W' hW) (@id (Space (W.n+W.k))) ∧
      W.indexAt W' hW = W.indexAt Z (sect.2.2.2.1.trans pick) ∘ (S.extend T).index ∘ c ∧
      W'.instructions = W.instructions ++ [.select,.adjust] ∧
      (∀ a, test ((S.extend T).index (c a))) ∧
      J.SelectedFields Z' (Wr.index ∘ c) ∧ StrictMono v₁ ∧ V.Hits ∧ V.index = v₁ ∧
      V.retention.Closed id ∧ Z'.d = K'.d ∧
      E'.SelectedFields D (c ∘ v₁) ∧ K'.AnchorsKept D V.earlier ∧
      HEq V.input Wr.input ∧ HEq V.atStart Wr.atStart ∧
      L₂.Regular ∧ R.center = secW ∧ R.augmented = secU ∧ R.retention = q ∧ R.clock = id ∧
      R.mode = .thickness (0 : Space K'.n) (fun _ => u) floor ∧ floor.power = 1 ∧ R.Calibrated ∧
      (∀ a, R.referenceIndex a = v₁ a) ∧
      (∀ a, R.referenceTransverse a = centerScale E' (Wr.outputSlot iJ okM.1.slots) nzW l (c (v₁ a))) ∧
      (∀ order : ℕ, ∃ powers : Powers, R.Moderate powers order) ∧ R.width.unit = .const 1 ∧
      Tendsto (fun a => R.physicalWidth (R.referenceIndex a) / R.referenceTransverse a) atTop (𝓝 u) ∧
      (∀ order : ℕ, ∃ fixed : PrefixData K', L₂.Controlled fixed R.centerClockWidth (max order 2+1) none) ∧
      R.retention.position R.center.transverseIndex = R.augmented.transverseIndex ∧
      q.StartRoom (Wr.hitScale (fun a => min 1 |J.samples iJ (Wr.clock a)|) ∘ c) ∧ q.NoQuietStores := by
  -- the response seen from the section with its scalings read as thicknesses
  let Ws := Wr.asThickness
  let Ms := M.asThickness
  have okS : Ms.Regular := M.asThickness_regular okM
  have controlS : ∀ order : ℕ, ∃ D : PrefixData K,
      Ms.Controlled D (fun a => min 1 |J.samples iJ (Ws.clock a)|) order none := by
    intro order
    obtain ⟨D, hD⟩ := controlM order
    exact ⟨D.asThickness Wr, Layout.asThickness_controlled hD units⟩
  have validWs := Wr.asThickness_valid okM.2.2.1
  have fixedWs : Ws.FreeResidualsFixed := fixed Ws closedWr quietWr validWs
  -- the matched sections and the copy
  obtain ⟨W',U',Z',K',D,q,r,hW,c,secW,secU,V,v₁,refs',hc,extraReceipt,qcl,rcl,rins,rd,Wref,Wmap,Wtime,Wsteps,
    named,goodTest,refZ,refI,hv₁,Vh,Vret,Vclock,Vindex,changes,input,map,positions,oldFree,node,free,_,_,
    refE,kept,stages,geometry⟩ :=
    Segment.closed_response_copy calculus S hits closed quiet sect pick tail steps only x w small track physical
      unchanged admitted condition basePick hbase before sec₁ restSteps restFront T plainT hitsT B plainB Ws okS.1
      ins count clock Ms.referenceEmbedding Ms.references
  -- the admission of the copy
  have validV : ∀ idx c', V.changes[idx]? = some c' → V.validChange idx c' :=
    Segment.valid_on_copied_references fixedWs validWs calculus refZ refI changes node free positions stages
      (no_scaling_admission refI changes (fun index c' hc' => by
        convert Wr.asThickness_noScaling index c' hc' using 1 <;> cases c' <;> rfl))
  -- the request
  have countq : W'.d = U'.d := by
    have a₁ := secW.2.2.1
    have a₂ := secU.2.2.1
    omega
  have qins : q.sameInsertion V.retention := by
    rw [Vret]
    exact rins
  have physicalW : ∀ a, W'.anchors.point a secW.transverseIndex = w' (Ws.index (c a)) := by
    intro a
    rw [show Ws.index = Wr.index from rfl, physW]
    obtain ⟨BW',HW',e,_,readW',_⟩ := Wref
    subst e
    have size : Z'.n = J.n := by
      have read := secW.1
      change W.n = Z'.n+1 at read
      have eq : W.n = J.n+1 := sect.1
      omega
    change BW'.point a (Fin.castAdd W.k (Fin.cast secW.1.symm (Fin.last Z'.n))) = _
    rw [readW']
    have eq : Fin.cast secW.1.symm (Fin.last Z'.n) = Fin.cast sect.1.symm (Fin.last J.n) := Fin.ext size
    rw [eq]
    exact physical _
  obtain ⟨extra,hExtra,eqc⟩ := extraReceipt
  have ratio' : Tendsto (fun a => w' (Ws.index (c (v₁ a))) /
      centerScale E' (Ws.outputSlot iJ okS.1.slots) nzW l (c (v₁ a))) atTop (𝓝 u) := by
    rw [eqc]
    exact ratioW.comp (hExtra.comp hv₁).tendsto_atTop
  obtain ⟨L₂,R,floor,regular,center,aug,ret,tick,mode,power,calibrated,index,scale,moderate,pure,
    physicalRatio,controlled⟩ :=
    bounded_request_on_physical_replay_with_control Ms okS iJ nzW unitW controlS vanishW l hl w' c v₁ hc hv₁ u
      ratio' secW secU q qcl.starts qcl.passive countq qins physicalW Vh Vclock Vindex refZ refI refE input map
      changes positions oldFree named geometry free kept calculus validV
  have trans : R.retention.position R.center.transverseIndex = R.augmented.transverseIndex := by
    rw [ret,center,aug]
    have last := (q.matched_section_geometry V.retention secW secU qcl.passive qins).2.1
    have read : q.ordinary (Fin.cast secW.1.symm (Fin.last Z'.n)) =
        Fin.cast secU.1.symm (Fin.last K'.n) := Fin.ext last
    change q.position (Fin.castAdd W'.k (Fin.cast secW.1.symm (Fin.last Z'.n))) =
        Fin.castAdd U'.k (Fin.cast secU.1.symm (Fin.last K'.n))
    rw [Retention.position,Fin.addCases_left,read]
  have Vclosed : V.retention.Closed id := by
    rw [Vret]
    exact rcl
  have startRoom : q.StartRoom (Wr.hitScale (fun a => min 1 |J.samples iJ (Wr.clock a)|) ∘ c) := by
    have freeQ : HEq q.free Ws.retention.free := by
      have f := free
      rw [Vret] at f
      exact rins.2.1.symm.trans f
    exact Retention.startRoom_of_copy Ws okS.1 roomWr units hc refI secU sect Wref q freeQ
  exact ⟨W',U',Z',K',D,q,hW,c,secW,secU,V,v₁,L₂,R,floor,hc,⟨extra,hExtra,eqc⟩,qcl,Wref,Wmap,Wtime,Wsteps,
    goodTest,refZ,hv₁,Vh,Vindex,Vclosed,rd,refE,kept,input,map,regular,center,aug,ret,tick,mode,power,
    calibrated,index,scale,moderate,pure,physicalRatio,controlled,trans,startRoom,
    Retention.noQuietStores_of_count q countq⟩

#print axioms Endpoint.selectedCut_centerScale
#print axioms closed_copy_request

end InductionCases

end Hilbert16.CleanRoom
