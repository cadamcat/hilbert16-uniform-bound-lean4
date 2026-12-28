import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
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
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FixedUnitPower
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotionDirect
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.BoundedControlledOrdinaryRequest
import Hilbert16.CleanRoom.Tools.BoundedOrdinaryCoefficients
import Hilbert16.CleanRoom.Tools.BoundedPhysicalCosts
import Hilbert16.CleanRoom.Tools.BoundedPhysicalJets
import Hilbert16.CleanRoom.Tools.CenterFormulaSlot
import Hilbert16.CleanRoom.Tools.ClosedBoundedRequest
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CopiedStartRoom
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.ExactReplayCut
import Hilbert16.CleanRoom.Tools.HistoryKeepsSlices
import Hilbert16.CleanRoom.Tools.LiteralSlots
import Hilbert16.CleanRoom.Tools.OrdinaryWidthIdentity
import Hilbert16.CleanRoom.Tools.PhysicalCenterDecay
import Hilbert16.CleanRoom.Tools.PhysicalSelectedCenterUnit
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalReference
import Hilbert16.CleanRoom.Tools.PromotionFinalRoom
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RegularCenterCoordinate
import Hilbert16.CleanRoom.Tools.RegularCurveGeometry
import Hilbert16.CleanRoom.Tools.RegularPrefixReceipt
import Hilbert16.CleanRoom.Tools.ReplayCutLayout
import Hilbert16.CleanRoom.Tools.RestrictionAxis
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.SectionResponse
import Hilbert16.CleanRoom.Tools.SectionResponseVisible
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectionsVisible
import Hilbert16.CleanRoom.Tools.UnboundedVisible
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.TrackedRegime
/-! # The bounded-ratio request of a visible center on a closed start

The response of a visible center at bounded transverse ratio is read on a
selected common cut and seen from the section of the parent. Along a subsequence
of the frequent bound the transverse ratio converges, the physical jets of the
center have their limits, and the copy of the response seen from the section on
the matched sections carries the calibrated request, with the actual structural
prefix of the original start and the regular geometry of the center line.
Source: `05-elimination.tex:233–262,383–401,636–659,750–803`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Z I E : Endpoint source}

private theorem reached_exists {goal : Endpoint source → Prop} (h : Reached source goal) : ∃ U, goal U := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,data⟩ := h
  exact ⟨_,data⟩

private theorem centerScale_congr (D : Endpoint source) {x y : Fin (D.d+1)} (e : x = y)
    (hx : ¬ (D.slots x).core.tree.array.IsZero) (hy : ¬ (D.slots y).core.tree.array.IsZero) (l : ℕ) :
    centerScale D x hx l = centerScale D y hy l := by
  subst e
  rfl

set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The bounded-ratio request of a visible center whose response has a closed
start. Source: `05-elimination.tex:233–262,383–401,636–659,750–803`. -/
theorem projected.closed_bounded_request {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) (high : 1 < p)
    (S : Segment Z I E) {r₀ : ℕ} {L : Layout S 0 r₀} (resp : S.VisibleResponse j L)
    (positive : ∀ᶠ a in atTop, Z.samples j a ≠ 0)
    (nz : ¬ (E.slots (S.outputSlot j resp.regular.1.slots)).core.tree.array.IsZero)
    (K₀ : ℝ) (hK₀ : 0 < K₀)
    (often : ∃ᶠ a in atTop, |w (S.index a)| ≤ K₀ * centerScale E (S.outputSlot j resp.regular.1.slots) nz l a)
    (calculus : Packages.FormulaPacketClosure source) (fixed : ClosedResidualsFixed source) :
    ∃ (E' : Endpoint source) (S' : Segment Z I E') (L' : Layout S' 0 r₀) (ok : L'.Regular)
      (nz' : ¬ (E'.slots (S'.outputSlot j ok.1.slots)).core.tree.array.IsZero) (basePick : ℕ → ℕ) (u : ℝ),
      E'.UnitAt (S'.outputSlot j ok.1.slots) ∧ StrictMono basePick ∧
      Tendsto (fun a => w (S'.index (basePick a)) /
        centerScale E' (S'.outputSlot j ok.1.slots) nz' l (basePick a)) atTop (𝓝 u) ∧
      ∃ (Y : Endpoint source) (z : Fin Y.n) (prior : Y.Earlier Z) (v₀ : ℕ → ℕ) (top : ℝ) (γ : ℕ → ℝ),
        axis X i p Y z ∧ StrictMono v₀ ∧ top ≠ 0 ∧ (∃ q < p-1, γ q ≠ 0) ∧
        Tendsto (fun a =>
          ambientJet (List.replicate p (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
            (Y.anchors.point (Y.indexAt Z prior (S'.index (basePick (v₀ a)))))) atTop (𝓝 top) ∧
        (∀ q < p, Tendsto (fun a => (top⁻¹)^q * ambientJet
          (List.replicate q (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
          (Y.anchors.point (Y.indexAt Z prior (S'.index (basePick (v₀ a))))) /
            centerScale E' (S'.outputSlot j ok.1.slots) nz' l (basePick (v₀ a)) ^ (p-q)) atTop
          (𝓝 (((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval u))) ∧
      ∃ (W' U' Z' K' D : Endpoint source) (r' : ℕ) (C : Segment X X W') (V : Segment Z' K' D)
        (L₂ : Layout V 0 r') (R : LiftRequest W' U' L₂) (t v : ℕ → ℕ)
        (floor : ThicknessFloor (U'.d+1) K'.n U'.m U'.k),
        C.Plain ∧ C.Hits ∧ (∀ c ∈ C.changes, c.Structural) ∧ Nonempty (RegularPrefixReceipt C i p) ∧
        (∃ A : List Instruction, (∀ q ∈ A, q ≠ .adjust) ∧ (∃ q ∈ A.head?, ¬ q.Opens) ∧
          W'.instructions.drop X.path.length = A ++ [.select, .adjust]) ∧
        L₂.Regular ∧ StrictMono t ∧ StrictMono v ∧
        (∃ extra : ℕ → ℕ, StrictMono extra ∧ t = (basePick ∘ v₀) ∘ extra) ∧
        C.index = s ∘ S'.index ∘ t ∧ V.index = v ∧ R.clock = id ∧
        R.mode = .thickness (0 : Space K'.n) (fun _ => u) floor ∧ floor.power = 1 ∧
        R.Calibrated ∧
        (∀ a, R.referenceIndex a = v a) ∧
        (∀ a, R.referenceTransverse a = centerScale E' (S'.outputSlot j ok.1.slots) nz' l (t (v a))) ∧
        (∀ order : ℕ, ∃ powers : Powers, R.Moderate powers order) ∧
        R.width.unit = .const 1 ∧
        Tendsto (fun a => R.physicalWidth (R.referenceIndex a) / R.referenceTransverse a) atTop (𝓝 u) ∧
        (∀ order : ℕ, ∃ fixed : PrefixData K',
          L₂.Controlled fixed R.centerClockWidth (max order 2+1) none) ∧
        K'.AnchorsKept D V.earlier ∧
        R.retention.position R.center.transverseIndex = R.augmented.transverseIndex ∧
        R.retention.Closed R.clock ∧
        (X.history.chain.cutsKeepSlices → W'.history.chain.cutsKeepSlices) ∧
        (∃ σ : ℕ → ℝ, R.retention.StartRoom σ ∧ (∀ᶠ a in atTop, 0 < σ a ∧ σ a ≤ 1) ∧
          ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ a in atTop,
            min 1 (κ * centerScale E' (S'.outputSlot j ok.1.slots) nz' l (t a) ^ (2*l)) ≤ σ a) ∧
        R.retention.NoQuietStores ∧
        ∃ (Y : Endpoint source) (z : Fin Y.n) (prior : Y.Earlier W') (oldPrior : Y.Earlier Z),
          axis X i p Y z ∧
          (∀ a, Y.inputAt W' prior (W'.anchors.point a) =
            Y.anchors.point (Y.indexAt Z oldPrior (S'.index (t a)))) ∧
          (∀ x ∈ W'.field.core.realDomain,
            ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
              (Y.inputAt W' prior x) = x R.center.transverseIndex) ∧
          (∀ i : Fin (Y.n+Y.k), i ≠ Fin.castAdd Y.k z →
            ∃ j : Fin (W'.n+W'.k), j ≠ R.center.transverseIndex ∧ ∀ x, Y.inputAt W' prior x i = x j) ∧
          ∃ (slot : Fin (D.d+1)) (nzD : ¬ (D.slots slot).core.tree.array.IsZero),
            (∀ x ∈ D.field.core.realDomain, (D.slots slot).value x =
              Y.history.value ((PacketFormula.base (Fin.last Y.d) : Y.Expression).centerSum z p l (p-1))
                (Y.inputAt W' prior (W'.inputAt Z' R.center.2.2.2.1 (V.input x)))) ∧
            (∀ x ∈ D.field.core.realDomain, R.width.current U'
              (U'.inputAt K' R.augmented.2.2.2.1 (V.atStart x)) = ordinaryCenterScale D slot nzD l x) := by
  have hp : 0 < p := by omega
  -- the physical receipts of the center
  obtain ⟨_,_,_,_,_,_,_,_,_,HY,_,_,_,_,_,_,_,_,_,HW,_,_,_,_,_,_,_,_,_,HJ,
    z,a,dim,start,step,pick,axisH,B,sect,Bp,Bst,tick,tail,x,track,physical,unchanged,exactHits,b₀,u₀,dimY,regularSteps⟩ :=
    h.physical_reference_receipts_with_regular hp
  let Y := HY.endpoint
  let W := HW.endpoint
  let J := HJ.endpoint
  let old := sect.2.2.2.1.trans pick
  have jn : J.n = a := by
    have eq : W.n = J.n+1 := sect.1
    change W.n = a+1 at dim
    omega
  have slot : Fin.cast sect.1.symm (Fin.last J.n) = Fin.cast dim.symm (Fin.last a) := Fin.ext jn
  obtain ⟨tail,steps,all⟩ := tail
  have physical' : ∀ i, x i (Fin.castAdd W.k (Fin.cast sect.1.symm (Fin.last J.n))) = w i := by
    simpa only [slot] using physical
  have unchanged' : ∀ i (l : Fin (W.n+W.k)), l ≠ Fin.castAdd W.k (Fin.cast sect.1.symm (Fin.last J.n)) →
      x i l = W.inputAt Z old (Z.anchors.point i) l := by
    simpa only [slot] using unchanged
  have smallW := h.2.2.2.2.2.1
  have vanish : Tendsto (Z.samples j) atTop (𝓝 0) := h.center_vanishes
  -- the response seen from the section of the parent
  obtain ⟨U₁,K,before,q₁,t₁,sec₁,r₁,rest,C₁,Bs,R,iJ,r',M,resp',q₁cl,_,q₁ins,r₁ins,_,hJK,_,restSteps,restFront,
    C₁ret,_,_,Bsplain,Bschanges,iJval,slotVal,_,clockW,⟨N,shift⟩,⟨L',ok'⟩⟩ :=
    S.section_response_visible calculus j resp positive vanish sect pick tail steps all
  have selects : ∀ c ∈ Bs.changes, c = .select := by
    intro c hc
    rw [Bschanges] at hc
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
    rfl
  have hitsBs : Bs.Hits := selections_hits Bs Bsplain selects
  have slotBs : ∀ hh : J.d ≤ Z.d, Bs.outputSlot iJ hh = j := fun hh =>
    Fin.ext ((Bsplain.outputSlot_val iJ hh).trans iJval)
  -- the response read on the selected cut
  let S' := S.extend R.tail
  have hitsS' : S'.Hits := ok'.1
  have le : E.d ≤ R.D.d := R.tail.earlier.d_le
  have slotS' : S'.outputSlot j ok'.1.slots = S.outputSlot j resp.regular.1.slots :=
    Fin.ext ((congrArg Fin.val (Segment.extend_outputSlot_of_plain S R.tail R.plain
      j resp.regular.1.slots le ok'.1.slots)).trans
      (R.plain.outputSlot_val (S.outputSlot j resp.regular.1.slots) le))
  have nz' : ¬ (R.D.slots (S'.outputSlot j ok'.1.slots)).core.tree.array.IsZero := by
    rw [slotS']
    exact nz
  have unit' : R.D.UnitAt (S'.outputSlot j ok'.1.slots) := by
    rw [slotS']
    exact E.selectedCut_unit calculus R.strict R.cut R.points _ resp.unit
  have index' : S'.index = S.index ∘ R.selector := R.extended_clock
  have scale' : centerScale R.D (S'.outputSlot j ok'.1.slots) nz' l =
      centerScale E (S.outputSlot j resp.regular.1.slots) nz l ∘ R.selector := by
    rw [centerScale_congr R.D slotS' nz' nz l]
    exact E.selectedCut_centerScale R.strict R.cut R.points _ nz l
  have often' : ∃ᶠ a in atTop, |w (S'.index a)| ≤ K₀ * centerScale R.D (S'.outputSlot j ok'.1.slots) nz' l a := by
    rw [index', scale']
    rw [Filter.frequently_atTop] at often ⊢
    intro M₀
    obtain ⟨a₀, ha₀, P⟩ := often (M₀ + N)
    refine ⟨a₀ - N, by omega, ?_⟩
    simp only [Function.comp_apply, shift]
    rwa [show a₀ - N + N = a₀ by omega]
  -- the bounded ratio along a subsequence
  let σ := centerScale R.D (S'.outputSlot j ok'.1.slots) nz' l
  obtain ⟨t₀,ht₀,small₀⟩ := extraction_of_frequently_atTop often'
  let qr (a : ℕ) := w (S'.index (t₀ a)) / σ (t₀ a)
  have inside (a : ℕ) : qr a ∈ closedBall (0 : ℝ) K₀ := by
    rw [mem_closedBall,Real.dist_eq,sub_zero]
    change |w (S'.index (t₀ a)) / σ (t₀ a)| ≤ K₀
    rw [abs_div,abs_of_pos (centerScale_pos _ _ nz' l _)]
    exact (div_le_iff₀ (centerScale_pos _ _ nz' l _)).mpr (small₀ a)
  obtain ⟨u,_,t₂,ht₂,lim⟩ := (isCompact_closedBall (0 : ℝ) K₀).tendsto_subseq inside
  let bp := t₀ ∘ t₂
  have hbp : StrictMono bp := ht₀.comp ht₂
  have ratio : Tendsto (fun a => w (S'.index (bp a)) /
      centerScale R.D (S'.outputSlot j ok'.1.slots) nz' l (bp a)) atTop (𝓝 u) := lim
  -- the physical jets along the subsequence
  obtain ⟨Yj,jetData⟩ := reached_exists (h.bounded_physical_jets_with_top high S' r₀ L' ok' nz' unit' bp hbp u ratio)
  obtain ⟨zj,priorj,v₀,top,γ,axisJ,hv₀,nonzero,survives,topLimit,limits⟩ := jetData
  let pick₁ := bp ∘ v₀
  have hpick₁ : StrictMono pick₁ := hbp.comp hv₀
  have ratioPick : Tendsto (fun a => w (S'.index (pick₁ a)) /
      centerScale R.D (S'.outputSlot j ok'.1.slots) nz' l (pick₁ a)) atTop (𝓝 u) :=
    ratio.comp hv₀.tendsto_atTop
  -- the data of the response seen from the section
  let Wr := C₁.extend S'.suffix
  have insW : S.retention.sameInsertion Wr.retention := by
    change S.retention.sameInsertion C₁.retention
    rw [C₁ret]
    exact Retention.sameInsertion_trans q₁ins r₁ins
  have clockW' : Wr.index = Bs.index ∘ S'.index := clockW
  have sampleW (a : ℕ) : J.samples iJ (Wr.index a) = Z.samples j (S'.index a) := by
    rw [clockW', Function.comp_apply, ← InductionCases.Segment.samples_hit Bs hitsBs iJ, slotBs]
  have unitsW : ∀ᶠ a in atTop, 0 < Wr.hitScale (fun a => min 1 |J.samples iJ (Wr.clock a)|) a ∧
      Wr.hitScale (fun a => min 1 |J.samples iJ (Wr.clock a)|) a ≤ 1 := by
    filter_upwards [hitsS'.strict.tendsto_atTop.eventually positive] with a ha
    change 0 < min 1 |J.samples iJ (Wr.index a)| ∧ min 1 |J.samples iJ (Wr.index a)| ≤ 1
    rw [sampleW]
    exact ⟨lt_min one_pos (abs_pos.mpr ha),min_le_left _ _⟩
  have slotW : Wr.outputSlot iJ resp'.regular.1.slots = S'.outputSlot j ok'.1.slots :=
    Fin.ext (slotVal.trans (congrArg Fin.val slotS').symm)
  have nzW : ¬ (R.D.slots (Wr.outputSlot iJ resp'.regular.1.slots)).core.tree.array.IsZero := by
    rw [slotW]
    exact nz'
  have vanishW : Tendsto (R.D.samples (Wr.outputSlot iJ resp'.regular.1.slots)) atTop (𝓝 0) := by
    refine (vanish.comp hitsS'.strict.tendsto_atTop).congr fun a => ?_
    show Z.samples j (S'.index a) = _
    rw [InductionCases.Segment.samples_hit Wr resp'.regular.1 iJ a, sampleW]
  let w' := Function.extend Bs.index w 0
  have physW : ∀ a, w' (Wr.index a) = w (S'.index a) := by
    intro a
    rw [clockW', Function.comp_apply]
    exact hitsBs.strict.injective.extend_apply w 0 _
  have ratioW : Tendsto (fun a => w' (Wr.index (pick₁ a)) /
      centerScale R.D (Wr.outputSlot iJ resp'.regular.1.slots) nzW l (pick₁ a)) atTop (𝓝 u) := by
    refine ratioPick.congr fun a => ?_
    rw [physW, centerScale_congr R.D slotW nzW nz' l]
  -- the copy and the request
  obtain ⟨W',U',Z',K',D,q,hW,c,secW,secU,V,v₁,L₂,Rq,floor,hc,⟨extra,hExtra,eqc⟩,qcl,Wref,Wmap,Wtime,Wsteps,
    good,refZ,hv₁,Vh,Vindex,Vclosed,rd,refE,kept,input,map,regular,center,aug,ret,tickR,mode,power,
    calibrated,index,scale,moderate,pure,physicalRatio,controlled,trans,startRoom,quietQ⟩ :=
    closed_copy_request calculus fixed S resp.regular.1 resp.recipe resp.quiet sect pick tail steps all x w smallW
      track physical' unchanged' (exactHits.mono fun _ eq => eq.1) exactHits pick₁ hpick₁ before sec₁ restSteps
      restFront R.tail R.plain R.hits Bs Bsplain Wr insW hJK clockW resp'.recipe resp'.quiet M resp'.regular iJ
      resp'.control unitsW nzW resp'.unit vanishW l h.2.2.2.1 w' physW u ratioW resp'.room
  -- the structural prefix of the original start
  obtain ⟨BW',HW',rfl,_,readW',_⟩ := Wref
  let moved : Segment W W HW'.endpoint :=
    { retention := Retention.identity W
      clock := id
      initial := Or.inl ⟨rfl,HEq.rfl,rfl⟩
      earlier := hW
      sameFlag := rfl
      sameFree := rfl
      changes := [.select,.adjust]
      expands := Wsteps.symm }
  obtain ⟨C₀,C₀p,C₀h,_,_,C₀st⟩ := axis_segment axisH
  let C₂ := C₀.extend B
  let C := C₂.extend moved
  have Cp : C.Plain := C₀p
  have C₂idx : C₂.index = X.indexAt Y axisH.1 ∘ Y.indexAt W start := by
    rw [Segment.extend_index,C₀p.index]
  have Cidx : C.index = s ∘ S'.index ∘ c := by
    rw [Segment.extend_index,C₂idx]
    change (X.indexAt Y axisH.1 ∘ Y.indexAt W start) ∘ W.indexAt HW'.endpoint hW = _
    rw [Wtime]
    funext a
    exact tick (S'.index (c a))
  have Ch : C.Hits := Cp.hits (fun a => by
    rw [Segment.extend_input,Segment.extend_input,C₀p.input,Cidx]
    change X.inputAt Y axisH.1 (Y.inputAt W start (W.inputAt HW'.endpoint hW (BW'.point a))) =
      X.anchors.point (s (S'.index (c a)))
    rw [eq_of_heq Wmap,id_eq,readW']
    exact (good a).2.2)
  have Cst : ∀ c ∈ C.changes, c.Structural := by
    intro c hc
    change c ∈ C₂.changes ++ moved.changes.map (Change.cast C₂.sameFlag.symm C₂.sameFree.symm) at hc
    rcases List.mem_append.mp hc with left | right
    · change c ∈ C₀.changes ++ B.changes.map (Change.cast C₀.sameFlag.symm C₀.sameFree.symm) at left
      rcases List.mem_append.mp left with left | right
      · exact C₀st c left
      · obtain ⟨c',hc',rfl⟩ := List.mem_map.mp right
        exact Change.Structural.cast _ _ (Bst c' hc')
    · obtain ⟨c',hc',rfl⟩ := List.mem_map.mp right
      change c' ∈ [.select,.adjust] at hc'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc'
      rcases hc' with rfl | rfl <;> exact Change.Structural.cast _ _ trivial
  have preservesCuts : X.history.chain.cutsKeepSlices → HW'.endpoint.history.chain.cutsKeepSlices := by
    intro hX
    apply C.earlier.cutsKeepSlices_uncut hX
    obtain ⟨_,_,_,_,_,_,_,axisSteps⟩ := axisH
    have le : X.instructions.length ≤ HW.endpoint.instructions.length := by
      rw [regularSteps, axisSteps]
      simp
    rw [Wsteps, List.drop_append_of_le_length le, regularSteps, axisSteps,
      List.append_assoc, List.append_assoc, List.drop_left]
    intro ins mem
    simp [Replacement.regular, Replacement.withFresh] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  have dimV : HW'.endpoint.n = a+1 := dim
  have lastIndex : secW.transverseIndex =
      Fin.castAdd HW'.endpoint.k (Fin.cast dimV.symm (Fin.last a)) := by
    unfold SectionOf.transverseIndex
    apply congrArg (Fin.castAdd HW'.endpoint.k)
    apply Fin.ext
    have eq := secW.1
    change HW'.endpoint.n = Z'.n+1 at eq
    simp only [Fin.val_cast,Fin.val_last]
    omega
  have prefixReceipt : Nonempty (RegularPrefixReceipt C i p) := by
    apply regular_prefix_receipt C Cp Ch Cst axisH start hW secW b₀ u₀ dimY dimV regularSteps
      [.select,.adjust] Wsteps
    · intro ins mem
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using mem
    · intro y hy
      have read := center_coordinate b₀ u₀ dimY axisH.2.2.2.1 start hW regularSteps y hy
      rw [eq_of_heq Wmap,id_eq] at read
      have hwDim : HW.endpoint.n=a+1 := dim
      rw [InputPlace.read,dite_eq_left (by omega : a < HW.endpoint.n)] at read
      rw [lastIndex]
      exact read
  -- the operations of the prefix: every correction follows the selection before it
  have shapeC : ∃ A : List Instruction, (∀ q ∈ A, q ≠ .adjust) ∧ (∃ q ∈ A.head?, ¬ q.Opens) ∧
      HW'.endpoint.instructions.drop X.path.length = A ++ [.select, .adjust] := by
    obtain ⟨_,_,_,_,_,_,_,axisSteps⟩ := axisH
    have lenX : X.path.length = X.instructions.length := by simp [Endpoint.instructions]
    have le : X.path.length ≤ HW.endpoint.instructions.length := by
      rw [regularSteps, axisSteps, lenX]
      simp
    refine ⟨HW.endpoint.instructions.drop X.path.length, ?_, ?_, ?_⟩
    · intro q hq hqa
      subst hqa
      rw [regularSteps, axisSteps, lenX, List.append_assoc, List.append_assoc, List.drop_left] at hq
      simp [Replacement.regular, Replacement.withFresh] at hq
    · -- the prefix opens with the absorb of the division
      rw [regularSteps, axisSteps, lenX, List.append_assoc, List.append_assoc, List.drop_left]
      exact ⟨_, rfl, by simp [Instruction.Opens]⟩
    · rw [Wsteps, List.drop_append_of_le_length le]
  -- the center unit on the copy
  obtain ⟨iD,nzD,iEq,_,_,sameScale⟩ := refE.center_unit (hc.comp hv₁) (Wr.outputSlot iJ resp'.regular.1.slots)
    nzW resp'.unit l
  have closedR : Rq.retention.Closed Rq.clock := by
    rw [ret,tickR]
    exact qcl
  have startR : ∃ σ : ℕ → ℝ, Rq.retention.StartRoom σ ∧ (∀ᶠ a in atTop, 0 < σ a ∧ σ a ≤ 1) ∧
      ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ a in atTop,
        min 1 (κ * centerScale R.D (S'.outputSlot j ok'.1.slots) nz' l (c a) ^ (2*l)) ≤ σ a := by
    obtain ⟨κ, hκ, lower⟩ := unit_center_lower R.D (Wr.outputSlot iJ resp'.regular.1.slots) l h.2.2.2.1
      resp'.unit nzW
    refine ⟨Wr.hitScale (fun a => min 1 |J.samples iJ (Wr.clock a)|) ∘ c, ?_,
      hc.tendsto_atTop.eventually unitsW, κ, hκ, ?_⟩
    · rw [ret]
      exact startRoom
    · filter_upwards [hc.tendsto_atTop.eventually lower] with a ha
      have eq : Wr.hitScale (fun a => min 1 |J.samples iJ (Wr.clock a)|) (c a) =
          min 1 |R.D.samples (Wr.outputSlot iJ resp'.regular.1.slots) (c a)| := by
        rw [InductionCases.Segment.samples_hit Wr resp'.regular.1 iJ (c a)]
        rfl
      rw [Function.comp_apply, eq, ← centerScale_congr R.D slotW nzW nz' l]
      exact min_le_min le_rfl ha
  refine ⟨R.D,S',L',ok',nz',bp,u,unit',hbp,ratio,Yj,zj,priorj,v₀,top,γ,axisJ,hv₀,nonzero,survives,topLimit,
    limits,HW'.endpoint,U',Z',K',D,r',C,V,L₂,Rq,c,v₁,floor,Cp,Ch,Cst,prefixReceipt,shapeC,regular,hc,hv₁,
    ⟨extra,hExtra,eqc⟩,Cidx,Vindex,tickR,mode,power,calibrated,index,?_,moderate,pure,physicalRatio,controlled,
    kept,trans,closedR,preservesCuts,startR,(by rw [ret]; exact quietQ),?_⟩
  · intro a
    rw [scale a, centerScale_congr R.D slotW nzW nz' l]
  -- the regular geometry of the center line
  let prior := start.trans hW
  let oldPrior := start.trans old
  refine ⟨Y,z,prior,oldPrior,axisH,?_,?_,?_,?_⟩
  · intro a
    change Y.inputAt HW'.endpoint (start.trans hW) (BW'.point a) = _
    rw [Endpoint.inputAt_trans start hW,eq_of_heq Wmap,Function.comp_id,readW']
    exact (good a).2.1
  · intro y hy
    have read := center_coordinate b₀ u₀ dimY axisH.2.2.2.1 start hW regularSteps y hy
    rw [eq_of_heq Wmap,id_eq] at read
    rw [InputPlace.read,dite_eq_left (by omega : a < HW.endpoint.n)] at read
    rw [center,lastIndex]
    exact read
  · rw [center,lastIndex]
    exact Endpoint.regular_retained_other b₀ u₀ axisH.2.2.2.1 dimY dimV start hW regularSteps Wsteps
  · obtain ⟨_,_,_,_,_,_,_,_,_,Hbase,zbase,basePrior,baseAxis,slotValZ,_⟩ := h.center_formula_slot
    let Ybase := Hbase.endpoint
    have sameY : Ybase=Y := by
      obtain ⟨_,_,_,_,_,_,_,one⟩ := baseAxis
      obtain ⟨_,_,_,_,_,_,_,two⟩ := axisH
      have h₁ := congrArg List.length one
      have h₂ := congrArg List.length two
      simp [Endpoint.instructions] at h₁ h₂
      exact basePrior.atStep_length.symm.trans ((congrArg Z.atStep
        (by change Hbase.endpoint.path.length=HY.endpoint.path.length; omega : Ybase.path.length=Y.path.length)).trans oldPrior.atStep_length)
    have val : j.val = Y.d+1 := by rw [← sameY]; exact slotValZ
    -- the slot of the copy's base
    have dZ' : Z'.d = J.d := by
      obtain ⟨_,_,e,_,_,_⟩ := refZ
      rw [← e]
      rfl
    let jZ : Fin (Z'.d+1) := ⟨iJ.val, lt_of_lt_of_eq iJ.isLt (congrArg (· + 1) dZ'.symm)⟩
    have iDval : iD.val = (Wr.outputSlot iJ resp'.regular.1.slots).val := fin_val_of_heq iEq
    have WrVal : (Wr.outputSlot iJ resp'.regular.1.slots).val = iJ.val :=
      Wr.outputSlot_val hJK iJ _
    have eqSlot : V.outputSlot jZ Vh.slots = iD := Fin.ext
      ((V.outputSlot_val rd jZ _).trans (WrVal.symm.trans iDval.symm))
    refine ⟨iD,nzD,?_,?_⟩
    · intro y hy
      let f : Y.Expression := (PacketFormula.base (Fin.last Y.d)).centerSum z p l (p-1)
      have stored : Z'.instructions[Y.instructions.length]? = some (.absorb f) := by
        change Z'.instructions[HY.endpoint.instructions.length]? = some (.absorb f)
        rw [secW.2.2.2.2,Wsteps,regularSteps]
        simp only [f,Y,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self,
          List.cons_append,List.nil_append,List.getElem?_cons_zero]
      have jVal : jZ.val = Y.d+1 := by
        change iJ.val = Y.d+1
        rw [iJval]
        exact val
      have read := (prior.trans secW.2.2.2.1).stored f stored jZ jVal (V.input y) (Vh.inside hy)
      rw [Endpoint.inputAt_trans prior secW.2.2.2.1,Function.comp_apply] at read
      rw [← eqSlot,Vh.values jZ y hy,read,center]
    · have sample (a : ℕ) : Rq.width.current U'
          (U'.inputAt D (Rq.augmented.2.2.2.1.trans V.earlier) (D.anchors.point a)) =
            centerScale D iD nzD l a := by
        have q' := scale a
        rw [LiftRequest.referenceTransverse,mode,Transverse.power,power,pow_one] at q'
        rw [Endpoint.inputAt_trans Rq.augmented.2.2.2.1 V.earlier,Function.comp_apply,sameScale]
        exact q'
      intro y hy
      have read := root_width_identity (Rq.augmented.2.2.2.1.trans V.earlier) Rq.width pure iD nzD l h.2.2.2.1
        sample y hy
      rwa [Endpoint.inputAt_trans Rq.augmented.2.2.2.1 V.earlier,Function.comp_apply] at read

#print axioms projected.closed_bounded_request

end Hilbert16.CleanRoom.InductionCases
