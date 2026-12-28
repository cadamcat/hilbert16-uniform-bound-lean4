import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AdmittedThicknessMember
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.BlockLiteralFactors
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CutPairedReplay
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.DirectPromotionCharges
import Hilbert16.CleanRoom.Tools.InventoryProfile
import Hilbert16.CleanRoom.Tools.MatchedThicknessPrefix
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.ReplayedBlockSegment
import Hilbert16.CleanRoom.Tools.ReplayedLeadingCharges
import Hilbert16.CleanRoom.Tools.ReplayedShapes
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.TraceChangeLift
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The matched regular prefix on a chart which replays the active block

The active block of the thickness is the part of the lower calculation
between its stages at the original chart and at the end of the physical
regular prefix. Its replay on an admitted chart of the first stage, read
through the composite comparison, is the matched prefix of the thickness:
it keeps every added input, its only literal factor is the extended
inverse leading monomial, which is paid on the composite clock, and the
profile of its own inventory agrees with it.
Source: `05-elimination.tex:233–262,264–281,408–423,636–685,870–926`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The replay of the active block on an admitted chart is the matched
prefix of the thickness, given the start of the composite comparison. -/
theorem replayed_thickness_prefix [flag : Retention.StoreFlag] {X U W W' J : Endpoint source} {count : ℕ}
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    (i : Fin (X.d+1)) (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (C₀ : Segment X X U) (plain : C₀.Plain) (hits : C₀.Hits) (dim : U.n = X.n)
    (active : 0 < C₀.shape.length)
    (literal₀ : C₀.literalFactors = [-exponentCoordinates X.m (X.firstExponent i nz)])
    (back : ∃ back : Space (X.n+X.k) → Space U.n,
      (∀ x ∈ U.field.core.realDomain, back (C₀.input x) = U.field.ordinaryInput x) ∧
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ a in atTop,
        DifferentiableAt ℝ back (X.anchors.point (C₀.index a)) ∧
          ‖fderiv ℝ back (X.anchors.point (C₀.index a))‖ ≤ A)
    (Q : Segment X W W') (replayable : ∀ c ∈ Q.changes, c.Replayable)
    (shapes : C₀.shape.length = Q.shape.length)
    (keeps : ∀ a < W.n - X.n, ∀ sh ∈ Q.shape, sh.keeps (.ordinary a) (.ordinary a))
    (size : W.n = W'.n) {v₀ : ℕ → ℕ} (aligned : W.AnchorsKeptAlong W' Q.earlier v₀)
    (paired : Instruction.SelectsBeforeCorrectionsUpToCuts (W'.instructions.drop W.path.length))
    (literal : (W'.instructions.drop W.path.length).flatMap (Instruction.literalExponents W.m) =
      ((U.instructions.drop X.path.length).flatMap (Instruction.literalExponents X.m)).map
        (Hilbert16.FlagSequences.extendScaleCoefficient Q.retention.node))
    (refs : Fin count ↪ Fin (W.n+W.k)) (references : References Q refs)
    (hv₀ : StrictMono v₀)
    (p : Retention W J) {v : ℕ → ℕ} (hv : StrictMono v)
    (adm : p.Admitted ((W.indexAt W' Q.earlier ∘ v₀) ∘ v))
    (w : StageWidth J) (reg : w.Regular J)
    (room : StageWidth.hasRoom w (fun j => p.free (Q.retention.free j)))
    (lower : ∃ N : ℕ, ∀ᶠ c in atTop, w.current J (J.anchors.point c) ^ N ≤
      X.leadingSize i nz (Q.clock (W.indexAt W' Q.earlier (v₀ (v c)))))
    (initial : (Q.retention.compose p).Starts (Q.clock ∘ ((W.indexAt W' Q.earlier ∘ v₀) ∘ v))) :
    Reached source fun K => ∃ (G : Segment X J K) (data : PrefixData J) (pw : ℕ),
      AdmittedThicknessPrefix Q C₀ G p ((W.indexAt W' Q.earlier ∘ v₀) ∘ v) w data refs pw ∧
      G.chargesAtHits (w.current J ∘ J.anchors.point) ∧
      ∃ (out : Retention W' K) (u : ℕ → ℕ), StrictMono u ∧ out.Admitted ((v₀ ∘ v) ∘ u) ∧
        out.sameInsertion p ∧ out.KeepsAddedAt J u ∧ J.indexAt K G.earlier = u ∧
        G.retention = Q.retention.compose p ∧
        (∀ j : Fin (W.d+1), (out.slot (Fin.castLE (Nat.succ_le_succ Q.earlier.d_le) j)).val = (p.slot j).val) ∧
        p.ClosesTo out ((W.indexAt W' Q.earlier ∘ v₀) ∘ v) ((v₀ ∘ v) ∘ u) ∧
        ∃ js, p.Trace out (W'.instructions.drop W.path.length) js := by
  apply Reached.elim (Segment.replay_block_segment Q replayable (aligned.comp hv.tendsto_atTop) paired calculus arrays p
    (hv₀.comp hv) adm initial)
  rintro K ⟨G,out,u,hret,hclock,lengthG,struct,reps,shapeG,replayedG,keepG,moveG,kept,hu,admOut,ins,keepOut,time,slotsOut,litG,
    closedOut,jsOut,traceOut⟩
  apply K.reached
  have leXW : X.n ≤ W.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding Q.retention.ordinary
  have leWJ : W.n ≤ J.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  have leWK : W'.n ≤ K.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding out.ordinary
  have dimG : J.n = K.n := by
    have e := ins.2.2.2
    omega
  have nodeG : ∀ v, G.retention.node v = p.node (Q.retention.node v) := by
    intro v
    rw [hret]
    rfl
  have freeG : ∀ j, G.retention.free j = p.free (Q.retention.free j) := by
    intro j
    rw [hret]
    rfl
  have ordinaryG : ∀ j, G.retention.ordinary j = p.ordinary (Q.retention.ordinary j) := by
    intro j
    rw [hret]
    rfl
  have slotG : ∀ j, G.retention.slot j = p.slot (Q.retention.slot j) := by
    intro j
    rw [hret]
    rfl
  -- the kept positions
  have keepOrd : ∀ a < J.n - X.n, ∀ sh ∈ G.shape, sh.keeps (.ordinary a) (.ordinary a) := by
    intro a ha sh hsh
    by_cases small : a < J.n - W.n
    · exact keepG a small sh hsh
    · have shifted := moveG (a - (J.n - W.n)) (keeps _ (by omega)) sh hsh
      rwa [show J.n - W.n + (a - (J.n - W.n)) = a by omega] at shifted
  have passG : G.retention.Passive := G.initial.passive_block
  have keepAll : ∀ j ∉ range G.retention.position, ∀ sh ∈ G.shape,
      sh.keeps (InputPlace.ofIndex j) (InputPlace.ofIndex j) := by
    intro j outside sh used
    obtain ⟨c,mem,read⟩ := List.mem_filterMap.mp used
    have kind := reps c mem
    induction j using Fin.addCases with
    | left j =>
      have small := (passG.ordinary_not_range j).mp ((Retention.position_ordinary_not_range j).mp outside)
      rw [InputPlace.ofIndex_left]
      exact keepOrd j.val small sh used
    | right j =>
      rw [InputPlace.ofIndex_right]
      cases c <;> simp [Change.shape,Change.Replayable] at read kind
      all_goals subst sh
      · exact Or.inl ⟨j.val,rfl,rfl⟩
      all_goals exact ⟨trivial,rfl⟩
  -- the single literal factor and its charge
  have literalG : ∀ γ ∈ G.literalFactors,
      γ = -Hilbert16.FlagSequences.extendScaleCoefficient G.retention.node
        (exponentCoordinates X.m (X.firstExponent i nz)) := by
    have old : (U.instructions.drop X.path.length).flatMap (Instruction.literalExponents X.m) =
        C₀.literalFactors := by
      rw [Segment.literalFactors,← C₀.expands,
        show X.path.length = X.instructions.length by simp [Endpoint.instructions],List.drop_left]
    rw [litG,literal,old,literal₀]
    intro γ mem
    simp only [List.map_cons,List.map_nil,List.mem_singleton] at mem
    rw [mem,extendScaleCoefficient_neg',extendScaleCoefficient_neg',
      ← extendScaleCoefficient_comp Q.retention.node p.node G.retention.node nodeG]
  let ρ := w.current J ∘ J.anchors.point
  have unit : ∀ᶠ c in atTop, 0 < ρ c ∧ ρ c ≤ 1 := by
    filter_upwards [reg.vanishes.1,reg.vanishes.2.eventually (gt_mem_nhds zero_lt_one)] with a ha hb
    exact ⟨ha,hb.le⟩
  have lowerG : ∃ N : ℕ, ∀ᶠ c in atTop, ρ c ^ N ≤ X.leadingSize i nz (G.clock c) := by
    rw [hclock]
    exact lower
  have charges := G.leading_charges_of_starts Q.initial adm.toReplays.starts nodeG hclock kept i nz
    struct literalG ρ unit lowerG
  -- the profile of the inventory
  let D₀ : PrefixData J := {
    shape := []
    equations := fun _ => []
    arguments := fun _ => []
    generators := ∅
    powers := fun _ => ⟨0,0,fun _ => 0,fun _ => 0,0,0,fun _ => 0⟩
    trial := fun _ => 0
    graphDerivative := fun _ _ => 0
    regularInverse := fun _ => 0
    recordOrder := fun _ => []
    exogenousOrder := fun _ => [] }
  let data := G.inventoryProfile D₀
  have valid : ∀ j c, G.changes[j]? = some c → G.validChange j c := by
    intro j c hc
    have hs := struct c (List.mem_of_getElem? hc)
    cases c <;> first | exact hs.elim | trivial
  obtain ⟨pw,hpw,roomJ⟩ := room
  have roomG : RoomIn J.anchors.point (w.current J ∘ J.anchors.point) pw
      (frozenSlice G.retention.free J.anchors.point) J.field.core.realDomain := by
    have e : (⇑G.retention.free) = fun j => p.free (Q.retention.free j) := funext freeG
    rw [e]
    exact roomJ
  have quiet : G.QuietPrelude Q.changes.length G.changes.length := by
    rw [lengthG]
    exact Segment.QuietPrelude.refl lengthG.symm.le
  have matched : ∃ (g : Retention W' (G.stage Q.changes.length)) (sub : ℕ → ℕ),
      g.Starts sub ∧ HEq g.node p.node ∧ HEq g.free p.free ∧
      ∀ j : Fin (W.d+1), (g.slot (Fin.castLE (Nat.succ_le_succ Q.earlier.d_le) j)).val = (p.slot j).val := by
    have st : G.stage Q.changes.length = K := by
      rw [← lengthG]
      exact G.stage_last
    rw [st]
    exact ⟨out,_,admOut.toReplays.starts,ins.1.symm,ins.2.1.symm,slotsOut⟩
  refine ⟨G,data,pw,{
    dimension := dimG
    ordinary := dim.symm
    free := C₀.sameFree
    structural := struct
    keepOrd := keepOrd
    keep := keepAll
    regular := reg
    kept := kept
    agrees := G.inventoryProfile_agrees calculus D₀
    generators := G.generatorsAt_of_charges data (G.inventoryProfile_generators D₀) charges
    physical := hits
    plain := plain
    active := by rw [shapeG,← shapes]; exact active
    valid := valid
    back := back
    power := hpw
    room := roomG
    quiet := quiet
    clock := hclock
    node := nodeG
    freePosition := freeG
    ordinaryPosition := ordinaryG
    slots := slotG
    matched := matched
    aligned := fun v' hv' => by
      have e : v₀ ∘ v = v' := funext fun a => (Endpoint.indexAt_strictMono Q.earlier).injective (congrFun hv' a)
      rw [← e]
      exact aligned.comp hv.tendsto_atTop
    start := adm.toReplays.starts
    initialClock := ⟨v₀ ∘ v,hv₀.comp hv,rfl⟩
    references := references
    shapes := by
      rw [List.take_of_length_le (le_of_eq lengthG)]
      exact Shape.Replayed.extended_list p.node p.free replayedG },charges,out,u,hu,admOut,ins,keepOut,time,hret,slotsOut,closedOut,jsOut,traceOut⟩

#print axioms replayed_thickness_prefix

end Hilbert16.CleanRoom
