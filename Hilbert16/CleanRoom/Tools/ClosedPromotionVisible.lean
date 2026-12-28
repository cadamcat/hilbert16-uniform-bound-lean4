import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalCounts
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftOpenSelect
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixResidual
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.PromotionResponse
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.ThicknessEquation
import Hilbert16.CleanRoom.Tools.ClosedCount
import Hilbert16.CleanRoom.Tools.ClosedMatchedPrefix
import Hilbert16.CleanRoom.Tools.ClosedReaders
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.PromotionAxisUniform
import Hilbert16.CleanRoom.Tools.PromotionBoundaryProfiles
import Hilbert16.CleanRoom.Tools.PromotionCalibratedVisible
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionCutAssembly
import Hilbert16.CleanRoom.Tools.PromotionEventualUnit
import Hilbert16.CleanRoom.Tools.PromotionFinalMonomial
import Hilbert16.CleanRoom.Tools.PromotionLiftOrdinary
import Hilbert16.CleanRoom.Tools.PromotionOrdinaryNormalization
import Hilbert16.CleanRoom.Tools.PromotionOrdinaryTaylorRead
import Hilbert16.CleanRoom.Tools.PromotionPhysicalBack
import Hilbert16.CleanRoom.Tools.PromotionPhysicalBeforeCut
import Hilbert16.CleanRoom.Tools.PromotionPhysicalCosts
import Hilbert16.CleanRoom.Tools.PromotionPhysicalLiterals
import Hilbert16.CleanRoom.Tools.PromotionSuffixMonomial
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RestrictionCofinalReplay
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Tools.RestrictionReplayFields
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.FlagSequences.ExponentTransport
/-! # The calibrated promotion over the physical section on a closed start

The physical prefix is replayed on the closed start of the request, which
stores no new name. The request and its correction are then those of the
calibrated promotion, and the field list has a nonzero unit at the corrected
physical hits. Source: `05-elimination.tex:383–401,439–493,836–869,984–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set LiftRequest Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

section positive

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y U I₀ I J D E K : Endpoint source} {z : Fin Y.n}
  {C : Segment K J D} {L : Layout C e r}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- The uniform directional bound from the actual ordinary inputs, for a
request whose start keeps the number of names, establishes positivity on the completed ambient field list before
its anchors are corrected. The cofinal real map comparison of the
retested physical prefix suffices on these ordinary continuations. -/
theorem positive_of_ordinary_axis_bound_of_count
    (calculus : Packages.FormulaPacketClosure source) (R : LiftRequest U I L)
    (i : Fin (X.d+1)) (p : ℕ)
    (axisH : axis X i p Y z) (prior : Y.Earlier U)
    (B : Segment X X U) (plain : B.Plain) (hits : B.Hits)
    (G : Segment X I₀ I) (V : Segment U I E) (retain : V.retention = R.retention)
    (count : U.d = I.d)
    (ins : V.retention.sameInsertion G.retention) (reads : V.InitialReadings)
    (maps : V.retention.AlongFree (fun x => G.input x = B.input (V.retention.project x)))
    {d a : ℕ} {c : Space a} {q : Promotion a I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d c q ξ)
    (bound : ∃ K : ℝ, 0 < K ∧ ∀ (Z : Endpoint source) (tail : E.Earlier Z), tail.fixedFree →
      ∀ᶠ a in atTop,
        |(Y.slots (Fin.last Y.d)).value (Y.inputAt U prior (V.input (E.inputAt Z tail (Z.anchors.point a))))| ≤
          K * (R.currentPower (V.earlier.trans tail) a)^p) :
    ∃ (nz : ¬ (X.slots i).core.tree.array.IsZero) (j : Fin (E.d+1)), j.val = i.val ∧
      ∃ ok : (E.history.packet (.mul (.base j) (.monomial
        (-((G.extend V.suffix).axisExponent i p nz (R.width.exponent ∘ Fin.cast V.sameFlag.symm)))))).isSome,
        ((E.history.packet (.mul (.base j) (.monomial
          (-((G.extend V.suffix).axisExponent i p nz (R.width.exponent ∘ Fin.cast V.sameFlag.symm)))))).get ok).Positive := by
  let W := G.extend V.suffix
  obtain ⟨nz,factor⟩ := axis_factor_on_chart axisH
  let j := V.outputSlot (B.outputSlot i hits.slots) (V.retention.d_le.trans V.earlier.d_le)
  have name : j.val = i.val := by
    change (V.retention.slot (B.outputSlot i hits.slots)).val = i.val
    rw [retain,R.retention.slot_eq_cast count,Fin.val_cast,Segment.outputSlot,plain.1]
    rfl
  refine ⟨nz,j,name,?_⟩
  have positions := Segment.replay_positions B G V plain ins
  have comparison (Z : Endpoint source) (tail : E.Earlier Z) :
      ∀ᶠ a in atTop,
        W.input (E.inputAt Z tail (Z.anchors.point a)) = B.input (V.input (E.inputAt Z tail (Z.anchors.point a))) := by
    filter_upwards [maps.on_earlier (V.earlier.trans tail) Z.anchors] with a ha
    let x := E.inputAt Z tail (Z.anchors.point a)
    have hx := tail.inside _ (Z.anchors.admissible a)
    have admitted := (reads _ hx).1
    have free : V.retention.FreeAdmitted (I.inputAt Z (V.earlier.trans tail) (Z.anchors.point a)) := by
      rw [Endpoint.inputAt_trans,Function.comp_apply]
      exact ((U.field.core.real_domain_product _).mp admitted).2
    have eq := (ha free).self_of_nhds
    rw [Segment.extend_input,Function.comp_apply]
    rw [Endpoint.inputAt_trans,Function.comp_apply] at eq
    exact eq
  have current (Z : Endpoint source) (tail : E.Earlier Z) (_ : tail.fixedFree) :
      ∀ᶠ a in atTop, ∀ i,
        let x := E.inputAt Z tail (Z.anchors.point a)
        E.field.scale x (W.oldNode i) = X.field.scale (W.input x) i := by
    filter_upwards [comparison Z tail] with a ha i
    let x := E.inputAt Z tail (Z.anchors.point a)
    have hx := tail.inside _ (Z.anchors.admissible a)
    obtain ⟨h,scale⟩ := V.earlier.current
    have read := scale x hx (V.oldNode (B.oldNode i))
    change I.field.scale (V.atStart x) (Fin.cast h (V.oldNode (B.oldNode i))) = _ at read
    change I.field.scale (V.atStart x) (V.retention.node (B.oldNode i)) = _ at read
    change E.field.scale x (W.oldNode i) = X.field.scale (W.input x) i
    rw [positions.1,← read,(reads _ hx).2.1,ha,hits.current _ (reads _ hx).1]
  obtain ⟨K,hK,normBound⟩ := bound
  have taylor (Z : Endpoint source) (tail : E.Earlier Z) (fixed : tail.fixedFree) :
      ∀ᶠ a in atTop,
        let x := E.inputAt Z tail (Z.anchors.point a)
        |(E.slots j).value x| ≤ K * monomialValue X.field (exponentCoordinates X.m (X.firstExponent i nz))
          (W.input x) * (R.currentPower (V.earlier.trans tail) a)^p := by
    filter_upwards [normBound Z tail fixed,comparison Z tail] with a hb ha
    let x := E.inputAt Z tail (Z.anchors.point a)
    have hx := tail.inside _ (Z.anchors.admissible a)
    have adm := (reads _ hx).1
    let s := B.outputSlot i hits.slots
    have slot := V.earlier.slot (V.retention.slot s) j rfl x hx
    change (E.slots j).value x = (I.slots (V.retention.slot s)).value (V.atStart x) at slot
    rw [(reads x hx).2.2 s] at slot
    have scalar := hits.values i (V.input x) adm
    change (U.slots s).value (V.input x) = _ at scalar
    rw [scalar] at slot
    have arg := factor (Y.inputAt U prior (V.input x)) (prior.inside _ adm)
    have map : X.inputAt Y axisH.1 (Y.inputAt U prior (V.input x)) = B.input (V.input x) := by
      exact (congrFun (Endpoint.inputAt_trans axisH.1 prior) (V.input x)).symm.trans
        (congrFun plain.input (V.input x)).symm
    change W.input x = B.input (V.input x) at ha
    rw [map,← ha] at arg
    rw [← ha] at slot
    change |(E.slots j).value x| ≤ K * monomialValue X.field
      (exponentCoordinates X.m (X.firstExponent i nz)) (W.input x) *
      (R.currentPower (V.earlier.trans tail) a)^p
    have monPos : 0 < monomialValue X.field
        (exponentCoordinates X.m (X.firstExponent i nz)) (W.input x) := Real.exp_pos _
    rw [slot,arg,abs_mul,abs_of_pos monPos]
    change |(Y.slots (Fin.last Y.d)).value (Y.inputAt U prior (V.input x))| ≤ _ at hb
    calc
      _ ≤ monomialValue X.field _ (W.input x) * (K * (R.currentPower (V.earlier.trans tail) a)^p) :=
        mul_le_mul_of_nonneg_left hb monPos.le
      _ = _ := by ring
  obtain ⟨M,hM,uniform⟩ := axis_normalization_of_suffix_taylor calculus R W i p current j V.earlier V.sameFlag nz mode K hK taylor
  exact E.positive_normalization_of_suffix_bound calculus j
    (W.axisExponent i p nz (R.width.exponent ∘ Fin.cast V.sameFlag.symm)) M hM uniform

end positive

section visible

variable {T : Type} {m n k r order accuracy member : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y W J₀ Z₀ I J D : Endpoint source} {z : Fin Y.n}

private theorem extend_neg {m M : ℕ} (f : Fin m ↪o Fin M) (γ : Space m) :
    extendScaleCoefficient f (-γ) = -extendScaleCoefficient f γ := by
  funext j
  change extendScaleCoefficient f (-γ) j = -(extendScaleCoefficient f γ j)
  by_cases h : j ∈ range f
  · obtain ⟨i,rfl⟩ := h
    rw [extendScaleCoefficient_old,extendScaleCoefficient_old]
    rfl
  · rw [extendScaleCoefficient_new _ _ _ h,extendScaleCoefficient_new _ _ _ h,neg_zero]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- A calibrated promotion over the actual physical section, on a closed start
without quiet stores, at the selected lower member's prescribed tolerance, has the full visible
output in the original coordinates. -/
theorem visible_of_calibrated_physical_axis_closed
    (calculus : Packages.FormulaPacketClosure source)
    (i : Fin (X.d+1)) (p l : ℕ) (large : 1 < p) (lpos : 0 < l)
    (multiple : ∀ t, 1 ≤ t → t ≤ p → t ∣ l)
    (idx : ℕ → ℕ) (wPhysical : ℕ → ℝ) (small : Tendsto wPhysical atTop (𝓝 0))
    (nzX : ¬ (X.slots i).core.tree.array.IsZero)
    {cLimit : ℝ} (hLimit : cLimit ≠ 0)
    (lim : Tendsto (fun a => (X.samples i (idx a) / X.leadingSize i nzX (idx a)) /
      wPhysical a^p) atTop (𝓝 cLimit))
    {BW : PacketRegimeWitness W.field.core} (HW : StageHistory source W.slots BW)
    {BZ : PacketRegimeWitness Z₀.field.core} (HZ : StageHistory source Z₀.slots BZ)
    {C : Segment HZ.endpoint J D} {L : Layout C 1 r} (R : LiftRequest HW.endpoint I L)
    (physical : W.Earlier HW.endpoint) (physicalInput : W.inputAt HW.endpoint physical = id)
    (sect : SectionOf W J₀) (pick : J₀.Earlier Z₀) (tail : List Instruction)
    (tailSteps : Z₀.instructions = J₀.instructions ++ tail) (only : ∀ c ∈ tail, c = .select)
    (axisH : axis X i p Y z) (b : Space J₀.n) (guess : Space 1) (dim : Y.n = J₀.n+1)
    (j : Fin (Z₀.d+1)) (slot : j.val = Y.d+1) (start : Y.Earlier W)
    (stores : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
      Replacement.regular b guess 0 ((PacketFormula.deriv (Fin.last J₀.n))^[p-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (J₀.n+1) Y.m Y.k)))
    (adjusted : HW.endpoint.instructions = W.instructions ++ [.select,.select,.adjust])
    (B : Segment X X HW.endpoint) (bh : B.Hits) (plain : B.Plain)
    (firstActive : 0 < B.shape.length) (structural : ∀ c ∈ B.changes, c.Structural)
    (s : ℕ → ℕ) (hs : StrictMono s) (clock : B.index = idx ∘ s)
    (widthRef : ∀ a, HW.endpoint.anchors.point a R.center.transverseIndex = wPhysical (s a))
    {d a : ℕ} {c : Space a} {q : Promotion a I.m I.k} {ξ : Fin 1}
    (recipe : R.retention.Closed R.clock) (quiet : R.retention.NoQuietStores) (mode : R.mode = .promotion d c q ξ) {old : Powers}
    (moderateR : R.Moderate old order) (schur : R.SchurAt old (max order 2+1) member)
    (threshold : promotionThreshold old order ≤ member)
    (cal : R.Calibrated) (calAt : R.CalibratedAt (promotionThreshold old order+accuracy))
    (ch : C.Hits) (w : StageWidth J)
    (width : ∀ x ∈ J.field.core.realDomain,
      w.current J x = R.width.current I (I.inputAt J R.augmented.2.2.2.1 x))
    (field : ∀ x ∈ D.field.core.realDomain,
      0 < w.current J (C.atStart x) ∧ |(D.slots (C.outputSlot j ch.slots)).value x| ≤
        (w.current J (C.atStart x)) ^ (1*(2*l))) : VisibleOutput X i := by
  have enlarged : HW.endpoint.n+HW.endpoint.k < I.n+I.k := by
    have outside := (L.added (L.exogenous 0)).mp (.inr (Set.mem_range_self 0))
    have added : HZ.endpoint.n+HZ.endpoint.k < J.n+J.k := by
      simpa only [Fintype.card_fin] using Fintype.card_lt_of_injective_not_surjective _
        C.retention.position_injective (fun surj => outside (surj (L.exogenous 0)))
    have h₁ := R.center.1
    have h₂ := R.center.2.1
    have h₃ := R.augmented.1
    have h₄ := R.augmented.2.1
    omega
  have oldDim : X.n = HW.endpoint.n := axisH.2.1.symm.trans (dim.trans sect.1.symm)
  have promoted : R.mode.promoted = 1 := by rw [mode]; rfl
  have literalCount : HW.endpoint.d = I.d := recipe.count quiet
  obtain ⟨here, pairs⟩ : R.retention.FrontStage R.clock ∧
      Retention.ClosedPairs R.retention R.clock true true HW.endpoint.path I.path := by
    rcases recipe.unchanged_or_stage with ⟨same, _, _⟩ | ⟨here, pairs⟩
    · exfalso
      have e1 := congrArg Endpoint.n same
      have e2 := congrArg Endpoint.k same
      omega
    · exact ⟨here, pairs⟩
  obtain ⟨I₀,G,ordinary,ins,struct,active,keepOrd,added,gclock,gmap,gliteral,gClosed,gQuiet⟩ :=
    closed_matched_physical_prefix B plain structural firstActive oldDim R.retention R.clock here pairs quiet
  have keep := G.physical_keeps_added ins.2.2.1 struct keepOrd
  obtain ⟨back,backRead,backBound⟩ := physical_back_reading axisH b guess dim sect.1 start HW physical physicalInput stores
  have backRead' : ∀ x ∈ HW.endpoint.field.core.realDomain, back (B.input x) = HW.endpoint.field.ordinaryInput x := by
    intro x hx
    rw [plain.input]
    exact backRead x hx
  have backBound' : ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop,
      DifferentiableAt ℝ back (X.anchors.point (B.index i)) ∧ ‖fderiv ℝ back (X.anchors.point (B.index i))‖ ≤ K := by
    obtain ⟨K,hK,bound⟩ := backBound
    refine ⟨K,hK,?_⟩
    filter_upwards [bound] with i hi
    change DifferentiableAt ℝ back (X.inputAt HW.endpoint B.earlier (HW.endpoint.anchors.point i)) ∧
      ‖fderiv ℝ back (X.inputAt HW.endpoint B.earlier (HW.endpoint.anchors.point i))‖ ≤ K at hi
    rwa [← show B.atStart = X.inputAt HW.endpoint B.earlier from rfl,← plain.input,bh.exact_hit] at hi
  have result := R.corrected_promotion_ordinary_full (precision := p) calculus promoted moderateR schur threshold cal calAt
  apply Reached.elim result
  intro Z hZ
  obtain ⟨V,M,profile,keeps,correction,invariant,bounds,stored,liftRoom,moderate,E,V₀,O,after,time,comparison,proj,selected,same,reads,retain,clock₀,equation,retains,lower,inputs,track,_,admitted,τ,values⟩ := hZ
  have bound := ordinary_promotion_taylor_read calculus HW HZ physical physicalInput R sect pick tail tailSteps only
    axisH large le_rfl b guess dim slot start stores lpos multiple V₀.earlier time comparison proj mode equation lower inputs track admitted ch w width field
  have prior : Y.Earlier HW.endpoint := start.trans physical
  have retainedBound : ∃ K : ℝ, 0 < K ∧ ∀ (Z : Endpoint source) (h : E.Earlier Z), h.fixedFree →
      ∀ᶠ a in atTop, |(Y.slots (Fin.last Y.d)).value (Y.inputAt HW.endpoint prior (V₀.input (E.inputAt Z h (Z.anchors.point a))))| ≤
        K * (R.currentPower (V₀.earlier.trans h) a)^p := by
    obtain ⟨K,hK,all⟩ := bound
    refine ⟨K,hK,fun Z h fixed => ?_⟩
    filter_upwards [all Z h fixed] with i hi
    have read : Y.inputAt HW.endpoint prior (V₀.input (E.inputAt Z h (Z.anchors.point i))) =
        Y.inputAt W start (R.retention.project (I.inputAt Z (V₀.earlier.trans h) (Z.anchors.point i))) := by
      rw [Endpoint.inputAt_trans start physical,Function.comp_apply,physicalInput,id_eq,Segment.input,retain,Endpoint.inputAt_trans V₀.earlier h]
      rfl
    rwa [read]
  have ins₀ : V₀.retention.sameInsertion G.retention := by rw [retain]; exact ins
  have map₀ : V₀.retention.AlongFree (fun x => G.input x = B.input (V₀.retention.project x)) := by rwa [retain]
  obtain ⟨nz,j₀,jVal,ok,pos⟩ := positive_of_ordinary_axis_bound_of_count calculus R i p axisH prior B plain bh G V₀ retain literalCount ins₀ reads map₀ mode retainedBound
  have retainV := selected.2.1.1
  have clockV := selected.2.1.2.1
  let ν := R.width.exponent ∘ Fin.cast V.sameFlag.symm
  let ν₀ := R.width.exponent ∘ Fin.cast V₀.sameFlag.symm
  have sameExp : HEq ν₀ ν := by obtain ⟨_,_,rfl⟩ := same; rfl
  let j' : Fin (Z.d+1) := ⟨i.val,by have := bh.slots; have := correction.1.1.slots; have := i.isLt; omega⟩
  obtain ⟨ok',pos'⟩ := positive_axis_exponent_after_correction i p (G.extend V₀.suffix) (G.extend V.suffix) same rfl j₀ j' jVal ν₀ ν sameExp nz ok pos
  let s' := s ∘ V.index
  have hs' : StrictMono s' := hs.comp correction.1.1.strict
  have time' (i : ℕ) : B.index (V.index i) = idx (s' i) := congrFun clock (V.index i)
  have signed : R.PromotionEquation V₀.earlier q.sign := by
    unfold LiftRequest.openingEquation at equation
    rwa [mode] at equation
  obtain ⟨v,hv,ratio⟩ := R.final_monomial_ratio V calculus mode (signed.extend after) retainV correction.1.1
  have ratio' : Tendsto (fun i => monomialValue Z.field ν (Z.anchors.point i) / wPhysical (s' i)) atTop (𝓝 v) := by
    refine ratio.congr fun i => ?_
    rw [widthRef]
    rfl
  have insV : V.retention.sameInsertion G.retention := by rw [retainV]; exact ins
  have nameG (i : Fin (X.d+1)) : (G.retention.slot i).val = i.val := by
    rw [G.retention.slot_eq_cast (gClosed.count gQuiet),Fin.val_cast]
  have nameV (i : Fin (HW.endpoint.d+1)) : (V.retention.slot i).val = i.val := by
    rw [retainV,R.retention.slot_eq_cast literalCount,Fin.val_cast]
  have slots (i : Fin (X.d+1)) : (G.retention.slot i).val =
      (V.retention.slot (B.outputSlot i bh.slots)).val := by
    rw [nameG,nameV,Segment.outputSlot,plain.1] <;> rfl
  have equalNZ : nzX = nz := Subsingleton.elim _ _
  subst nzX
  have unit := axis_unit_before_physical_cut B G V calculus i p bh correction.1.1 plain insV nz ν
    (idx ∘ s') (wPhysical ∘ s') time' hLimit (lim.comp hs'.tendsto_atTop) hv ratio' j'
    (by change i.val = _; rw [← slots,nameG]) ok' pos'
  obtain ⟨tick,kept⟩ := keeps
  have mono : StrictMono tick := by
    obtain ⟨_,_,_,_,strict,_,_,_,_,_,_⟩ := kept
    exact strict
  have scale := R.alignedTransverse kept
  have refClock (i : ℕ) : V.index i = R.clock (R.referenceIndex (tick i)) := by
    change V.clock (I.indexAt Z V.earlier i) = _
    rw [clockV]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,index⟩ := kept
    rw [index]
  have exactPhysical : ∀ᶠ i in atTop, R.physicalWidth (R.referenceIndex (tick i)) = wPhysical (s' i) := by
    filter_upwards [mono.tendsto_atTop.eventually (R.referenceIndex_strictMono.tendsto_atTop.eventually R.starts.project_anchors)] with i hi
    have read := congrFun hi R.center.transverseIndex
    rw [R.retention.project_eq,coordinateSelector_apply,R.position_transverse] at read
    change R.physicalWidth (R.referenceIndex (tick i)) = HW.endpoint.anchors.point (R.clock (R.referenceIndex (tick i))) R.center.transverseIndex at read
    rw [← refClock,widthRef] at read
    exact read
  have power : ∀ᶠ i in atTop, |wPhysical (s' i)|^2 ≤ V.hitScale R.ambientReferenceTransverse i := by
    change ∀ᶠ i in atTop, |wPhysical (s' i)|^2 ≤ (R.ambientReferenceTransverse ∘ I.indexAt Z V.earlier) i
    rw [scale]
    filter_upwards [mono.tendsto_atTop.eventually (R.physical_width_cost calculus mode cal),exactPhysical] with i hi he
    rw [he] at hi
    exact hi
  obtain ⟨units,decay⟩ := R.reference_scale calculus
  have localUnits : ∀ᶠ i in atTop, 0 < V.hitScale R.ambientReferenceTransverse i ∧ V.hitScale R.ambientReferenceTransverse i ≤ 1 := by
    change ∀ᶠ i in atTop, 0 < (R.ambientReferenceTransverse ∘ I.indexAt Z V.earlier) i ∧
      (R.ambientReferenceTransverse ∘ I.indexAt Z V.earlier) i ≤ 1
    rw [scale]
    exact mono.tendsto_atTop.eventually units
  have localDecay : Tendsto (V.hitScale R.ambientReferenceTransverse) atTop (𝓝 0) := by
    change Tendsto (R.ambientReferenceTransverse ∘ I.indexAt Z V.earlier) atTop (𝓝 0)
    rw [scale]
    exact decay.comp mono.tendsto_atTop
  obtain ⟨f,perm,rest,reorder,shape,pair⟩ := selected.2.1.split_shape
  have nonempty : 0 < V.shape.length := by
    have h := (reorder.counts f).2.2
    rw [shape,List.length_append]
    omega
  obtain ⟨nz',literal⟩ := physical_prefix_literals B axisH b guess stores adjusted
  have lit : G.literalFactors = [-extendScaleCoefficient G.retention.node (exponentCoordinates X.m (X.firstExponent i nz))] := by
    rw [gliteral,literal,List.map_singleton,extend_neg]
  have mapV : V.retention.AlongFree (fun x => G.input x = B.input (V.retention.project x)) := by rwa [retainV]
  have clockG : ∀ᶠ i in atTop, G.index i = B.index (V.clock i) := by rwa [clockV]
  have addedV : ∀ j ∉ range V.retention.position, ∃ l ∉ range G.retention.position,
      Change.preserves G.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j) := by rwa [retainV]
  have paid := (V.chargesAtHits_iff R.ambientReferenceTransverse).mpr moderate
  have physicalLimit : Tendsto (fun a => (X.samples i (B.index (V.index a)) /
      X.leadingSize i nz (B.index (V.index a))) / (wPhysical ∘ s') a^p) atTop (𝓝 cLimit) := by
    refine (lim.comp hs'.tendsto_atTop).congr fun a => ?_
    rw [time']
    rfl
  exact visible_after_axis_cut B G V M calculus i p (by omega) bh plain active struct ordinary oldDim
    B.sameFree insV slots keep addedV mapV clockG back backRead' backBound' correction.1 stored nonempty
    R.ambientReferenceTransverse invariant bounds paid localUnits localDecay (wPhysical ∘ s')
    (small.comp hs'.tendsto_atTop) 2 power nz hLimit physicalLimit lit j' (nameG i).symm unit

end visible

#print axioms positive_of_ordinary_axis_bound_of_count
#print axioms visible_of_calibrated_physical_axis_closed

end Hilbert16.CleanRoom.InductionCases
