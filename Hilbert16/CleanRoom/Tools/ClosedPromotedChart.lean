import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.BackgroundClosure
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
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
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotionResponse
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.ThicknessEquation
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.BoundedPhysicalCosts
import Hilbert16.CleanRoom.Tools.BoundedVisibleMode
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedCharges
import Hilbert16.CleanRoom.Tools.ClosedCount
import Hilbert16.CleanRoom.Tools.ClosedMatchedPrefix
import Hilbert16.CleanRoom.Tools.ClosedPromotedLift
import Hilbert16.CleanRoom.Tools.ClosedPromotionVisible
import Hilbert16.CleanRoom.Tools.ClosedReaders
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CopiedStartRoom
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.HitControl
import Hilbert16.CleanRoom.Tools.OutputNear
import Hilbert16.CleanRoom.Tools.PhysicalCorrectedDisplacement
import Hilbert16.CleanRoom.Tools.PhysicalLiftCalibration
import Hilbert16.CleanRoom.Tools.PhysicalWidthControl
import Hilbert16.CleanRoom.Tools.PlainPrefixVisible
import Hilbert16.CleanRoom.Tools.PlainTerminalProfile
import Hilbert16.CleanRoom.Tools.PrefixWidthTransfer
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionEventualUnit
import Hilbert16.CleanRoom.Tools.PromotionFinalMonomial
import Hilbert16.CleanRoom.Tools.PromotionFinalOrders
import Hilbert16.CleanRoom.Tools.PromotionFinalRoom
import Hilbert16.CleanRoom.Tools.PromotionLiftOrdinary
import Hilbert16.CleanRoom.Tools.PromotionOrdinaryTaylorRead
import Hilbert16.CleanRoom.Tools.PromotionPhysicalBeforeCut
import Hilbert16.CleanRoom.Tools.PromotionPhysicalCosts
import Hilbert16.CleanRoom.Tools.PromotionSuffixMonomial
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RegularCenterCoordinate
import Hilbert16.CleanRoom.Tools.RegularPrefixReceipt
import Hilbert16.CleanRoom.Tools.RestrictionCofinalReplay
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.StartRoomWith
import Hilbert16.CleanRoom.Tools.StoredStartRecords
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.Tools.VisibleChartAssembly
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.FlagSequences.ExponentTransport
/-! # The promoted lift on a closed start: the visible chart

The structural prefix is a visible prefix of the original scalar. The lift of
the calibrated promotion on the closed start is a visible prefix of its output
slot: it is controlled at every order in the scale of the original samples, of
which a fixed power is below its hit scale; it keeps the room of its start,
read from the start room of the request through its corrected anchors; and it
stores its start. The two compose on the front stage of the closed start, and
the unit at the corrected physical hits survives the composition.
Source: `05-elimination.tex:84–98,233–262,383–401,439–493,627–635,836–869,984–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m k n e r r' : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E Y J D : Endpoint source} {C : Segment Y J D} {V : Segment X I E} {L : Layout C e r}
  {R : LiftRequest X I L} {M : Layout V 0 r'} {ρ : ℕ → ℝ} {old new : Powers} {accuracy : ℕ}

/-- The displacement of the corrected start from the ambient hit, for a request on a
layout with exogenous inputs, whose lift has consumed them. -/
theorem Corrected.ambient_displacement_general (correction : R.Corrected M ρ old new accuracy)
    (chron : R.Chronological V) (kept : J.AnchorsKept D C.earlier)
    (positive : ∀ᶠ a in atTop, 0 < V.hitScale ρ a) :
    ∃ (time : ℕ → ℕ) (K : ℝ), StrictMono time ∧ 0 < K ∧
      (∀ a, I.indexAt E V.earlier a = R.referenceIndex (time a)) ∧
      ∀ᶠ a in atTop,
        R.ambientHit (time a) = I.anchors.point (I.indexAt E V.earlier a) ∧
        V.retention.project (R.ambientHit (time a)) = V.input (E.anchors.point a) ∧
        dist (R.ambientHit (time a)) (V.atStart (E.anchors.point a)) ≤ K * V.hitScale ρ a ^ accuracy := by
  obtain ⟨time,keep,K,hK,record⟩ := correction.records
  obtain ⟨_,_,_,_,strict,_,_,_,_,_,clock⟩ := keep
  have cofinal := strict.tendsto_atTop
  have ambient := cofinal.eventually (R.ambientHit_of_kept kept)
  have exactPhysical := (R.referenceIndex_strictMono.comp strict).tendsto_atTop.eventually R.starts.project_anchors
  refine ⟨time,K,strict,hK,clock,?_⟩
  filter_upwards [ambient,exactPhysical,record,positive] with a ha hp hr pos
  rw [← clock] at ha
  simp only [Function.comp_apply] at hp
  have project : V.retention.project (R.ambientHit (time a)) = V.input (E.anchors.point a) := by
    rw [chron.1,ha,clock,hp,correction.1.1.exact_hit a]
    change X.anchors.point (R.clock (R.referenceIndex (time a))) = X.anchors.point (V.index a)
    rw [Segment.index,chron.2.1,clock]
  refine ⟨ha,project,?_⟩
  rw [dist_comm,dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  by_cases old : j ∈ range V.retention.position
  · obtain ⟨i,rfl⟩ := old
    have read := congrFun project i
    change V.retention.project (R.ambientHit (time a)) i = V.retention.project (V.atStart (E.anchors.point a)) i at read
    rw [V.retention.project_eq] at read
    change R.ambientHit (time a) (V.retention.position i) = V.atStart (E.anchors.point a) (V.retention.position i) at read
    rw [Pi.sub_apply,read,sub_self,norm_zero]
    positivity
  · rcases (M.added j).mpr old with ⟨i,rfl⟩ | ⟨i,_⟩
    · exact (norm_le_pi_norm _ i).trans hr
    · exact Fin.elim0 i

#print axioms Corrected.ambient_displacement_general

/-- The displacement of the corrected start from the anchors of the start, when the
ambient hit is power close to the reference anchor: exact in the retained
coordinates, and power small in the records of the lift. -/
theorem Corrected.anchor_displacement_of_near (correction : R.Corrected M ρ old new accuracy)
    (chron : R.Chronological V) {K' : ℝ} (hK' : 0 < K')
    (near : ∀ᶠ t in atTop, dist (R.ambientHit t) (I.anchors.point (R.referenceIndex t)) ≤
      K' * ρ (R.referenceIndex t) ^ accuracy)
    (positive : ∀ᶠ a in atTop, 0 < V.hitScale ρ a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop,
      V.retention.project (I.anchors.point (I.indexAt E V.earlier a)) =
        V.retention.project (V.atStart (E.anchors.point a)) ∧
      dist (I.anchors.point (I.indexAt E V.earlier a)) (V.atStart (E.anchors.point a)) ≤
        K * V.hitScale ρ a ^ accuracy := by
  obtain ⟨time,keep,K,hK,record⟩ := correction.records
  obtain ⟨_,_,_,_,strict,_,_,_,_,_,clock⟩ := keep
  have exactPhysical := (R.referenceIndex_strictMono.comp strict).tendsto_atTop.eventually R.starts.project_anchors
  have nearT := strict.tendsto_atTop.eventually near
  refine ⟨K + K',by positivity,?_⟩
  filter_upwards [exactPhysical,record,positive,nearT] with a hp hr pos hn
  simp only [Function.comp_apply] at hp hn
  have project : V.retention.project (I.anchors.point (I.indexAt E V.earlier a)) = V.input (E.anchors.point a) := by
    rw [chron.1,clock,hp,correction.1.1.exact_hit a]
    change X.anchors.point (R.clock (R.referenceIndex (time a))) = X.anchors.point (V.index a)
    rw [Segment.index,chron.2.1,clock]
  refine ⟨project,?_⟩
  rw [← clock] at hn
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  by_cases old : j ∈ range V.retention.position
  · obtain ⟨i,rfl⟩ := old
    have read := congrFun project i
    change V.retention.project (I.anchors.point (I.indexAt E V.earlier a)) i =
      V.retention.project (V.atStart (E.anchors.point a)) i at read
    rw [V.retention.project_eq] at read
    change I.anchors.point (I.indexAt E V.earlier a) (V.retention.position i) =
      V.atStart (E.anchors.point a) (V.retention.position i) at read
    rw [Pi.sub_apply,read,sub_self,norm_zero]
    positivity
  · rcases (M.added j).mpr old with ⟨i,rfl⟩ | ⟨i,_⟩
    · have first : ‖I.anchors.point (I.indexAt E V.earlier a) (M.records i) - R.ambientHit (time a) (M.records i)‖ ≤
          K' * V.hitScale ρ a ^ accuracy := by
        rw [← dist_eq_norm,dist_comm]
        exact (dist_le_pi_dist _ _ (M.records i)).trans hn
      have second : ‖R.ambientHit (time a) (M.records i) - V.atStart (E.anchors.point a) (M.records i)‖ ≤
          K * V.hitScale ρ a ^ accuracy := by
        rw [norm_sub_rev]
        exact (norm_le_pi_norm _ i).trans hr
      rw [Pi.sub_apply]
      calc ‖I.anchors.point (I.indexAt E V.earlier a) (M.records i) - V.atStart (E.anchors.point a) (M.records i)‖
          ≤ ‖I.anchors.point (I.indexAt E V.earlier a) (M.records i) - R.ambientHit (time a) (M.records i)‖ +
            ‖R.ambientHit (time a) (M.records i) - V.atStart (E.anchors.point a) (M.records i)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ K' * V.hitScale ρ a ^ accuracy + K * V.hitScale ρ a ^ accuracy := add_le_add first second
        _ = (K + K') * V.hitScale ρ a ^ accuracy := by ring
    · exact Fin.elim0 i

#print axioms Corrected.anchor_displacement_of_near

end Hilbert16.CleanRoom.LiftRequest

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set LiftRequest Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 16000000 in
/-- The promoted lift on a closed start has the visible chart of the original
slot. Source: `05-elimination.tex:84–98,233–262,383–401,439–493,836–869,984–1015`. -/
theorem closedPromotedLiftNear (solved : SolvedRoomCofinal source) : ClosedPromotedLiftNear source := by
  intro calculus X Y W J₀ Z₀ I J D z r order member i p l large lpos multiple idx wPhysical small nzX
    cLimit hLimit lim BW HW BZ HZ C L R physical physicalInput sect pick tail tailSteps only axisH b guess
    dim j slot start stores adjusted B bh plain firstActive structural s hs clock widthRef dd aa cc qq ξ
    recipe quiet mode old moderateR schur threshold cal ch w width field δ run nearRoom
  obtain ⟨σ, c₀, p₀, hc₀, room₀, κ, Lσ, hκ, lowerσ, calAt, near⟩ := nearRoom
  have hp : 0 < p := by omega
  have positiveX : ∀ᶠ a in atTop, X.samples i a ≠ 0 := by
    obtain ⟨K,_,bound⟩ := run.1
    exact bound.mono fun a ha => abs_pos.mp ((pow_pos (δ.positive a) K).trans_le ha)
  have smallX : Tendsto (X.samples i) atTop (𝓝 0) := run.2.2.1.samples_tends_zero hp calculus
  -- the structural prefix is a visible prefix of the original scalar
  have lastIndex : R.center.transverseIndex =
      Fin.castAdd HW.endpoint.k (Fin.cast sect.1.symm (Fin.last J₀.n)) := by
    unfold SectionOf.transverseIndex
    apply congrArg (Fin.castAdd HW.endpoint.k)
    apply Fin.ext
    have e : HW.endpoint.n = HZ.endpoint.n+1 := R.center.1
    have e' : HW.endpoint.n = J₀.n+1 := sect.1
    simp only [Fin.val_cast,Fin.val_last]
    omega
  obtain ⟨receipt⟩ := regular_prefix_receipt B plain bh structural axisH start physical R.center b guess dim
    sect.1 stores [.select,.select,.adjust] adjusted (by
      intro q mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl
      all_goals first | exact Or.inl rfl | exact Or.inr rfl) (by
      intro y hy
      have read := center_coordinate b guess dim axisH.2.2.2.1 start physical stores y hy
      rw [physicalInput,id_eq] at read
      have hwDim : W.n = J₀.n+1 := sect.1
      rw [InputPlace.read,dite_eq_left (by omega : J₀.n < W.n)] at read
      rw [lastIndex]
      exact read)
  have ready := regular_prefix_visible calculus B receipt structural run.2.2.1 hp run.2.2.2.1 positiveX
  -- the promotion on the closed start, as in the visible output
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
  let accuracy := Lσ * p₀ + 1
  have result := R.corrected_promotion_ordinary_full (precision := p) (accuracy := accuracy) calculus promoted
    moderateR schur threshold cal calAt
  apply Reached.elim result
  intro Z hZ
  obtain ⟨V,M,profile,keeps,correction,invariant,bounds,stored,liftRoom,moderate,E,V₀,O,after,time,comparison,
    proj,selected,same,reads,retain,clock₀,equation,retains,lower,inputs,track,exactInputs,admitted,τ,values⟩ := hZ
  have bound := ordinary_promotion_taylor_read_box calculus HW HZ physical physicalInput R sect pick tail tailSteps
    only axisH large le_rfl b guess dim slot start stores lpos multiple V₀.earlier time comparison proj mode equation
    lower inputs track exactInputs admitted ch w width field
  have prior : Y.Earlier HW.endpoint := start.trans physical
  have retainedBound : ∃ K : ℝ, 0 < K ∧ ∀ (Z : Endpoint source) (h : E.Earlier Z), h.fixedFree →
      ∀ᶠ a in atTop, |(Y.slots (Fin.last Y.d)).value (Y.inputAt HW.endpoint prior
        (V₀.input (E.inputAt Z h (Z.anchors.point a))))| ≤
        K * (R.currentPower (V₀.earlier.trans h) a)^p := by
    obtain ⟨K,hK,all⟩ := bound
    refine ⟨K,hK,fun Z h fixed => ?_⟩
    filter_upwards [all Z h fixed] with i hi
    have read : Y.inputAt HW.endpoint prior (V₀.input (E.inputAt Z h (Z.anchors.point i))) =
        Y.inputAt W start (R.retention.project (I.inputAt Z (V₀.earlier.trans h) (Z.anchors.point i))) := by
      rw [Endpoint.inputAt_trans start physical,Function.comp_apply,physicalInput,id_eq,Segment.input,retain,
        Endpoint.inputAt_trans V₀.earlier h]
      rfl
    rwa [read]
  have ins₀ : V₀.retention.sameInsertion G.retention := by rw [retain]; exact ins
  have map₀ : V₀.retention.AlongFree (fun x => G.input x = B.input (V₀.retention.project x)) := by
    rwa [retain]
  obtain ⟨nz,j₀,jVal,ok,pos⟩ := positive_of_ordinary_axis_bound_of_count calculus R i p axisH prior B plain bh
    G V₀ retain literalCount ins₀ reads map₀ mode retainedBound
  have retainV := selected.2.1.1
  have clockV := selected.2.1.2.1
  let ν := R.width.exponent ∘ Fin.cast V.sameFlag.symm
  let ν₀ := R.width.exponent ∘ Fin.cast V₀.sameFlag.symm
  have sameExp : HEq ν₀ ν := by obtain ⟨_,_,rfl⟩ := same; rfl
  let j' : Fin (Z.d+1) := ⟨i.val,by have := bh.slots; have := correction.1.1.slots; have := i.isLt; omega⟩
  obtain ⟨ok',pos'⟩ := positive_axis_exponent_after_correction i p (G.extend V₀.suffix) (G.extend V.suffix)
    same rfl j₀ j' jVal ν₀ ν sameExp nz ok pos
  let s' := s ∘ V.index
  have hs' : StrictMono s' := hs.comp correction.1.1.strict
  have time' (i : ℕ) : B.index (V.index i) = idx (s' i) := congrFun clock (V.index i)
  have signed : R.PromotionEquation V₀.earlier qq.sign := by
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
  obtain ⟨tick,keptM⟩ := keeps
  have mono : StrictMono tick := by
    obtain ⟨_,_,_,_,strict,_,_,_,_,_,_⟩ := keptM
    exact strict
  have scale := R.alignedTransverse keptM
  have refClock (i : ℕ) : V.index i = R.clock (R.referenceIndex (tick i)) := by
    change V.clock (I.indexAt Z V.earlier i) = _
    rw [clockV]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,index⟩ := keptM
    rw [index]
  have exactPhysical : ∀ᶠ i in atTop, R.physicalWidth (R.referenceIndex (tick i)) = wPhysical (s' i) := by
    filter_upwards [mono.tendsto_atTop.eventually
      (R.referenceIndex_strictMono.tendsto_atTop.eventually R.starts.project_anchors)] with i hi
    have read := congrFun hi R.center.transverseIndex
    rw [R.retention.project_eq,coordinateSelector_apply,R.position_transverse] at read
    change R.physicalWidth (R.referenceIndex (tick i)) =
      HW.endpoint.anchors.point (R.clock (R.referenceIndex (tick i))) R.center.transverseIndex at read
    rw [← refClock,widthRef] at read
    exact read
  have power : ∀ᶠ i in atTop, |wPhysical (s' i)|^2 ≤ V.hitScale R.ambientReferenceTransverse i := by
    change ∀ᶠ i in atTop, |wPhysical (s' i)|^2 ≤ (R.ambientReferenceTransverse ∘ I.indexAt Z V.earlier) i
    rw [scale]
    filter_upwards [mono.tendsto_atTop.eventually (R.physical_width_cost calculus mode cal),exactPhysical]
      with i hi he
    rw [he] at hi
    exact hi
  obtain ⟨units,decay⟩ := R.reference_scale calculus
  have localUnits : ∀ᶠ i in atTop, 0 < V.hitScale R.ambientReferenceTransverse i ∧
      V.hitScale R.ambientReferenceTransverse i ≤ 1 := by
    change ∀ᶠ i in atTop, 0 < (R.ambientReferenceTransverse ∘ I.indexAt Z V.earlier) i ∧
      (R.ambientReferenceTransverse ∘ I.indexAt Z V.earlier) i ≤ 1
    rw [scale]
    exact mono.tendsto_atTop.eventually units
  have localDecay : Tendsto (V.hitScale R.ambientReferenceTransverse) atTop (𝓝 0) := by
    change Tendsto (R.ambientReferenceTransverse ∘ I.indexAt Z V.earlier) atTop (𝓝 0)
    rw [scale]
    exact decay.comp mono.tendsto_atTop
  have physicalLimit : Tendsto (fun a => (X.samples i (B.index (V.index a)) /
      X.leadingSize i nz (B.index (V.index a))) / (wPhysical ∘ s') a^p) atTop (𝓝 cLimit) := by
    refine (lim.comp hs'.tendsto_atTop).congr fun a => ?_
    rw [time']
    rfl
  -- the lift is a visible prefix of the output slot of the prefix
  have hitsB := ready.regular.1
  have hitsV := correction.1.1
  obtain ⟨M₁, ok₁, orders⟩ := M.all_orders_from_corrected correction.1 invariant bounds
    (fun Y => Y.near_background_jets) localDecay localUnits
  obtain ⟨_, sampleUnits, samplePower⟩ := original_sample_scale_of_axis_limit i p hp nz
    (fun a => B.index (V.index a)) (bh.strict.comp hitsV.strict) (wPhysical ∘ s')
    (small.comp hs'.tendsto_atTop) hLimit physicalLimit (V.hitScale R.ambientReferenceTransverse) 2 power
  have floor : ∀ᶠ a in atTop,
      0 < V.hitScale (fun a => min 1 |HW.endpoint.samples (B.outputSlot i ready.regular.1.slots) (V.clock a)|) a ∧
      V.hitScale (fun a => min 1 |HW.endpoint.samples (B.outputSlot i ready.regular.1.slots) (V.clock a)|) a ≤ 1 ∧
      0 < V.hitScale R.ambientReferenceTransverse a ∧ V.hitScale R.ambientReferenceTransverse a ≤ 1 ∧
      (V.hitScale (fun a => min 1 |HW.endpoint.samples (B.outputSlot i ready.regular.1.slots) (V.clock a)|) a)^(2+1) ≤
        V.hitScale R.ambientReferenceTransverse a := by
    filter_upwards [sampleUnits, localUnits, samplePower] with a hs hu hw
    change 0 < min 1 |HW.endpoint.samples (B.outputSlot i hitsB.slots) (V.index a)| ∧
      min 1 |HW.endpoint.samples (B.outputSlot i hitsB.slots) (V.index a)| ≤ 1 ∧
      0 < V.hitScale R.ambientReferenceTransverse a ∧ V.hitScale R.ambientReferenceTransverse a ≤ 1 ∧
      (min 1 |HW.endpoint.samples (B.outputSlot i hitsB.slots) (V.index a)|)^(2+1) ≤
        V.hitScale R.ambientReferenceTransverse a
    rw [InductionCases.Segment.samples_hit B hitsB i]
    exact ⟨hs.1, hs.2, hu.1, hu.2, hw⟩
  -- the room of the lift, read from the start room of the request
  obtain ⟨K', hK', near'⟩ := near
  have nearρ : ∀ᶠ t in atTop, dist (R.ambientHit t) (I.anchors.point (R.referenceIndex t)) ≤
      K' * R.ambientReferenceTransverse (R.referenceIndex t) ^ accuracy := by
    filter_upwards [near'] with t ht
    rw [LiftRequest.ambientReferenceTransverse,
      onClock_at R.referenceIndex R.referenceIndex_strictMono.injective]
    exact ht
  obtain ⟨K, hK, moves⟩ :=
    correction.anchor_displacement_of_near selected.2.1.finish hK' nearρ (localUnits.mono fun _ h => h.1)
  have retainedV : ∀ᶠ a in atTop, V.retention.project (I.anchors.point (I.indexAt Z V.earlier a)) =
      V.retention.project (V.atStart (Z.anchors.point a)) := moves.mono fun _ h => h.1
  have nearV : ∀ᶠ a in atTop, dist (I.anchors.point (I.indexAt Z V.earlier a))
      (V.atStart (Z.anchors.point a)) ≤ K * V.hitScale R.ambientReferenceTransverse a ^ accuracy :=
    moves.mono fun _ h => h.2
  have scaleV : ∀ᶠ a in atTop, min κ 1 * V.hitScale R.ambientReferenceTransverse a ^ Lσ ≤
      σ (I.indexAt Z V.earlier a) := by
    filter_upwards [(Endpoint.indexAt_strictMono V.earlier).tendsto_atTop.eventually lowerσ, localUnits]
      with a ha hu
    have pw : V.hitScale R.ambientReferenceTransverse a ^ Lσ ≤ 1 := pow_le_one₀ hu.1.le hu.2
    have pn : 0 ≤ V.hitScale R.ambientReferenceTransverse a ^ Lσ := pow_nonneg hu.1.le _
    refine le_trans (le_min ?_ ?_) ha
    · exact mul_le_one₀ (min_le_right _ _) pn pw
    · exact mul_le_mul_of_nonneg_right (min_le_left _ _) pn
  have roomρ : V.KeepsRoom R.ambientReferenceTransverse := by
    have room₀' := room₀
    rw [← retainV] at room₀'
    exact V.keepsRoom_of_moves liftRoom hc₀ (lt_min hκ one_pos) hK room₀' (L := Lσ) le_rfl nearV
      retainedV scaleV localUnits localDecay
  have resp : V.VisiblePrefix (B.outputSlot i ready.regular.1.slots) M₁ := {
    regular := ok₁
    control := fun order => by
      obtain ⟨D', h⟩ := orders order
      exact ⟨D'.weakenWidth (2+1), h.weakenWidthAtHits floor⟩
    recipe := by rw [retainV, clockV]; exact recipe
    quiet := by rw [retainV]; exact quiet
    room := roomρ.of_power_le (N := 2+1) (floor.mono fun _ h => ⟨h.1.le, h.2.2.2.2⟩)
    stores := stored.storesRecords }
  -- composition on the front stage, with the unit at the end
  let Pr : ∀ D : Endpoint source, Fin (D.d+1) → Prop := fun D j => D.UnitAt j
  have transfer : ∀ {D : Endpoint source} {t : ℕ → ℕ} (ht : StrictMono t) {U : Set (Space D.n)}
      {W : Set (Space D.k)} (cut : Stage.cuttable D.slots U W)
      (points : ∀ a, D.anchors.point (t a) ∈ productSet U W) (j : Fin (D.d+1)),
      Pr D j → Pr (D.selectedCut ht cut points).endpoint j := by
    intro D t ht U W cut points j u
    exact D.selectedCut_unit calculus ht cut points j u
  have jEq : V.outputSlot (B.outputSlot i ready.regular.1.slots) resp.regular.1.slots = j' := by
    apply Fin.ext
    change (V.retention.slot (B.outputSlot i bh.slots)).val = i.val
    rw [← slots i, nameG]
  have atEnd : Pr Z (V.outputSlot (B.outputSlot i ready.regular.1.slots) resp.regular.1.slots) := by
    rw [jEq]
    exact unit
  have hereV : V.retention.FrontStage V.clock := by rw [retainV, clockV]; exact here
  have pairsV : Retention.ClosedPairs V.retention V.clock true true HW.endpoint.path I.path := by
    rw [retainV, clockV]; exact pairs
  obtain ⟨J', D', W', r'', M', pre, _, unitW, _⟩ := composedPrefix_of_retested_response calculus solved
    (replay_backgrounds_along solved) composed_charges_along i ready receipt.active resp hereV pairsV
    positiveX smallX Pr transfer atEnd
  apply J'.reached
  apply D'.reached
  exact ⟨W', r'', M', { toVisiblePrefix := pre, unit := unitW }⟩

/-- The promoted lift with the output bound on the whole domain. -/
theorem closedPromotedLift (solved : SolvedRoomCofinal source) : ClosedPromotedLift source :=
  (closedPromotedLiftNear solved).whole

#print axioms closedPromotedLiftNear
#print axioms closedPromotedLift

end Hilbert16.CleanRoom.InductionCases
