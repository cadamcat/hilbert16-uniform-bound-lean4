import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonCorrection
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Direction
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FixedUnitPower
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InitialStretch
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StoredTaylorUnit
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.BoundedCoarseFloor
import Hilbert16.CleanRoom.Tools.BoundedExit
import Hilbert16.CleanRoom.Tools.BoundedOrdinaryCoefficients
import Hilbert16.CleanRoom.Tools.CalibratedLiftTaylorReading
import Hilbert16.CleanRoom.Tools.CenterChartCases
import Hilbert16.CleanRoom.Tools.ClosedBoundedCenter
import Hilbert16.CleanRoom.Tools.ClosedBoundedRequest
import Hilbert16.CleanRoom.Tools.ClosedPlainComposition
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CopiedStartRoom
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.OrdinaryLiftPreBound
import Hilbert16.CleanRoom.Tools.OrdinaryNormalizedTransfer
import Hilbert16.CleanRoom.Tools.OrdinaryReplayReceipt
import Hilbert16.CleanRoom.Tools.OrdinaryStoredCalibratedLift
import Hilbert16.CleanRoom.Tools.PhysicalCenterDecay
import Hilbert16.CleanRoom.Tools.PhysicalCenterModerate
import Hilbert16.CleanRoom.Tools.PhysicalCenterWidth
import Hilbert16.CleanRoom.Tools.PhysicalChronologicalEquation
import Hilbert16.CleanRoom.Tools.PhysicalCorrectedDisplacement
import Hilbert16.CleanRoom.Tools.PhysicalCorrectedWidthRatio
import Hilbert16.CleanRoom.Tools.PhysicalReferenceWidthRatio
import Hilbert16.CleanRoom.Tools.PhysicalSampleWidthReading
import Hilbert16.CleanRoom.Tools.PhysicalTaylorNormalization
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RegularPrefixReceipt
import Hilbert16.CleanRoom.Tools.RetestKeepsSlices
import Hilbert16.CleanRoom.Tools.SelectedTaylorReading
import Hilbert16.CleanRoom.Tools.StartRoomAlongWith
import Hilbert16.CleanRoom.Tools.TransverseUnit
import Hilbert16.CleanRoom.Tools.UnboundedResponse
import Hilbert16.CleanRoom.Tools.UnboundedVisible
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The bounded-center lift on a closed start

The calibrated request of a visible center at bounded transverse ratio on the
copy of the response seen from the section is lifted by the common thickness
lift with its ordinary replay and its stored start. The lift starts on a closed
start, reads the differentiated limiting polynomial of the center at the exact
original physical hits, and its hit scale is a power of the original sample
width. Source: `05-elimination.tex:233–262,383–401,750–803`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts Polynomial
open scoped Topology Polynomial

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {origin : RootCertificate P A}
  {X Z I E : Endpoint origin.prepared}

private theorem reached_exists {goal : Endpoint origin.prepared → Prop}
    (h : Reached origin.prepared goal) : ∃ U, goal U := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,data⟩ := h
  exact ⟨_,data⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 20000000 in
/-- The lift of a visible center at bounded transverse ratio whose response has
a closed start: a structural prefix of the original chart, followed by a
regular lift on a closed start which stores its start, with the bounded Taylor
reading of the original slot at its end, its bounds in its own scale, and its
hit scale a power of the original sample width.
Source: `05-elimination.tex:233–262,383–401,750–803`. -/
theorem projected.closed_bounded_lift {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) (high : 1 < p) (order : leadingOrder X i p)
    (S : Segment Z I E) {r₀ : ℕ} {L : Layout S 0 r₀} (resp : S.VisibleResponse j L)
    (positive : ∀ᶠ a in atTop, Z.samples j a ≠ 0)
    (nz : ¬ (E.slots (S.outputSlot j resp.regular.1.slots)).core.tree.array.IsZero)
    (K₀ : ℝ) (hK₀ : 0 < K₀)
    (often : ∃ᶠ a in atTop, |w (S.index a)| ≤ K₀ * centerScale E (S.outputSlot j resp.regular.1.slots) nz l a)
    (calculus : Packages.FormulaPacketClosure origin.prepared) (fixed : ClosedResidualsFixed origin.prepared) :
    ∃ (W' U' D : Endpoint origin.prepared) (C : Segment X X W') (receipt : RegularPrefixReceipt C i p)
      (VV : Segment W' U' D) (r : ℕ) (M : Layout VV 0 r) (ok : M.Regular) (profile : PrefixData U')
      (ρ : ℕ → ℝ),
      (∀ c ∈ C.changes, c.Structural) ∧ (∃ A : List Instruction, (∀ q ∈ A, q ≠ .adjust) ∧ (∃ q ∈ A.head?, ¬ q.Opens) ∧
        W'.instructions.drop X.path.length = A ++ [.select, .adjust]) ∧
      VV.retention.Closed VV.clock ∧ VV.StoredStart ∧
      Nonempty (BoundedTaylorReading D (VV.outputSlot (C.outputSlot i receipt.hits.slots) ok.1.slots) p) ∧
      PrefixInvariant VV profile ρ (p-1) ∧
      M.Bounds (VV.hitScale ρ) (p-1) (profile.powers profile.shape.length) none ∧
      (∀ a, 0 < VV.hitScale ρ a) ∧ Tendsto (VV.hitScale ρ) atTop (𝓝 0) ∧
      (∃ N : ℕ, 0 < N ∧ ∀ᶠ a in atTop,
        (min 1 |X.samples i (C.index (VV.index a))|)^N ≤ VV.hitScale ρ a) ∧ VV.KeepsRoom ρ ∧
      VV.retention.NoQuietStores ∧
      (X.history.chain.cutsKeepSlices → W'.history.chain.cutsKeepSlices ∧ D.history.chain.cutsKeepSlices) ∧
      (∃ (c K : ℝ) (pw : ℕ), 0 < c ∧ 0 < K ∧
        VV.retention.StartRoomAlongWith (U'.indexAt D VV.earlier) (VV.hitScale ρ) c pw ∧
        ∀ᶠ a in atTop, dist (U'.anchors.point (U'.indexAt D VV.earlier a)) (VV.atStart (D.anchors.point a)) ≤
          K * VV.hitScale ρ a ^ (pw+1)) ∧
      (∃ (nzX : ¬ (X.slots i).core.tree.array.IsZero)
        (nzD : ¬ (D.slots (VV.outputSlot (C.outputSlot i receipt.hits.slots) ok.1.slots)).core.tree.array.IsZero)
        (μ : ℕ → ℝ),
        (∀ a, D.leadingSize (VV.outputSlot (C.outputSlot i receipt.hits.slots) ok.1.slots) nzD a =
          X.leadingSize i nzX (C.index (VV.index a)) * μ a ^ p) ∧
        Tendsto (fun a => μ a / VV.hitScale ρ a) atTop (𝓝 1)) ∧
      ∃ zIdx : ℕ → ℕ, StrictMono zIdx ∧ (∀ a, s (zIdx a) = C.index (VV.index a)) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ a in atTop, c * |Z.samples j (zIdx a)| ≤ VV.hitScale ρ a ^ (2*l) := by
  obtain ⟨E',S',L',ok,nz',basePick,u,unit,hbase,ratio,Y,z,prior,v₀,top,γ,axisH,hv₀,nonzero,survives,
    topLimit,limits,W',U',Z',K',D,r,C,V,L₂,R,t,v,floor,Cp,Ch,Cst,prefixReceipt,shapeC,regular,ht,hv,chosen,Cidx,
    Vindex,tick,modeR,power,calibrated,index,scale,moderate,pure,physicalRatio,controlled,kept,trans,closedR,
    cutsW,startR,quietR,Y',z',graph,oldPrior,axisH',physical,eqCenter,retained,centerSlot,centerNZ,centerRead,centerRoot⟩ :=
    h.closed_bounded_request high S resp positive nz K₀ hK₀ often calculus fixed
  have sameY : Y'=Y := by
    obtain ⟨_,_,_,_,_,_,_,one⟩ := axisH
    obtain ⟨_,_,_,_,_,_,_,two⟩ := axisH'
    have h₁ := congrArg List.length one
    have h₂ := congrArg List.length two
    simp [Endpoint.instructions] at h₁ h₂
    exact oldPrior.atStep_length.symm.trans ((congrArg Z.atStep (by omega : Y'.path.length=Y.path.length)).trans prior.atStep_length)
  subst Y'
  have sameZ : z'=z := Fin.ext (by have a := axisH.2.2.2.1; have b := axisH'.2.2.2.1; omega)
  subst z'
  obtain ⟨extra,hExtra,tEq⟩ := chosen
  obtain ⟨fixedData,fixedControl⟩ := controlled (p-1)
  obtain ⟨profile,N,trial,chooseLift⟩ := calibrated_common_thickness_lift_with_ordinary_and_stores origin calculus R
    fixedData (p-1) regular fixedControl calibrated
  obtain ⟨σ, startσ, _, κ, hκ, lowerσ⟩ := startR
  obtain ⟨c₀, p₀, hc₀, room₀⟩ := startσ
  let accuracy := max ((profile.powers 0).availableSource) (max (p+1) (2*l*p₀+1)) + 1
  have precision : (profile.powers 0).availableSource < accuracy := by dsimp [accuracy]; omega
  have large : p < accuracy := by dsimp [accuracy]; omega
  have hacc : 2*l*p₀ + 1 ≤ accuracy := by
    dsimp [accuracy]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans (Nat.le_succ _)
  let ordinaryAccuracy := p+1
  obtain ⟨V',VV,M,keeps,valid,compare,tubes,args,records,paid,invariant,bounds,corrected,ordReceipt,saved,
    liftRoom,liftSlices⟩ :=
    reached_exists (origin := origin) (chooseLift accuracy ordinaryAccuracy)
  let finalRegular := corrected.1
  obtain ⟨time,keepsAt⟩ := keeps
  have timeStrict : StrictMono time := by
    obtain ⟨_,_,_,_,strict,_,_,_,_,_,_⟩ := keepsAt
    exact strict
  have powerMode : R.mode.power=1 := by rw [modeR]; exact power
  have scaleAll : ∀ a, R.referenceWidth a =
      centerScale E' (S'.outputSlot j ok.1.slots) nz' l (t (v a)) := by
    intro a
    have read := scale a
    rwa [LiftRequest.referenceTransverse,powerMode,pow_one] at read
  have aligned : VV.hitScale R.ambientReferenceWidth =
      centerScale E' (S'.outputSlot j ok.1.slots) nz' l ∘ (t ∘ v ∘ time) := by
    rw [Segment.hitScale,R.alignedWidth keepsAt]
    funext a
    exact scaleAll _
  have finalIndex : VV.index = v ∘ time := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,read⟩ := keepsAt
    funext a
    change VV.clock (U'.indexAt V' VV.earlier a) = v (time a)
    rw [compare.1.2.1,tick,id_eq,read,index]
  have positiveV : ∀ a, 0 < VV.hitScale R.ambientReferenceWidth a := by
    rw [aligned]
    exact fun a => centerScale_pos _ _ _ _ _
  have samples : Tendsto (E'.samples (S'.outputSlot j ok.1.slots)) atTop (𝓝 0) := by
    refine (h.center_vanishes.comp ok.1.strict.tendsto_atTop).congr fun a => ?_
    exact (Segment.samples_hit S' ok.1 j a).symm
  have decay : Tendsto (VV.hitScale R.ambientReferenceWidth) atTop (𝓝 0) := by
    rw [aligned]
    exact (centerScale_decay E' _ nz' (unit.strict_of_vanishing nz' samples) h.2.2.2.1).comp
      (ht.comp (hv.comp timeStrict)).tendsto_atTop
  have relative := R.hit_width_from_reference calculus modeR power
    (Eventually.of_forall fun a => by rw [scale]; exact centerScale_pos _ _ _ _ _) physicalRatio
  have widthRatio := corrected.width_ratio_initial calculus compare.1 kept invariant precision powerMode
    relative (Eventually.of_forall positiveV)
  obtain ⟨zNew,first,equation⟩ := compare.1.pure_thickness_equation modeR pure
  have newEquation : ∀ x ∈ V'.field.core.realDomain,
      VV.atStart x R.augmented.transverseIndex = R.width.current U' (VV.atStart x) * x (Fin.castAdd V'.k zNew) := by
    intro x hx
    simpa only [SectionOf.transverseIndex,power,pow_one] using equation x hx
  let clock := Y.indexAt Z oldPrior ∘ S'.index ∘ t
  have hclock := (Endpoint.indexAt_strictMono oldPrior).comp (ok.1.strict.comp ht)
  let selected := extra ∘ v ∘ time
  have selStrict := hExtra.comp (hv.comp timeStrict)
  have topNew : Tendsto (fun a =>
      ambientJet (List.replicate p (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
        (Y.anchors.point (clock (VV.index a)))) atTop (𝓝 top) := by
    refine (topLimit.comp selStrict.tendsto_atTop).congr fun a => ?_
    change ambientJet _ _ (Y.anchors.point (Y.indexAt Z prior (S'.index (basePick (v₀ (selected a)))))) = _
    rw [finalIndex]
    change _ = ambientJet _ _ (Y.anchors.point (Y.indexAt Z oldPrior (S'.index (t (v (time a))))))
    rw [tEq]
    rfl
  have limitsNew (q : ℕ) (hq : q < p) : Tendsto (fun a => (top⁻¹)^q *
      ambientJet (List.replicate q (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
        (Y.anchors.point (clock (VV.index a))) / VV.hitScale R.ambientReferenceWidth a ^ (p-q))
      atTop (𝓝 (((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval u)) := by
    refine ((limits q hq).comp selStrict.tendsto_atTop).congr fun a => ?_
    rw [finalIndex,aligned]
    change _ = (top⁻¹)^q * ambientJet _ _ (Y.anchors.point (Y.indexAt Z oldPrior (S'.index (t (v (time a)))))) /
      centerScale E' (S'.outputSlot j ok.1.slots) nz' l (t (v (time a))) ^ (p-q)
    rw [tEq]
    rfl
  obtain ⟨ν,nz'',nzOriginal,candidate,identity,jets,reading⟩ := calibrated_lift_taylor_reading_with_identity
    axisH high graph C Cp Ch R compare.1
    finalRegular.1 pure calculus clock hclock physical eqCenter retained trans compare.2.1
    (by rw [modeR]; rfl) zNew first large positiveV decay widthRatio newEquation top nonzero γ survives u topNew
    limitsNew
  obtain ⟨Q,pre,tail,reads,retPre,retV,bound⟩ := LiftRequest.OrdinaryReplayReceipt.pre_normalized_bound R
    ordReceipt calculus powerMode pure p l high (by dsimp [ordinaryAccuracy]; omega) h.2.2.2.1 h.2.2.2.2.1 z
    axisH.2.2.1 graph eqCenter retained regular.1 centerSlot centerNZ centerRead centerRoot
  let f : V'.Expression := .mul
    (.base (VV.outputSlot (C.outputSlot i Ch.slots) finalRegular.1.slots)) (.monomial (-ν))
  have bounded := R.normalized_bound_after_correction calculus pure p graph pre tail reads retPre retV bound f identity
  obtain ⟨firstEq,normalizedReading⟩ := reading bounded
  obtain ⟨upper⟩ := prefixReceipt
  obtain ⟨reading'⟩ := normalizedReading
  have lim : Tendsto (fun a => V'.history.value (.mul
      (.base (VV.outputSlot (C.outputSlot i Ch.slots) finalRegular.1.slots)) (.monomial (-ν)))
        (V'.anchors.point a)) atTop (𝓝 ((VisibleCenter.polynomial p top top⁻¹ γ).eval u)) := by
    simpa [ambientJet] using jets 0 (by omega)
  obtain ⟨Nw,hNw,powerWidth⟩ := physical_sample_width_of_limit calculus order (by omega)
    axisH graph C Cp Ch VV finalRegular.1 R.width pure (VV.hitScale R.ambientReferenceWidth)
    positiveV decay widthRatio _ _ identity lim
  have closedV : VV.retention.Closed VV.clock := by
    rw [retV,compare.1.2.1]
    exact closedR
  -- the room of the lift: its start reads about the star room, whose start room is the
  -- room of the response read on the copied start
  have unitsVV : ∀ᶠ a in atTop, 0 < VV.hitScale R.ambientReferenceWidth a ∧
      VV.hitScale R.ambientReferenceWidth a ≤ 1 := by
    filter_upwards [decay.eventually (ge_mem_nhds one_pos)] with a ha
    exact ⟨positiveV a, ha⟩
  obtain ⟨time', K, _, hK, _, moves⟩ :=
    corrected.ambient_displacement compare.1 kept (Eventually.of_forall positiveV)
  have retainedV : ∀ᶠ a in atTop, VV.retention.project (U'.anchors.point (U'.indexAt V' VV.earlier a)) =
      VV.retention.project (VV.atStart (V'.anchors.point a)) := by
    filter_upwards [moves] with a h
    rw [← h.1]
    exact h.2.1
  have nearV : ∀ᶠ a in atTop, dist (U'.anchors.point (U'.indexAt V' VV.earlier a))
      (VV.atStart (V'.anchors.point a)) ≤ K * VV.hitScale R.ambientReferenceWidth a ^ accuracy := by
    filter_upwards [moves] with a h
    rw [← h.1]
    exact h.2.2
  have idxV (a : ℕ) : U'.indexAt V' VV.earlier a = v (time a) := by
    have h := congrFun finalIndex a
    change VV.clock (U'.indexAt V' VV.earlier a) = v (time a) at h
    rwa [compare.1.2.1, tick, id_eq] at h
  have scaleV : ∀ᶠ a in atTop, min κ 1 * VV.hitScale R.ambientReferenceWidth a ^ (2*l) ≤
      σ (U'.indexAt V' VV.earlier a) := by
    filter_upwards [(Endpoint.indexAt_strictMono VV.earlier).tendsto_atTop.eventually lowerσ, unitsVV]
      with a ha hu
    have sEq : VV.hitScale R.ambientReferenceWidth a =
        centerScale E' (S'.outputSlot j ok.1.slots) nz' l (t (U'.indexAt V' VV.earlier a)) := by
      rw [aligned, idxV]
      rfl
    have pw : VV.hitScale R.ambientReferenceWidth a ^ (2*l) ≤ 1 := pow_le_one₀ hu.1.le hu.2
    have pn : 0 ≤ VV.hitScale R.ambientReferenceWidth a ^ (2*l) := pow_nonneg hu.1.le _
    refine le_trans (le_min ?_ ?_) (sEq ▸ ha)
    · exact mul_le_one₀ (min_le_right _ _) pn pw
    · exact mul_le_mul_of_nonneg_right (min_le_left _ _) pn
  have roomV : VV.KeepsRoom R.ambientReferenceWidth := by
    have room₀' := room₀
    rw [← compare.1.1] at room₀'
    exact VV.keepsRoom_of_moves liftRoom hc₀ (lt_min hκ one_pos) hK room₀' (L := 2*l) hacc nearV
      retainedV scaleV unitsVV decay
  -- the start room of the lift along its hits, in its hit scale, with the displacement of the
  -- anchors one power beyond it
  have startV : ∃ (c K : ℝ) (pw : ℕ), 0 < c ∧ 0 < K ∧
      VV.retention.StartRoomAlongWith (U'.indexAt V' VV.earlier) (VV.hitScale R.ambientReferenceWidth) c pw ∧
      ∀ᶠ a in atTop, dist (U'.anchors.point (U'.indexAt V' VV.earlier a)) (VV.atStart (V'.anchors.point a)) ≤
        K * VV.hitScale R.ambientReferenceWidth a ^ (pw+1) := by
    have room₀' := room₀
    rw [← compare.1.1] at room₀'
    refine ⟨c₀ * min κ 1 ^ p₀, K, 2*l*p₀, mul_pos hc₀ (pow_pos (lt_min hκ one_pos) _), hK, ?_, ?_⟩
    · exact Retention.StartRoomWith.along_power (σ := σ) (c := c₀) (power := p₀) room₀' hc₀.le
        (Endpoint.indexAt_strictMono VV.earlier) (lt_min hκ one_pos) (unitsVV.mono fun _ h => h.1.le) scaleV
    · filter_upwards [nearV, unitsVV] with a hn hu
      exact hn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1.le hu.2 hacc) hK.le)
  -- the leading monomial at the end is the original one along the clock times a power of
  -- the width, which is comparable with the hit scale
  let ν₁ : Space V'.m := R.width.exponent ∘ Fin.cast VV.sameFlag.symm
  have expo : exponentCoordinates V'.m
      (V'.firstExponent (VV.outputSlot (C.outputSlot i Ch.slots) finalRegular.1.slots) nz'') =
      Hilbert16.FlagSequences.extendScaleCoefficient VV.oldNodeEmbedding
        (Hilbert16.FlagSequences.extendScaleCoefficient C.oldNodeEmbedding
        (exponentCoordinates X.m (X.firstExponent i nzOriginal))) + p • ν₁ := by
    rw [firstEq, exponentCoordinates_ofCoordinates]
    exact candidate
  have factor := C.leadingSize_factor_two Ch VV finalRegular.1 i nzOriginal nz'' p ν₁ expo
  have mono (a : ℕ) : monomialValue V'.field ν₁ (V'.anchors.point a) =
      R.width.current U' (VV.atStart (V'.anchors.point a)) := by
    rw [Width.current_of_pure pure]
    exact VV.earlier.monomial_back VV.sameFlag.symm _ _ (V'.anchors.admissible a)
  have ratioM : Tendsto (fun a => monomialValue V'.field ν₁ (V'.anchors.point a) /
      VV.hitScale R.ambientReferenceWidth a) atTop (𝓝 1) :=
    widthRatio.congr fun a => by rw [mono a]
  -- the hit scale against the samples of the center
  obtain ⟨Bc,hBc,boundC⟩ := unit_center_bound E' (S'.outputSlot j ok.1.slots) l h.2.2.2.1 unit nz'
  have hzIdx : StrictMono (S'.index ∘ t ∘ v ∘ time) := ok.1.strict.comp (ht.comp (hv.comp timeStrict))
  have sIdx : ∀ a, s ((S'.index ∘ t ∘ v ∘ time) a) = C.index (VV.index a) := by
    intro a
    rw [finalIndex, Cidx]
    rfl
  have lowZ : ∀ᶠ a in atTop, Bc⁻¹ * |Z.samples j ((S'.index ∘ t ∘ v ∘ time) a)| ≤
      VV.hitScale R.ambientReferenceWidth a ^ (2*l) := by
    filter_upwards [(ht.comp (hv.comp timeStrict)).tendsto_atTop.eventually boundC] with a ha
    rw [aligned, inv_mul_le_iff₀ (by linarith)]
    change |Z.samples j (S'.index (t (v (time a))))| ≤
      Bc * centerScale E' (S'.outputSlot j ok.1.slots) nz' l (t (v (time a))) ^ (2*l)
    rw [← Segment.samples_hit S' ok.1 j]
    exact ha
  exact ⟨W',U',V',C,upper,VV,r,M,finalRegular,profile,R.ambientReferenceWidth,Cst,shapeC,closedV,saved,⟨reading'⟩,
    invariant,bounds,positiveV,decay,⟨Nw,hNw,powerWidth⟩,roomV,by rw [compare.1.1]; exact quietR,
    (fun h => ⟨cutsW h, liftSlices (cutsW h) (closedR.cutsKeepSlices (cutsW h))⟩),startV,
    ⟨nzOriginal,nz'',fun a => monomialValue V'.field ν₁ (V'.anchors.point a),factor,ratioM⟩,
    ⟨S'.index ∘ t ∘ v ∘ time,hzIdx,sIdx,Bc⁻¹,inv_pos.mpr (by linarith),lowZ⟩⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The exact mode of the bounded case: the structural prefix and the lift on
its closed start compose to a regular calculation which hits the original chart
with the original root maps and reads the bounded Taylor expansion of the
original slot. Source: `05-elimination.tex:233–262,383–401,750–816`. -/
theorem projected.closed_bounded_exact_prefix {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) (high : 1 < p) (order : leadingOrder X i p)
    (S : Segment Z I E) {r₀ : ℕ} {L : Layout S 0 r₀} (resp : S.VisibleResponse j L)
    (positive : ∀ᶠ a in atTop, Z.samples j a ≠ 0)
    (nz : ¬ (E.slots (S.outputSlot j resp.regular.1.slots)).core.tree.array.IsZero)
    (K₀ : ℝ) (hK₀ : 0 < K₀)
    (often : ∃ᶠ a in atTop, |w (S.index a)| ≤ K₀ * centerScale E (S.outputSlot j resp.regular.1.slots) nz l a)
    (calculus : Packages.FormulaPacketClosure origin.prepared) (fixed : ClosedResidualsFixed origin.prepared) :
    Nonempty (BoundedChartPrefix X i p .zeros) := by
  obtain ⟨W',U',D,C,receipt,VV,r,M,ok,profile,ρ,Cst,_,closedV,saved,reading,invariant,bounds,positiveV,decay,_,_,_,liftSlices,_,_⟩ :=
    h.closed_bounded_lift (origin := origin) high order S resp positive nz K₀ hK₀ often calculus fixed
  have unitsV : ∀ᶠ a in atTop, 0 < VV.hitScale ρ a ∧ VV.hitScale ρ a ≤ 1 := by
    filter_upwards [decay.eventually (ge_mem_nhds one_pos)] with a ha
    exact ⟨positiveV a,ha⟩
  have roomV := M.cut_room (pw := (profile.powers profile.shape.length).availableSource) bounds
    (Eventually.of_forall (M.assemble_anchor ok.1)) unitsV le_rfl
  have jacV : M.JacobianBound id M.anchor (VV.hitScale ρ)
      (profile.powers profile.shape.length).inverseJacobian := by
    obtain ⟨_,_,_,K,_,_,_,hK,near⟩ := bounds
    exact ⟨K,hK,near.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2.1⟩⟩
  have transfer : ∀ {D : Endpoint origin.prepared} {t : ℕ → ℕ} (ht : StrictMono t) {U : Set (Space D.n)}
      {V : Set (Space D.k)} (cut : Stage.cuttable D.slots U V)
      (points : ∀ a, D.anchors.point (t a) ∈ productSet U V) (j : Fin (D.d+1)),
      Nonempty (BoundedTaylorReading D j p) →
        Nonempty (BoundedTaylorReading (D.selectedCut ht cut points).endpoint j p) :=
    by
      intro D t ht U V cut points j rd
      exact rd.elim fun r => ⟨r.selectedCut ht cut points⟩
  obtain ⟨J,D',W,r'',M',ok',active,_,roots,reading',keepsSlices⟩ :=
    closedRegular_of_plain_prefix_closed i receipt Cst ok saved closedV ρ unitsV roomV jacV
      (fun (D : Endpoint origin.prepared) (j : Fin (D.d+1)) => Nonempty (BoundedTaylorReading D j p))
      transfer reading
  obtain ⟨reading'⟩ := reading'
  exact ⟨{
    I := J
    E := D'
    segment := W
    recordCount := r''
    layout := M'
    regular := ok'
    active := active
    reading := reading'
    roots := roots
    keepsSlices := fun cuts => keepsSlices (liftSlices cuts).2
    visible := fun ⟨_,eq⟩ => by cases eq }⟩

/-- The visible mode of the bounded case. Source: `05-elimination.tex:233–261,383–401,750–803`. -/
def BoundedVisiblePlacement (origin : RootCertificate P A) : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r δ, 1 < r →
    active X i (.visible δ) r → ∀ Z j l s w θ,
    centerCall X i r (.visible δ) Z j l s w θ → Visible θ (Z.samples j) →
    ∀ (I E : Endpoint origin.prepared) (C : Segment Z I E) (q : ℕ) (L : Layout C 0 q)
      (response : C.VisibleResponse j L)
      (nz : ¬ (E.slots (C.outputSlot j response.regular.1.slots)).core.tree.array.IsZero),
      BoundedRatio C response.regular.1 j l w nz → Nonempty (BoundedChartPrefix X i r (.visible δ))

/-- The lift of the visible center at a bounded transverse ratio: the exact
mode from the lift on a closed start, the visible mode from its own statement.
Source: `05-elimination.tex:233–261,383–401,750–803`. -/
theorem boundedChartPlacement_of_visible (fixed : ClosedResidualsFixed origin.prepared)
    (visibleMode : BoundedVisiblePlacement origin) : BoundedChartPlacement origin := by
  intro given X i r mode high run noFloor Z j l s w θ call seen I E C q L response nz small
  cases mode with
  | zeros =>
    have positive : ∀ᶠ a in atTop, Z.samples j a ≠ 0 := by
      obtain ⟨K,_,bound⟩ := seen
      exact bound.mono fun a ha => abs_pos.mp ((pow_pos (θ.positive a) K).trans_le ha)
    obtain ⟨K₀,hK₀,often⟩ := small
    exact call.1.closed_bounded_exact_prefix (origin := origin) high run.2.2.1 C response positive nz K₀ hK₀ often given.1 fixed
  | visible δ => exact visibleMode given X i r δ high run Z j l s w θ call seen I E C q L response nz small
  | coarse δ => exact (noFloor δ rfl).elim

#print axioms projected.closed_bounded_lift
#print axioms projected.closed_bounded_exact_prefix
#print axioms boundedChartPlacement_of_visible

end Hilbert16.CleanRoom.InductionCases
