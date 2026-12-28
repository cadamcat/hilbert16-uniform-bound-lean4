import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AlignedReplay
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.BlockRoom
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedSectionParents
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CoarseBlockClauses
import Hilbert16.CleanRoom.Tools.CoarseFamilyThicknessGlue
import Hilbert16.CleanRoom.Tools.CompletedComparedSection
import Hilbert16.CleanRoom.Tools.CopiedStartRoom
import Hilbert16.CleanRoom.Tools.CorrectionsAfterFront
import Hilbert16.CleanRoom.Tools.CutTrace
import Hilbert16.CleanRoom.Tools.CutTraceAdded
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.LateAddedAlong
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiteralSlots
import Hilbert16.CleanRoom.Tools.LowerStartSection
import Hilbert16.CleanRoom.Tools.PaddedThicknessReaders
import Hilbert16.CleanRoom.Tools.PromotionSectionIndex
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RegularPrefixReceipt
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.ReplayedBlockWidth
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
import Hilbert16.CleanRoom.Tools.SectionLiftReferences
import Hilbert16.CleanRoom.Tools.SingleThicknessInputMap
import Hilbert16.CleanRoom.Tools.StageAddedInputs
import Hilbert16.CleanRoom.Tools.StageBlock
import Hilbert16.CleanRoom.Tools.StageBlockAnchors
import Hilbert16.CleanRoom.Tools.StageBlockCut
import Hilbert16.CleanRoom.Tools.StageBlockFront
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.StartRoomAlong
import Hilbert16.CleanRoom.Tools.StartRoomTransport
import Hilbert16.CleanRoom.Tools.StoredBlockStartRoom
import Hilbert16.CleanRoom.Tools.StoredCenterRead
import Hilbert16.CleanRoom.Tools.StoredCenterSection
import Hilbert16.CleanRoom.Tools.StoredThicknessGeometry
import Hilbert16.CleanRoom.Tools.StoredThicknessGeometryCut
import Hilbert16.CleanRoom.Tools.StoredThicknessLift
import Hilbert16.CleanRoom.Tools.ThicknessFamilyCases
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
/-! # The thickness family at a visible leading monomial

The physical prefix of the selected projected center stores the ordinary
inputs, normalizes the direction, forms the center sum, replaces the
regular coordinate and re-anchors at the original hits; its zero section is
the physical chart of the lower call. The lower coarse family at that
section gives the active block; its start pairs the zero section with a zero
section of its own chart, the prefix is replayed on the stage before the block
with quiet selections and cuts between, and the geometry of the thickness on
the stored replay gives the coarse family of the parent.
Source: `05-elimination.tex:84–98,233–262,636–685,710–748,870–1036`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- Two embeddings which agree up to casts of their types have
corresponding ranges. -/
theorem range_cast_of_heq {a b c d : ℕ} {f : Fin a ↪o Fin b} {g : Fin c ↪o Fin d}
    (hac : a = c) (hbd : b = d) (h : HEq g f) (x : Fin b) :
    x ∈ range f ↔ Fin.cast hbd x ∈ range g := by
  subst hac hbd
  obtain rfl := eq_of_heq h
  simp

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The thickness case of the coarse family at a visible leading monomial,
from the stored center section; the regimes before a solve enter the room
of the solved chart.
Source: `05-elimination.tex:84–98,233–262,636–685,710–748,870–1036`. -/
theorem thickness_family_of_stored (origin : RootCertificate P A)
    (arrays : PureSelectedGraphArrays origin.prepared)
    (stored : StoredCenterSection origin.prepared)
    (solved : SolvedRoomCofinal origin.prepared) :
    ThicknessFamilyVisibleLeading origin := by
  intro given X i p δ hp act Z j l s w θ call smallZ _ inh smallW visibleLead low
  obtain ⟨proj,_,_⟩ := call
  obtain ⟨nz,_⟩ := act.2.2.1
  obtain ⟨δ',hm,hθ⟩ := inh
  have hδ : δ' = δ := by
    rcases hm with hm | hm
    · cases hm
    · cases hm
      rfl
  subst δ'
  have hp0 : 0 < p := by omega
  -- the stored center section
  apply Reached.elim (stored X i p Z j l s w proj hp0)
  intro X₂ h₂
  apply Reached.elim h₂
  intro Y hY'
  apply Reached.elim hY'
  intro V₀ hV₀
  apply Reached.elim hV₀
  intro U₀ hU₀
  apply Reached.elim hU₀
  intro K hK
  obtain ⟨C₀,sec,t,a,z,i₂,bY,uY,_,_,hV,hU,dimU,plain₀,hits₀,replayable₀,dim₀,active₀,instrX₂,hi₂,ax,dimY,
    instrV,instrU,literal₀,back₀,ht,index₀,⟨j',hj',samplesK⟩,lastU⟩ := hK
  obtain ⟨_,_,normal,lastz,nz₂,c₂,L₂,instrY⟩ := ax
  -- the lower coarse family at the section
  have dimK : K.n < X.n := by
    have := sec.1
    omega
  have smallK : FloorNegligible (alongFloor θ t ht) (K.samples j') := by
    have e : K.samples j' = Z.samples j ∘ t := funext samplesK
    rw [e]
    exact negligible_reindex smallZ t ht
  apply Reached.elim (low K.n dimK K rfl j' (alongFloor θ t ht) smallK)
  intro I₁ hI₁
  apply Reached.elim hI₁
  intro V₁ hV₁
  obtain ⟨B₁,r₁,refs₁,plan₁,clock₁,pass₁,closed₁,quiet₁,late₁,last₁,references₁,⟨v₁,hv₁,hclock₁,_⟩,room₁,start₁,
    members₁⟩ := hV₁
  let center : ActiveCenter origin.prepared :=
    { physical := K, augmented := I₁, completed := V₁, block := B₁, pending := plan₁, slot := j',
      multiple := l, count := r₁, references := refs₁, added := references₁ }
  -- the instructions of the prefix
  have list₀ : C₀.changes.flatMap Change.instructions =
      thicknessList X.ordinaryStores (X₂.division i₂ nz₂) X₂.b c₂ L₂ Y p l a z bY uY := by
    apply List.append_cancel_left (as := X.instructions)
    rw [C₀.expands,instrU,instrV,instrY,instrX₂]
    simp [thicknessList]
  have dY : Y.d = X.d + X.n + 1 := by
    have h : Y.instructions = X.instructions ++
        (X.ordinaryStores ++ [.select,.absorb (X₂.division i₂ nz₂),.affine X₂.b c₂ L₂]) := by
      rw [instrY,instrX₂]
      simp only [List.append_assoc,List.singleton_append]
    rw [Endpoint.d_of_instructions h,List.map_append,List.sum_append,X.ordinaryStores_names]
    simp [Instruction.scalarStores]
    omega
  have flat₀ : U₀.instructions.drop X.path.length = C₀.changes.flatMap Change.instructions := by
    rw [← C₀.expands,show X.path.length = X.instructions.length by simp [Endpoint.instructions],
      List.drop_left]
  have lenU : X.path.length < U₀.path.length := by
    have h := congrArg List.length C₀.expands
    rw [list₀] at h
    simp only [thicknessList,Endpoint.instructions,List.length_append,List.length_map,
      List.length_cons,List.length_nil] at h
    omega
  have lenK : U₀.path.length < K.path.length := by
    have h := congrArg List.length sec.2.2.2.2
    simp only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton] at h
    omega
  -- the center read
  have stored₀ : K.instructions[Y.instructions.length]? = some (.absorb
      ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))) := by
    rw [sec.2.2.2.2,instrU,instrV]
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (le_refl _),Nat.sub_self]
    rfl
  have centerRead : Endpoint.RegularCenterRead U₀ K (C₀.outputSlot i hits₀.slots).val j' l sec := by
    have normal' : Y.NormalizedDirection (C₀.outputSlot i hits₀.slots).val z p := by
      rw [plain₀.outputSlot_val i hits₀.slots,← hi₂]
      exact normal
    exact Endpoint.regular_center_read_of_store sec (hV.trans hU) z normal' hp proj.2.2.2.1
      proj.2.2.2.2.1 hj' stored₀
  have tiny : ∀ N : ℕ, ∀ᶠ q in atTop, |w (t q)| ≤ (alongFloor θ t ht).value q ^ N :=
    fun N => negligible_reindex smallW t ht N
  have strictB : StrictMono B₁.clock := B₁.initial.clock_strictMono
  -- the partner of the zero section in the start of the lower block
  obtain ⟨W',g,sg,sec',_,gclosed,gins,gslots,gd,_,gclock,gmaps⟩ := closed₁.zero_section quiet₁ last₁ sec
  have hW' : W'.Earlier I₁ := sec'.2.2.2.1
  have gquiet : g.NoQuietStores := Retention.noQuietStores_of_count g gd
  have gstart : g.Starts sg := gclosed.starts
  have step : ActualStep W' I₁ (.restrict I₁.n) := sec'.2.2.2.1.actual_single sec'.2.2.2.2
  -- the block on the stage before the active chart
  obtain ⟨W,Q,tQ,htQ,closedQ,quietQ,insQ,Qslots,clockQ,pairedQ,literalQ,gQ,galong,traceW,lastQ⟩ :=
    Segment.closed_block_cut_at (B := B₁) C₀.earlier sec.2.2.2.1 C₀.changes C₀.expands hW' g sg gclosed
      gclosed.frontRoom gins gslots gclock gmaps gquiet
  subst htQ
  obtain ⟨replayableQ,_,shapesQ,keepsQ⟩ := LiftedReplay.paired_replayable (fun _ h => h) pairedQ replayable₀
  have hXW : X.n ≤ W.n := by simpa using Fintype.card_le_of_embedding Q.retention.ordinary
  have hUW : U₀.n ≤ W'.n := by simpa using Fintype.card_le_of_embedding g.ordinary
  have hKI : K.n ≤ I₁.n := by simpa using Fintype.card_le_of_embedding B₁.retention.ordinary
  have hn : I₁.n + 1 = W.n := by
    have e₁ := insQ.2.2.2
    have e₂ := gins.2.2.2
    have := sec'.1
    omega
  have hk : I₁.k = W.k := (Q.earlier.counts.2.trans hW'.counts.2).symm
  have im : I₁.m = W.m := (Q.earlier.counts.1.trans hW'.counts.1).symm
  have hKX : K.k = X.k := sec.2.1.symm.trans C₀.earlier.counts.2.symm
  have references : References Q (refs₁.trans (sectionLift hn hk)) :=
    References.sectionLift references₁ pass₁ insQ.2.2.1 hn hk insQ.2.2.2.symm (by omega) hXW hKI
      (range_cast_of_heq hKX hk insQ.2.1)
  have eQ : W.n - X.n = I₁.n - K.n := insQ.2.2.2
  have eG : W'.n - U₀.n = I₁.n - K.n := gins.2.2.2
  -- the first old operation after the chart of the block is a store
  obtain ⟨i₀, rest₀, hlist, d₀', N₀', M₀', K₀', f₀', hf₀'⟩ : ∃ i₀ rest₀,
      C₀.changes.flatMap Change.instructions = i₀ :: rest₀ ∧
      ∃ (d N M K' : ℕ) (f : PacketFormula d N M K'), i₀ = .absorb f := by
    have hX : 0 < X.n := by omega
    have lenS : X.ordinaryStores.length = X.n := by simp [Endpoint.ordinaryStores]
    obtain ⟨i₀, S', hS⟩ : ∃ i₀ S', X.ordinaryStores = i₀ :: S' := by
      cases h : X.ordinaryStores with
      | nil => rw [h] at lenS; simp at lenS; omega
      | cons i₀ S' => exact ⟨i₀, S', rfl⟩
    have mem : i₀ ∈ X.ordinaryStores := by rw [hS]; exact List.mem_cons_self ..
    rw [list₀, hS]
    exact ⟨i₀, _, rfl, X.ordinaryStores_absorbs i₀ mem⟩
  have at₀ : U₀.instructions[X.path.length]? = some i₀ := by
    have h := congrArg (fun l : List Instruction => l[0]?) flat₀
    simp only [List.getElem?_drop, Nat.add_zero] at h
    rw [h, hlist]
    simp
  have hx₀ : U₀.path[X.path.length] ∈ U₀.path := List.getElem_mem _
  have hxb : U₀.path[X.path.length].before = X := by
    have e : U₀.atStep X.path.length = U₀.path[X.path.length].before := by
      simp [Endpoint.atStep, List.getElem?_eq_getElem lenU]
    exact e.symm.trans C₀.earlier.atStep_length
  have hxi : U₀.path[X.path.length].instruction = i₀ := by
    have e : U₀.instructions[X.path.length]? = some U₀.path[X.path.length].instruction := by
      simp [Endpoint.instructions, List.getElem?_eq_getElem lenU]
    rw [at₀] at e
    exact (Option.some.inj e).symm
  have lastQ' : Q.retention.LastKind :=
    lastQ _ hx₀ hxb (by rw [hxi, hf₀']; simp [Instruction.Opens])
  -- the block start: its corrections follow the first store
  obtain ⟨j₀, js₀, hjs, lateJ⟩ : ∃ j js', Q.changes.flatMap Change.instructions = j :: js' ∧ j.Late := by
    have tr := traceW
    rw [hlist] at tr
    exact tr.head_late hf₀'
  have restrictClock : W'.indexAt I₁ hW' = id := step.section_clock rfl hW'
  have lateW' : ∀ c, W.path.length ≤ c → W'.instructions[c]? = some .adjust → W'.LateAt c := by
    intro c hc adj
    have instrW : W'.instructions = W.instructions ++ Q.changes.flatMap Change.instructions := Q.expands.symm
    have atW : W'.instructions[W.path.length]? = some j₀ := by
      have lenW : W.instructions.length = W.path.length := by simp [Endpoint.instructions]
      rw [instrW, hjs, ← lenW, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    have ne : c ≠ W.path.length := by
      rintro rfl
      rw [atW] at adj
      exact lateJ.2 (Option.some.inj adj)
    exact ⟨W.path.length, by omega, j₀, atW, lateJ⟩
  have afterI : ∀ c, W.path.length ≤ c → I₁.instructions[c]? = some .adjust → I₁.LateAt c := by
    intro c hc adj
    have instrI : I₁.instructions = W'.instructions ++ [.restrict I₁.n] := step.instructions
    have lenW' : W'.instructions.length = W'.path.length := by simp [Endpoint.instructions]
    by_cases lt : c < W'.instructions.length
    · rw [instrI, List.getElem?_append_left lt] at adj
      exact (lateW' c hc adj).of_earlier hW' (by omega)
    · rw [instrI, List.getElem?_append_right (by omega)] at adj
      rcases hd : c - W'.instructions.length with _ | d
      · rw [hd] at adj
        simp at adj
      · rw [hd] at adj
        simp at adj
  have idxW : W.indexAt I₁ (Q.earlier.trans hW') = W.indexAt W' Q.earlier := by
    rw [Endpoint.indexAt_trans Q.earlier hW', restrictClock]
    rfl
  have lateQ : Q.retention.LateAddedAlong (W.indexAt W' Q.earlier ∘ clock₁) := by
    have h := late₁.prefix (Q.earlier.trans hW') (C₀.earlier.trans sec.2.2.2.1) insQ afterI
    rwa [idxW] at h
  -- the added inputs held along the lower clock, through the final restriction
  have hv₀ : StrictMono clock₁ := by
    rw [hclock₁]
    exact (Endpoint.indexAt_strictMono B₁.earlier).comp hv₁
  have inputsW : W.KeepsFirstInputs W' Q.earlier (W.n - X.n) := traceW.keepsFirstInputs
  have anchorsW : W.AddedAlong W' Q.earlier (W.n - X.n) Q.retention.freshFree clock₁ := by
    have lower := late₁ W (Q.earlier.trans hW') afterI
    obtain ⟨restrictOrd, restrictFree⟩ := step.addedAnchors hW' (e := I₁.n) (fresh := Set.univ)
      (fun _ _ _ h => by cases h) (fun h => by cases h)
    obtain ⟨_, hkY⟩ := (C₀.earlier.trans sec.2.2.2.1).counts
    obtain ⟨_, hkW⟩ := (Q.earlier.trans hW').counts
    have fresh : Q.retention.freshFree = B₁.retention.freshFree := fresh_eq_of_heq hkY hkW insQ.2.1
    filter_upwards [lower] with a ⟨o, f⟩
    refine ⟨fun l l' hl small => ?_, fun j j' hj fr => ?_⟩
    · have lI : l.val < I₁.n := by omega
      let l₁ : Fin I₁.n := ⟨l.val, lI⟩
      have e₁ := restrictOrd (clock₁ a) l' l₁ (by simp [l₁, hl]) (by omega)
      have e₀ := o l l₁ rfl (by omega)
      rw [restrictClock] at e₁
      rw [← idxW]
      exact e₁.symm.trans e₀
    · rw [fresh] at fr
      let j₁ : Fin I₁.k := ⟨j.val, by have := j.isLt; omega⟩
      have e₁ := restrictFree (clock₁ a) j' j₁ (by simp [j₁, hj]) (Set.mem_univ _)
      have e₀ := f j j₁ rfl fr
      rw [restrictClock] at e₁
      rw [← idxW]
      exact e₁.symm.trans e₀
  have aligned : W.AnchorsKeptAlong W' Q.earlier clock₁ :=
    Q.anchorsKeptAlong_of_added C₀.earlier g gstart (plain₀.anchorsKept_of_hits hits₀) galong inputsW
      hv₀.tendsto_atTop anchorsW (by omega) insQ.2.2.1
  have alignedSec : W.AnchorsKeptAlong W' Q.earlier (W'.indexAt I₁ sec'.2.2.2.1 ∘ clock₁) := by
    rw [show W'.indexAt I₁ sec'.2.2.2.1 = id from restrictClock]
    exact aligned
  -- the floors along the block
  have onBlock : ∀ᶠ y in atTop, Q.clock (W.indexAt W' Q.earlier y) = s (t (B₁.clock y)) := by
    filter_upwards [clockQ] with y hy
    rw [Endpoint.indexAt_trans Q.earlier hW',Endpoint.indexAt_trans C₀.earlier sec.2.2.2.1,
      restrictClock,sec.index_id] at hy
    simp only [Function.comp_apply,id] at hy
    rw [hy,← plain₀.index,index₀]
    rfl
  have floors : ∀ᶠ y in atTop,
      δ.value (Q.clock (W.indexAt W' Q.earlier y)) = (alongFloor θ t ht).value (B₁.clock y) := by
    filter_upwards [onBlock] with y hy
    rw [hy]
    change δ.value (s (t (B₁.clock y))) = θ.value (t (B₁.clock y))
    rw [hθ]
    rfl
  obtain ⟨K₁,_,vis⟩ := visibleLead nz
  have tendTB : Tendsto (fun y => t (B₁.clock y)) atTop atTop :=
    ht.tendsto_atTop.comp strictB.tendsto_atTop
  have visible : ∀ᶠ y in atTop, δ.value (Q.clock (W.indexAt W' Q.earlier y)) ^ K₁ ≤
      |X.leadingSize i nz (Q.clock (W.indexAt W' Q.earlier y))| := by
    filter_upwards [onBlock,tendTB.eventually vis] with y hy hv
    rw [hy]
    rw [hθ] at hv
    exact hv
  -- the room of the block start, read from the room of the lower block start
  have blockRoom : ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn (W.anchors.point ∘ (W.indexAt W' Q.earlier ∘ clock₁))
      (δ.value ∘ Q.clock ∘ (W.indexAt W' Q.earlier ∘ clock₁)) pw
      (frozenSlice Q.retention.free (W.anchors.point ∘ (W.indexAt W' Q.earlier ∘ clock₁)))
      W.field.core.realDomain := by
    obtain ⟨pw,hpw,lowerRoom⟩ := room₁
    have idx : W.indexAt I₁ (Q.earlier.trans sec'.2.2.2.1) = W.indexAt W' Q.earlier := by
      rw [Endpoint.indexAt_trans Q.earlier sec'.2.2.2.1,restrictClock]
      rfl
    have same : ∀ j' : Fin K.k, ∃ j : Fin X.k, (Q.retention.free j).val = (B₁.retention.free j').val := by
      intro j'
      refine ⟨Fin.cast hKX j',?_⟩
      have e := free_val_of_heq hKX.symm hk.symm insQ.2.1 (Fin.cast hKX j')
      rw [Fin.cast_cast,Fin.cast_eq_self] at e
      exact e.symm
    have moved := (Q.earlier.trans sec'.2.2.2.1).room_of_later_along (Q.sameFree.trans sec'.2.1)
      (Q.aligned_section_free_along sec' alignedSec) Q.retention.free B₁.retention.free same hv₀
      (ρ := δ.value ∘ Q.clock ∘ (W.indexAt W' Q.earlier ∘ clock₁))
      (fun _ => δ.positive _) (fun _ => δ.small _)
      ((hv₀.tendsto_atTop.eventually floors).mono fun _ h => h.le) lowerRoom
    rw [idx] at moved
    exact ⟨pw,hpw,moved⟩
  -- the start room of the block, read from the start room of the lower block along its clock
  have blockStart : Q.retention.StartRoomAlong (W.indexAt W' Q.earlier ∘ clock₁)
      (δ.value ∘ Q.clock ∘ (W.indexAt W' Q.earlier ∘ clock₁)) := by
    have idx : W.indexAt I₁ (Q.earlier.trans sec'.2.2.2.1) = W.indexAt W' Q.earlier := by
      rw [Endpoint.indexAt_trans Q.earlier sec'.2.2.2.1,restrictClock]
      rfl
    have keep : X.KeepsFreeDomain K :=
      Endpoint.keepsFreeDomain_of_thicknessList C₀.earlier sec X.ordinaryStores X.ordinaryStores_absorbs
        (X₂.division i₂ nz₂) X₂.b c₂ L₂ Y p l a z bY uY (by rw [← C₀.expands,list₀])
    have same : ∀ j : Fin K.k, (Q.retention.free (Fin.cast hKX j)).val = (B₁.retention.free j).val := by
      intro j
      have e := free_val_of_heq hKX.symm hk.symm insQ.2.1 (Fin.cast hKX j)
      rw [Fin.cast_cast,Fin.cast_eq_self] at e
      exact e.symm
    have moved := Retention.StartRoomAlong.of_later_block_along (q := Q.retention) (B := B₁.retention)
      (Q.earlier.trans sec'.2.2.2.1) (Q.sameFree.trans sec'.2.1) (Q.aligned_section_free_along sec' alignedSec)
      hKX.symm keep same (Retention.Starts.project_anchors B₁.initial) strictB hv₀
      (σ := δ.value ∘ Q.clock ∘ (W.indexAt W' Q.earlier ∘ clock₁))
      (fun _ => (δ.positive _).le)
      ((hv₀.tendsto_atTop.eventually floors).mono fun _ h => h.le)
      (Eventually.of_forall fun _ => (alongFloor θ t ht).small _) start₁
    rw [idx] at moved
    exact moved
  -- the room of the partner parent, read from the room of the lower block start
  have endRoom : ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn (W'.anchors.point ∘ clock₁)
      ((alongFloor θ t ht).value ∘ B₁.clock ∘ clock₁) pw
      (frozenSlice g.free (W'.anchors.point ∘ clock₁)) W'.field.core.realDomain := by
    obtain ⟨pw,hpw,lowerRoom⟩ := room₁
    have freeAnchors : ∀ᶠ a in atTop, ∀ j : Fin W'.k,
        W'.field.freeInput (W'.anchors.point (W'.indexAt I₁ hW' a)) j =
          I₁.field.freeInput (I₁.anchors.point a) (Fin.cast sec'.2.1 j) :=
      Eventually.of_forall fun a j => by
        have e := sec'.anchor_free a (Fin.cast sec'.2.1 j)
        rw [Fin.cast_cast, Fin.cast_eq_self] at e
        rw [restrictClock]
        exact e
    have hKU : K.k = U₀.k := sec.2.1.symm
    have same : ∀ j' : Fin K.k, ∃ j : Fin U₀.k, (g.free j).val = (B₁.retention.free j').val := by
      intro j'
      refine ⟨Fin.cast hKU j',?_⟩
      have e := free_val_of_heq hKU.symm sec'.2.1 gins.2.1 (Fin.cast hKU j')
      rw [Fin.cast_cast,Fin.cast_eq_self] at e
      exact e.symm
    have moved := hW'.room_of_later sec'.2.1 freeAnchors g.free B₁.retention.free same hv₀
      (ρ := (alongFloor θ t ht).value ∘ B₁.clock ∘ clock₁)
      (fun _ => (alongFloor θ t ht).positive _) (fun _ => (alongFloor θ t ht).small _)
      (Eventually.of_forall fun _ => le_rfl) lowerRoom
    rw [restrictClock, Function.id_comp] at moved
    exact ⟨pw,hpw,moved⟩
  have position (j : Fin X.k) : (Fin.cast hKX.symm j).val = (id j).val := rfl
  have endRoom' : ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn (W'.anchors.point ∘ clock₁)
      ((alongFloor θ t ht).value ∘ B₁.clock ∘ clock₁) pw
      (frozenSlice (fun j => g.free (Fin.cast C₀.sameFree (id j))) (W'.anchors.point ∘ clock₁))
      W'.field.core.realDomain := by
    obtain ⟨pw,one,hr⟩ := endRoom
    refine ⟨pw,one,?_⟩
    rw [frozenSlice_congr_val (fun j => g.free (Fin.cast C₀.sameFree (id j))) g.free C₀.sameFree (fun _ => rfl)]
    exact hr
  have geometry := thickness_geometry_of_storedC_on (flag := .keep) given.1 arrays solved center i nz δ (alongFloor θ t ht)
    C₀ plain₀ hits₀ dim₀ active₀ (literal₀ nz) back₀
    (X₂.division i₂ nz₂) X₂.b c₂ L₂ bY uY dimY lastz dY list₀
    sec centerRead dimU lastU tiny strictB Q hW' step insQ closedQ.weaken Qslots replayableQ shapesQ
    (fun a ha => keepsQ a (by omega)) aligned literalQ insQ.2.2.1 traceW
    g gstart gclosed.weaken gins gslots gclock galong floors visible hn hk im hk
    (refs₁.trans (sectionLift hn hk)) rfl references _ rfl hv₀ id (Fin.cast hKX.symm) position X.oldFree (fun _ => rfl) endRoom'
  exact coarse_family_of_thickness_geometry given.1 i δ Q center (refs₁.trans (sectionLift hn hk)) _
    (W.indexAt W' Q.earlier ∘ clock₁) (alongFloor θ t ht) clock₁ insQ.2.2.1 closedQ quietQ lateQ lastQ' references
    ⟨clock₁,hv₀,rfl,aligned⟩ blockRoom blockStart members₁ (ThicknessGeometryOn.to_full hKX.symm geometry)

#print axioms range_cast_of_heq
#print axioms thickness_family_of_stored

end Hilbert16.CleanRoom.InductionCases
