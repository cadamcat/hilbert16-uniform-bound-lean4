import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StableAdjustment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AdmittedRegularCut
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AdmittedThicknessMember
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.BlockStartRoom
import Hilbert16.CleanRoom.Tools.BlockStartRoomRoot
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedStoredLift
import Hilbert16.CleanRoom.Tools.CoarseFamilyThicknessGlue
import Hilbert16.CleanRoom.Tools.CompletedComparedSection
import Hilbert16.CleanRoom.Tools.ComposedRecipeReceipts
import Hilbert16.CleanRoom.Tools.CutPairedReplay
import Hilbert16.CleanRoom.Tools.CutThicknessList
import Hilbert16.CleanRoom.Tools.CutThicknessReaders
import Hilbert16.CleanRoom.Tools.CutTrace
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.ExtendedThicknessPrefix
import Hilbert16.CleanRoom.Tools.FrontStoreAllow
import Hilbert16.CleanRoom.Tools.FrontStoreAnchor
import Hilbert16.CleanRoom.Tools.HistoryKeepsSlices
import Hilbert16.CleanRoom.Tools.MatchedThicknessPrefix
import Hilbert16.CleanRoom.Tools.PaddedThicknessReaders
import Hilbert16.CleanRoom.Tools.PromotionSectionIndex
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.ReplayedBlockWidth
import Hilbert16.CleanRoom.Tools.ReplayedOrdinaryStores
import Hilbert16.CleanRoom.Tools.ReplayedThicknessPrefix
import Hilbert16.CleanRoom.Tools.ReplayedThicknessRoom
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestKeepsSlices
import Hilbert16.CleanRoom.Tools.RetestRightSelection
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.SectionLiftReferences
import Hilbert16.CleanRoom.Tools.SingleThicknessInputMap
import Hilbert16.CleanRoom.Tools.StartClockCongr
import Hilbert16.CleanRoom.Tools.StoredBlockStartRoom
import Hilbert16.CleanRoom.Tools.StoredCenterRead
import Hilbert16.CleanRoom.Tools.StoredCenterSection
import Hilbert16.CleanRoom.Tools.StoredLiftFacts
import Hilbert16.CleanRoom.Tools.StoredThicknessLift
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Tools.VisibleAboveWidth
import Hilbert16.CleanRoom.Tools.ZeroSectionAtRestrict
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.FlagSequences.ExponentTransport
/-! # The geometry of the thickness on the stored replay, with quiet cuts

The active block may hold quiet selections and product cuts between the
replayed changes of the thickness list. On every admitted chart of the first
stage of the active block, the replay of the block is the matched prefix of
the thickness. The room of the replay is read at its end: the replay is
admitted, so it keeps the room of the end of the block about its anchors. The width of
the admitted chart is read exactly on the replay, which is stored with its
width and selected; its zero section admits the lower calls, and every
lower member is lifted by the start of the physical chart at the active
chart followed by the stored replay.
Source: `05-elimination.tex:233–262,383–432,636–685,870–926`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Retention (storeClock rightStored storeClock_strict)
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Values of two order embeddings equal up to their index types agree at
arguments of equal value. -/
private theorem embed_val_eq {a b a' b' : ℕ} {f : Fin a ↪o Fin b} {g : Fin a' ↪o Fin b'}
    (ha : a' = a) (hb : b' = b) (h : HEq f g) (x : Fin a') (y : Fin a) (e : x.val = y.val) :
    (g x).val = (f y).val := by
  subst ha hb
  obtain rfl := eq_of_heq h
  rw [Fin.ext e]

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The geometry of the thickness on the stored replay of the active block,
whose stages are weak closed starts with quiet cuts, given the room of the end
of the block. -/
theorem thickness_geometry_of_storedC_on [flag : Retention.StoreFlag] (calculus : Packages.FormulaPacketClosure source)
    (arrays : PureSelectedGraphArrays source) (solved : SolvedRoomCofinal source)
    (center : ActiveCenter source) {X U₀ W W' : Endpoint source} (i : Fin (X.d+1))
    (nz : ¬ (X.slots i).core.tree.array.IsZero) (δ θ : NumericalWidth)
    -- the physical prefix
    (C₀ : Segment X X U₀) (plain₀ : C₀.Plain) (hits₀ : C₀.Hits) (dim₀ : U₀.n = X.n)
    (active₀ : 0 < C₀.shape.length)
    (literal₀ : C₀.literalFactors = [-exponentCoordinates X.m (X.firstExponent i nz)])
    (back₀ : ∃ back : Space (X.n+X.k) → Space U₀.n,
      (∀ x ∈ U₀.field.core.realDomain, back (C₀.input x) = U₀.field.ordinaryInput x) ∧
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ a in atTop,
        DifferentiableAt ℝ back (X.anchors.point (C₀.index a)) ∧
          ‖fderiv ℝ back (X.anchors.point (C₀.index a))‖ ≤ A)
    {d₀ N₀ M₀ K₀ N₁ : ℕ} (f₀ : PacketFormula d₀ N₀ M₀ K₀) (b₀ c₀ : Space N₁) (L₀ : Space N₁ ≃L[ℝ] Space N₁)
    {Y : Endpoint source} {e₀ l₀ a : ℕ} {z : Fin Y.n} (bY : Space a) (uY : Space 1)
    (dimY : Y.n = a+1) (lastz : z.val+1 = Y.n) (dY : Y.d = X.d + X.n + 1)
    (list₀ : C₀.changes.flatMap Change.instructions = thicknessList X.ordinaryStores f₀ b₀ c₀ L₀ Y e₀ l₀ a z bY uY)
    -- the center section and the physical width
    (sec₀ : SectionOf U₀ center.physical)
    (centerRead : Endpoint.RegularCenterRead U₀ center.physical (C₀.outputSlot i hits₀.slots).val
      center.slot center.multiple sec₀)
    {a₀ : ℕ} (dimU : U₀.n = a₀+1) {tc : ℕ → ℕ} {wc : ℕ → ℝ}
    (lastU : ∀ q, U₀.anchors.point q (Fin.castAdd U₀.k (Fin.cast dimU.symm (Fin.last a₀))) = wc (tc q))
    (tiny : ∀ N : ℕ, ∀ᶠ q in atTop, |wc (tc q)| ≤ θ.value q ^ N)
    -- the lower start and the block of the active chart
    (strictB : StrictMono center.block.clock)
    (Q : Segment X W W') (hW' : W'.Earlier center.augmented) {l₁ : ℕ}
    (step : ActualStep W' center.augmented (.restrict l₁))
    (insQ : center.block.retention.sameInsertion Q.retention) (closedQ : Q.retention.Closed (flag := .keep) Q.clock false)
    (Qslots : ∀ j : Fin (X.d+1), ∃ j' : Fin (center.physical.d+1), j'.val = j.val ∧
      (center.block.retention.slot j').val = (Q.retention.slot j).val)
    (replayable : ∀ c ∈ Q.changes, c.Replayable) (shapes : C₀.shape.length = Q.shape.length)
    (keeps : ∀ a < W.n - X.n, ∀ sh ∈ Q.shape, sh.keeps (.ordinary a) (.ordinary a))
    {v₀ : ℕ → ℕ} (aligned : W.AnchorsKeptAlong W' Q.earlier v₀)
    (literal : (W'.instructions.drop W.path.length).flatMap (Instruction.literalExponents W.m) =
      ((U₀.instructions.drop X.path.length).flatMap (Instruction.literalExponents X.m)).map
        (Hilbert16.FlagSequences.extendScaleCoefficient Q.retention.node))
    (passQ : Q.retention.Passive) {E₁ D₁ : Endpoint source} {gt : Retention E₁ D₁}
    (traceW : Q.retention.CutTrace gt (C₀.changes.flatMap Change.instructions) (Q.changes.flatMap Change.instructions))
    (g : Retention U₀ W') {sg : ℕ → ℕ} (gstart : g.Starts sg) (gclosed : g.Closed (flag := .keep) sg false)
    (gins : center.block.retention.sameInsertion g)
    (gslots : ∀ j : Fin (U₀.d+1), ∃ j' : Fin (center.physical.d+1), j'.val = j.val ∧
      (center.block.retention.slot j').val = (g.slot j).val)
    (gclock : ∀ᶠ a in atTop, sg (W'.indexAt center.augmented hW' a) =
      U₀.indexAt center.physical sec₀.2.2.2.1 (center.block.clock a))
    (galong : g.AlongFree (fun y => Q.retention.project (W.inputAt W' Q.earlier y) =
      X.inputAt U₀ C₀.earlier (g.project y)))
    -- the floors along the block
    (floors : ∀ᶠ y in atTop, δ.value (Q.clock (W.indexAt W' Q.earlier y)) = θ.value (center.block.clock y))
    {K₁ : ℕ} (visible : ∀ᶠ y in atTop, δ.value (Q.clock (W.indexAt W' Q.earlier y)) ^ K₁ ≤
      |X.leadingSize i nz (Q.clock (W.indexAt W' Q.earlier y))|)
    -- references, plan and clocks
    (hn : center.augmented.n + 1 = W.n) (hk : center.augmented.k = W.k)
    (im : center.augmented.m = W.m) (ik : center.augmented.k = W.k)
    (refs : Fin center.count ↪ Fin (W.n+W.k)) (hrefs : refs = center.references.trans (sectionLift hn hk))
    (references : References Q refs)
    (plan : List (PendingStep W.m W.k))
    (hplan : plan = .thickness :: .reorder 0 ::
      ((center.block.shape.map PendingStep.active ++ center.pending).map
        (cast (congrArg₂ PendingStep im ik))).map PendingStep.underThickness)
    (hv₀ : StrictMono v₀)
    {f : ℕ} (held : Fin f → Fin X.k) (heldLower : Fin f → Fin center.physical.k)
    (heldPosition : ∀ j, (heldLower j).val = (held j).val)
    (orig : Fin k → Fin f) (covers : ∀ j, held (orig j) = X.oldFree j)
    (endRoom : ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn (W'.anchors.point ∘ v₀) (θ.value ∘ center.block.clock ∘ v₀) pw
      (frozenSlice (fun j => g.free (Fin.cast C₀.sameFree (held j))) (W'.anchors.point ∘ v₀))
      W'.field.core.realDomain) :
    ThicknessGeometryOn i δ Q center refs plan (W.indexAt W' Q.earlier ∘ v₀) θ v₀ held heldLower := by
  intro J p v hv adm closedP anchored w reg paid comparable room tolerance order
  have hXW : X.n ≤ W.n := by simpa using Fintype.card_le_of_embedding Q.retention.ordinary
  have hWJ : W.n ≤ J.n := by simpa using Fintype.card_le_of_embedding p.ordinary
  have size : W.n = W'.n := by
    have e₁ := insQ.2.2.2
    have e₂ := gins.2.2.2
    have le₁ : U₀.n ≤ W'.n := by simpa using Fintype.card_le_of_embedding g.ordinary
    omega
  -- the matched prefix on the admitted chart
  have initial : (Q.retention.compose p).Starts (Q.clock ∘ ((W.indexAt W' Q.earlier ∘ v₀) ∘ v)) :=
    (Retention.Closed.compose_closed (flag := flag) solved closedQ closedP.closedThrough.closed).starts_of_firstCompared
      (anchored.firstCompared_compose closedQ)
  have unitJ : ∀ᶠ c in atTop, 0 < w.current J (J.anchors.point c) ∧ w.current J (J.anchors.point c) ≤ 1 := by
    filter_upwards [reg.vanishes.1,reg.vanishes.2.eventually (gt_mem_nhds zero_lt_one)] with c ha hb
    exact ⟨ha,hb.le⟩
  have lower : ∃ N : ℕ, ∀ᶠ c in atTop, w.current J (J.anchors.point c) ^ N ≤
      X.leadingSize i nz (Q.clock (W.indexAt W' Q.earlier (v₀ (v c)))) :=
    ComparableLogs.lower_of_visible (s := fun y => Q.clock (W.indexAt W' Q.earlier y)) (τ := v₀ ∘ v)
      comparable unitJ (fun a => ⟨δ.positive a,δ.small a⟩) visible (Eventually.of_forall fun _ => rfl)
      (hv₀.comp hv).tendsto_atTop (fun _ => (Real.exp_pos _).le)
  -- the literal block, a thickness list with runs of selections
  have dropW : W'.instructions.drop W.path.length = Q.changes.flatMap Change.instructions := by
    rw [← Q.expands]
    have : W.instructions.length = W.path.length := by simp [Endpoint.instructions]
    rw [← this,List.drop_left]
  obtain ⟨S,_,_,_,_,_,f₁,b₁,c₁,L₁,V,a',z',b',r₁,r₂,r₃,hV,hz,hVd,hlen,habs,stores,h₁,h₂,h₃,sel,hQlist⟩ :=
    Q.block_thickness_listC f₀ b₀ c₀ L₀ bY uY dimY lastz dY list₀ passQ traceW
  have list := dropW.trans hQlist
  have paired : Instruction.SelectsBeforeCorrectionsUpToCuts (W'.instructions.drop W.path.length) := by
    rw [list]
    exact thicknessListC_upToCuts S habs _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ sel
  have roomRetained : StageWidth.hasRoom w (fun j => p.free (Q.retention.free j)) := by
    obtain ⟨pw, h, near⟩ := room
    exact ⟨pw,h,near.slice_mono (fun _ _ h' j => h' (held j))⟩
  have headMem : 0 < S.length := by omega
  let firstStore : Instruction := S[0]'headMem
  have atHead : W'.instructions[W.path.length]? = some firstStore := by
    have read : (W'.instructions.drop W.path.length)[0]? = some firstStore := by
      rw [list, thicknessListC_stores_split, List.getElem?_append_left headMem]
      exact List.getElem?_eq_getElem headMem
    simpa only [List.getElem?_drop, Nat.add_zero] using read
  have noOpen : ¬ firstStore.Opens := by
    obtain ⟨_,_,_,_,_,eq⟩ := habs firstStore (List.getElem_mem headMem)
    rw [eq]
    exact fun h => h
  apply Reached.elim (replayed_thickness_prefix calculus arrays i nz C₀ plain₀ hits₀ dim₀ active₀ literal₀ back₀
    Q replayable shapes keeps size aligned paired literal refs references hv₀ p hv adm w reg roomRetained lower initial)
  rintro K ⟨G,data,pw,matched,charges,out,u,hu,admOut,insOut,keepOut,time,hret,slotsOut,closedOut,js,trace⟩
  have outClosed : out.ClosedThrough ((v₀ ∘ v) ∘ u) false := closedOut.1 false closedP.closedThrough
  have outFront : out.ClosedThroughFront ((v₀ ∘ v) ∘ u) false := closedOut.2 false closedP
  have outAnchor := anchored.descend insOut Q.earlier G.earlier atHead noOpen
  -- the width on the replay
  have late : ¬ ∀ i ∈ W'.instructions, i.Front ∨ i = .adjust := by
    intro all
    have mem : Instruction.absorb f₁ ∈ W'.instructions.drop W.path.length := by
      rw [list]
      simp [thicknessListC]
    rcases all _ (List.mem_of_mem_drop mem) with h | h
    · exact h
    · cases h
  obtain ⟨vK,expK,regK,paidK,readK⟩ := G.replayed_block_widthC calculus G.initial.passive_block matched.dimension
    matched.keepOrd matched.kept hXW p adm.passive out trace S f₁ b₁ c₁ L₁ b' uY hV hz hVd hlen habs stores
    h₁ h₂ h₃ sel list
    w reg paid
  have compK := G.replayed_comparable matched.kept w vK readK comparable
  -- the room of the replayed chart, from the room at the end of the block through the admitted replay
  obtain ⟨pwE,onePwE,roomE⟩ := endRoom
  let gHeld : Fin f → Fin W'.k := fun j => g.free (Fin.cast C₀.sameFree (held j))
  have roomE' : RoomIn (W'.anchors.point ∘ ((v₀ ∘ v) ∘ u)) (θ.value ∘ center.block.clock ∘ ((v₀ ∘ v) ∘ u)) pwE
      (frozenSlice gHeld (W'.anchors.point ∘ ((v₀ ∘ v) ∘ u))) W'.field.core.realDomain :=
    roomE.along (hv.comp hu)
  have coversW (j : Fin k) : gHeld (orig j) = W'.oldFree j := by
    dsimp [gHeld]
    rw [covers j, ← g.oldFree j, ← C₀.retained_original j, plain₀.oldFree]
  have tendE : Tendsto ((v₀ ∘ v) ∘ u) atTop atTop := ((hv₀.comp hv).comp hu).tendsto_atTop
  have ρsmallE : Tendsto (θ.value ∘ center.block.clock ∘ ((v₀ ∘ v) ∘ u)) atTop (𝓝 0) :=
    θ.tends_zero.comp (strictB.tendsto_atTop.comp tendE)
  have roomθ := admOut.room_of_block_held gHeld orig coversW ρsmallE onePwE roomE'
  have logs : ComparableLogs (vK.current K ∘ K.anchors.point) (θ.value ∘ center.block.clock ∘ ((v₀ ∘ v) ∘ u)) := by
    refine compK.congr_right ?_
    filter_upwards [tendE.eventually floors] with c hc
    simp only [Function.comp_apply]
    rw [time]
    exact hc.symm
  obtain ⟨pw₀,hpw₀,roomK₀⟩ := roomθ.of_comparable ρsmallE (Eventually.of_forall fun _ => θ.positive _)
    regK.vanishes.2 regK.vanishes.1 logs
  have hUX : U₀.k = X.k := C₀.earlier.counts.2.symm
  have hWk : W'.k = W.k := Q.earlier.counts.2.symm
  have hKk : K.k = J.k := G.earlier.counts.2.symm
  let free' : Fin f → Fin K.k := fun j => out.free (gHeld j)
  have hfree' (j : Fin f) : (free' j).val = (p.free (Q.retention.free (held j))).val := by
    have e₁ : (g.free (Fin.cast hUX.symm (held j))).val = (Q.retention.free (held j)).val :=
      embed_val_eq hUX hWk (gins.2.1.trans insQ.2.1.symm).symm _ _ rfl
    exact embed_val_eq hWk hKk insOut.2.1 _ _ e₁
  -- the last ordinary anchor of the replay
  have sgB : ∀ᶠ y in atTop, sg y = center.block.clock y := by
    have restrictClock : W'.indexAt center.augmented hW' = id := step.section_clock rfl hW'
    simpa only [restrictClock,sec₀.index_id,id_eq] using gclock
  have floorAt : ∀ N : ℕ, ∀ᶠ y in atTop,
      |wc (tc (sg y))| ≤ δ.value (Q.clock (W.indexAt W' Q.earlier y)) ^ N := by
    intro N
    filter_upwards [strictB.tendsto_atTop.eventually (tiny N),sgB,floors] with y h₁ h₂ h₃
    rw [h₂,h₃]
    exact h₁
  have subStrict : StrictMono ((v₀ ∘ v) ∘ u) := (hv₀.comp hv).comp hu
  have start₀ := (Retention.Closed.compose_closed (flag := flag) solved gclosed outClosed.closed).starts_of_firstCompared
    (outAnchor.firstCompared_compose gclosed)
  have pass₀ : (g.compose out).Passive := g.compose_passive out gins.2.2.1 admOut.passive
  have unitK : ∀ᶠ c in atTop, 0 < vK.current K (K.anchors.point c) ∧ vK.current K (K.anchors.point c) ≤ 1 := by
    filter_upwards [regK.vanishes.1,regK.vanishes.2.eventually (gt_mem_nhds zero_lt_one)] with c ha hb
    exact ⟨ha,hb.le⟩
  have smallK := Retention.last_anchor_small (g.compose out) pass₀ dimU (Retention.Starts.hits start₀).2
    (w := fun c => wc (tc ((sg ∘ ((v₀ ∘ v) ∘ u)) c))) (Eventually.of_forall fun c => lastU _) vK compK
    (by
      intro N
      rw [time]
      exact subStrict.tendsto_atTop.eventually (floorAt N))
    unitK (Eventually.of_forall fun _ => ⟨δ.positive _,δ.small _⟩) (pw₀+1)
  have posK : 0 < K.n := by
    have := matched.dimension
    omega
  -- the zero section of the stored replay
  obtain ⟨K',U,S₀,sec,v',uU,q,plainS,hitsS,changesS,dimK,qadm,qins,qslots,_,uReg,uPaid,uExp,vReg,vPaid,vExp,
    readV,readU,compU,_,qclosedOf,⟨adm₀,ok,pos,can,t,ht,hK',hidx,hS⟩,free'',hfree'',roomU⟩ :=
    Retention.zero_section_admitted_at calculus step out posK admOut keepOut vK regK paidK compK hpw₀ free' roomK₀ smallK
  subst hK'
  have qclosed : q.ClosedThroughFront (((v₀ ∘ v) ∘ u) ∘ S₀.index) false := qclosedOf.2 outFront late
  -- the matched prefix continued by the store and the selection
  have quietS : S₀.QuietPrelude 0 S₀.changes.length := by
    refine ⟨Nat.zero_le _,le_rfl,?_⟩
    intro c hc
    rw [changesS] at hc
    simp at hc
    rcases hc with rfl | rfl <;> exact ⟨rfl,fun h => by cases h⟩
  have structS : ∀ c ∈ S₀.changes, c.Structural := by
    intro c hc
    rw [changesS] at hc
    simp at hc
    rcases hc with rfl | rfl <;> trivial
  have chargesS := S₀.width_unit_store_select_charges vK plainS hitsS changesS paidK
    ((w.current J ∘ J.anchors.point) ∘ J.indexAt K G.earlier)
    ((G.width_at_kept matched.kept w vK readK).mono fun _ h => h.symm)
  obtain ⟨data',matched',_⟩ := matched.extend_quiet calculus charges S₀ plainS hitsS quietS structS dimK chargesS
  have qp : q.sameInsertion p := Retention.sameInsertion_trans qins insOut
  have lowerFree : (center.block.retention.compose q).sameInsertion (Q.retention.compose p) :=
    Retention.sameInsertion.compose (p := center.block.retention) (q := q) insQ qp
      (C₀.earlier.trans sec₀.2.2.2.1) (Q.earlier.trans hW') ((G.extend S₀).earlier.trans sec.2.2.2.1)
  have headI : center.augmented.instructions[W.path.length]? = some firstStore := by
    have len : W.path.length < W'.instructions.length := by
      exact (List.getElem?_eq_some_iff.mp atHead).choose
    rw [step.instructions, List.getElem?_append_left len]
    exact atHead
  have qAnchor := anchored.descend qp (Q.earlier.trans hW')
    ((G.extend S₀).earlier.trans sec.2.2.2.1) headI noOpen
  have cutsKeep (cuts : X.history.chain.cutsKeepSlices) :
      U₀.history.chain.cutsKeepSlices ∧
        (((rightStored vK.unit adm₀ ok pos can).selectAnchors t ht).history.chain.cutsKeepSlices) := by
    have old : U₀.history.chain.cutsKeepSlices := by
      apply C₀.earlier.cutsKeepSlices_uncut cuts
      rw [← C₀.expands, List.drop_left, list₀]
      exact thicknessList_noCut X.ordinaryStores X.ordinaryStores_absorbs f₀ b₀ c₀ L₀ Y e₀ l₀ a z bY uY
    have middle := outClosed.closed.cutsKeepSlices (gclosed.cutsKeepSlices old)
    have tail := S₀.uncut_of_changes (by
      intro c hc
      rw [changesS] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> intro bad <;> cases bad)
    exact ⟨old,S₀.earlier.cutsKeepSlices_uncut middle tail⟩
  refine ⟨U₀,_,C₀,G.extend S₀,data',pw,matched',U,q,(v ∘ u) ∘ S₀.index,uU,(hv.comp hu).comp S₀.index_strict,
    qadm,qclosed,qAnchor,uReg,uPaid,?_,?_,cutsKeep,?_⟩
  · -- the comparable floor of the lower width
    refine compU.congr_right ?_
    have tend : Tendsto (fun c => v₀ (v (u (S₀.index c)))) atTop atTop :=
      (subStrict.comp S₀.index_strict).tendsto_atTop
    filter_upwards [tend.eventually floors] with c hc
    simp only [Function.comp_apply]
    rw [time]
    exact hc.symm
  · refine ⟨pw₀,hpw₀,?_⟩
    rw [frozenSlice_congr_val (fun j => q.free (center.block.retention.free (heldLower j))) free'' rfl ?_]
    · exact roomU
    · intro j
      rw [hfree'',hfree']
      have h := heq_embedding_val (C₀.earlier.trans sec₀.2.2.2.1).counts.2
        ((G.extend S₀).earlier.trans sec.2.2.2.1).counts.2 lowerFree.2.1 (heldLower j)
      have read : Fin.cast (C₀.earlier.trans sec₀.2.2.2.1).counts.2.symm (heldLower j) = held j :=
        Fin.ext (heldPosition j)
      rw [read] at h
      exact h.symm
  · -- the lifts of the lower members
    intro e fixed accuracy E C L st members firsts
    have restrictClock : W'.indexAt center.augmented hW' = id := step.section_clock rfl hW'
    have longer : U₀.path.length < ((rightStored vK.unit adm₀ ok pos can).selectAnchors t ht).path.length := by
      have h₁ := gstart.path_length_le
      have h₂ := admOut.toReplays.starts.path_length_le
      have h₃ := congrArg List.length S₀.expands
      rw [changesS] at h₃
      simp [Endpoint.instructions,Change.instructions] at h₃
      omega
    have anchorStored : ((out.storeRight vK.unit adm₀ ok pos can).selectRight ht).Anchored := by
      obtain ⟨I₀,J₀,a,clock,strict,closed,past,later,same,front⟩ := outAnchor
      have ins : ((out.storeRight vK.unit adm₀ ok pos can).selectRight ht).sameInsertion out :=
        Retention.sameInsertion.of_storeSelect vK.unit adm₀ ok pos can ht
          ⟨HEq.rfl,HEq.rfl,admOut.passive,rfl⟩
      exact ⟨I₀,J₀,a,clock,strict,closed,past,later.trans S₀.earlier,Retention.sameInsertion_trans ins same,front⟩
    have lift : ∀ x, ∃ R : LiftRequest U₀ ((rightStored vK.unit adm₀ ok pos can).selectAnchors t ht) (L x),
        AdmittedThicknessLift R matched' i uU plan tolerance ∧
        R.retention = g.compose ((out.storeRight vK.unit adm₀ ok pos can).selectRight ht) ∧ R.width = v' ∧
        R.mode = .thickness (0 : Space U.n) 0
          (⟨cast (congrArg (fun l => Width (((rightStored vK.unit adm₀ ok pos can).selectAnchors t ht).d+1)
            l ((rightStored vK.unit adm₀ ok pos can).selectAnchors t ht).m
            ((rightStored vK.unit adm₀ ok pos can).selectAnchors t ht).k) sec.1) v',tolerance+3,by omega⟩ :
            ThicknessFloor (((rightStored vK.unit adm₀ ok pos can).selectAnchors t ht).d+1) U.n
              ((rightStored vK.unit adm₀ ok pos can).selectAnchors t ht).m
              ((rightStored vK.unit adm₀ ok pos can).selectAnchors t ht).k) := by
      intro x
      have member := members x
      rw [show v₀ ∘ ((v ∘ u) ∘ S₀.index) = (((v₀ ∘ v) ∘ u) ∘ storeClock vK.unit ok can) ∘ t by
        funext c; simp only [Function.comp_apply,hidx]] at member
      have compV := (S₀.replayed_comparable (plainS.anchorsKept_of_hits hitsS) vK v' readV compK)
      exact stored_admitted_lift solved center i Q C₀ plain₀ G p w vK.unit adm₀ ok pos can ht S₀ plainS hitsS hS
        matched' hret out admOut.toReplays
        (outClosed.storeSelect admOut.toReplays.chronological admOut.room late vK.unit adm₀ ok pos can ht)
        trace insOut slotsOut sec₀ sec₀.index_id hW' restrictClock strictB insQ Qslots
        g gclosed gins gslots gclock
        (fun closed => closed.starts_of_firstCompared (anchorStored.firstCompared_compose gclosed)) galong longer sec sec.index_id q qadm.passive qins qslots vK readK v' vReg vPaid
        readV (vExp.trans expK) uU readU (uExp.trans expK) hn hk hrefs im ik plan tolerance hplan centerRead dimU
        (wc := fun c => wc (tc ((center.block.clock ∘ ((((v₀ ∘ v) ∘ u) ∘ storeClock vK.unit ok can) ∘ t)) c)))
        (Eventually.of_forall fun c => lastU _) compV
        (by
          intro N
          have tend : Tendsto (fun c => (((v₀ ∘ v) ∘ u) ∘ storeClock vK.unit ok can) (t c)) atTop atTop :=
            ((subStrict.comp (storeClock_strict vK.unit ok can)).comp ht).tendsto_atTop
          have idx : ∀ c, K.indexAt _ S₀.earlier c = storeClock vK.unit ok can (t c) := by
            intro c
            have h : S₀.index c = storeClock vK.unit ok can (t c) := congrFun hidx c
            rw [← h,plainS.index]
          filter_upwards [tend.eventually (floorAt N),tend.eventually sgB] with c h₁ h₂
          change |wc (tc (center.block.clock ((((v₀ ∘ v) ∘ u) ∘ storeClock vK.unit ok can) (t c))))| ≤
            (δ.value (Q.clock (W.indexAt W' Q.earlier (v₀ (v (J.indexAt K G.earlier
              (K.indexAt _ S₀.earlier c))))))) ^ N
          rw [time,idx,← h₂]
          exact h₁)
        (Eventually.of_forall fun _ => ⟨δ.positive _,δ.small _⟩) (C x) (L x) member (firsts x)
    choose R hR using lift
    exact ⟨R,fun x => (hR x).1,fun x => (hR x).2.2.2.trans (hR 0).2.2.2.symm,
      fun x => (hR x).2.2.1.trans (hR 0).2.2.1.symm,fun x => (hR x).2.1.trans (hR 0).2.1.symm⟩


/-- Taking all the old free coordinates gives the fully frozen geometry. -/
theorem ThicknessGeometryOn.to_full {X I V : Endpoint source} {i : Fin (X.d+1)} {δ : NumericalWidth}
    {B : Segment X I V} {center : ActiveCenter source} {refs : Fin center.count ↪ Fin (I.n+I.k)}
    {plan : List (PendingStep I.m I.k)} {clock clock₁ : ℕ → ℕ} {θ : NumericalWidth}
    (hk : X.k = center.physical.k)
    (geometry : ThicknessGeometryOn (flag := .keep) i δ B center refs plan clock θ clock₁ id (Fin.cast hk)) :
    ThicknessGeometry i δ B center refs plan clock θ clock₁ := by
  intro J p v hv admitted closedP width regular moderate comp room tolerance order
  obtain ⟨Y,K,A₀,G,data,pw,matched,U,q,v',u,hv',qadm,qclosed,_,ureg,umod,ucomp,uroom,_,lift⟩ :=
    geometry J p v hv admitted closedP closedP.closedThrough.anchored width regular moderate comp room tolerance order
  refine ⟨Y,K,A₀,G,data,pw,matched,U,q,v',u,hv',qadm,qclosed,ureg,umod,ucomp,?_,lift⟩
  obtain ⟨power, one, hr⟩ := uroom
  refine ⟨power,one,?_⟩
  rw [← frozenSlice_congr_val (fun j => q.free (center.block.retention.free (Fin.cast hk j)))
    (fun j => q.free (center.block.retention.free j)) hk (fun _ => rfl)]
  exact hr

#print axioms ThicknessGeometryOn.to_full

#print axioms thickness_geometry_of_storedC_on

end Hilbert16.CleanRoom
