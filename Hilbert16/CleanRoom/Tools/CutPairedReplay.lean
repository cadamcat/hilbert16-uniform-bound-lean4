import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestCorrectionLift
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestSingleNarrow
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AdmittedReplay
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedSteps
import Hilbert16.CleanRoom.Tools.ClosedStoreAdjust
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.MatchedRoomHistory
import Hilbert16.CleanRoom.Tools.NamedReplayAdvance
import Hilbert16.CleanRoom.Tools.PairedCorrectionReplay
import Hilbert16.CleanRoom.Tools.PairedCorrectionSuffix
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.ReplayDirectAdjustment
import Hilbert16.CleanRoom.Tools.ReplayNamedSelection
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionFreeIdentity
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Tools.SliceCorrectionRegime
import Hilbert16.CleanRoom.Tools.StagedPairedReplay
import Hilbert16.CleanRoom.Transport
/-! # Replaying a correction whose selection stands before product cuts

A correction of a calculation follows a selection, possibly with product cuts
between them. The replay of such a run is one selection, one cut for each
cut, and one correction. The replaying selection is chosen once the
correction to follow is known: it is the old selection read on the replaying
chart, further restricted so that the replayed corrected points form a regime.
A product cut keeps the anchors and cuts the real domain to a product. The
corrected points of the old chart lie in each old cut, since they form a regime
of its last chart; their replays lie in the matched cuts, the full retained
preimages of the old cuts in the current room. So the replayed corrected
points form a regime on every replayed cut, and the correction is replayed
without a further selection. Hence a continuation in which every correction
follows a selection up to product cuts is replayed operation by operation.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:35–58,138–155,254–269,383–401,636–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

section Regime

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {U : Set (Space n)} {W : Set (Space k)} {x : ℕ → Space (n + k)}

/-- A regime of a cut core is a regime of the core. -/
theorem RegimeAt.of_recut {h : Inside K U W} (r : RegimeAt (recut K U W h) x) : RegimeAt K x := by
  obtain ⟨B, rfl⟩ := r
  exact ⟨⟨B.point, fun q => h.2.2.2 (B.admissible q), B.ordinary_converges, B.flag, B.flag_saturated,
    B.flag_scale, B.flag_background⟩, rfl⟩

/-- A regime of a core inside a product is a regime of the cut core. -/
theorem RegimeAt.recut (h : Inside K U W) (r : RegimeAt K x) (inside : ∀ a, x a ∈ productSet U W) :
    RegimeAt (recut K U W h) x := by
  obtain ⟨B, rfl⟩ := r
  exact ⟨⟨B.point, inside, B.ordinary_converges, B.flag, B.flag_saturated, B.flag_scale,
    B.flag_background⟩, rfl⟩

end Regime

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Retention

open private Hilbert16.CleanRoom.Retention.narrow from Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing

variable {E D J : Endpoint source} {p : Retention E D} {sub track : ℕ → ℕ}

set_option maxHeartbeats 3500000 in
/-- `replay_named_narrow`, which also keeps the regimes of corrected points: a
point sequence of the replaying chart, lifted by the retained correction of an
old offset, which forms a regime there and whose old reading lies in the old
cut, forms a regime on the replayed cut. -/
theorem replay_named_narrow_regime [flag : Retention.StoreFlag] {U : Set (Space E.n)} {W : Set (Space E.k)}
    (cut : Stage.cuttable E.slots U W) (points : ∀ a, E.anchors.point a ∈ productSet U W)
    (same : p.SameStage sub) (passive : p.Passive) (embedded : p.EmbeddedFreeSteps sub)
    (before : p.MatchesAlongFree) (bg : p.BackgroundSeries)
    (hit : ∀ a, p.project (D.anchors.point a) = E.anchors.point (sub a))
    (keep : p.KeepsAddedAt J track)
    (cuts : D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E.field.core.freeDomain)) :
    Reached source fun V => V.first = D.first ∧
      ∃ out : Retention (E.narrowTo U W cut points) V,
        out.sameInsertion p ∧ (∃ j, p.StepRecord out (.narrow U W) j) ∧ out.Passive ∧ out.SameStage sub ∧ out.MatchesAlongFree ∧
        out.BackgroundSeries ∧ out.EmbeddedFreeSteps sub ∧
        (∀ a, out.project (V.anchors.point a) = (E.narrowTo U W cut points).anchors.point (sub a)) ∧
        out.KeepsAddedAt J track ∧ V.history.chain.cutsAdmit
          (fun x : Space V.k => x ∘ out.free ∈ (E.narrowTo U W cut points).field.core.freeDomain) ∧
        p.ClosesTo out sub sub ∧
        (∃ g : D.Earlier V, D.indexAt V g = id) ∧
        ∀ o : ℕ → Space (E.n + E.k),
          RegimeAt D.field.core (fun a => D.anchors.point a + p.liftCorrection (o a)) →
          (∀ a, E.anchors.point (sub a) + o a ∈ productSet U W) →
          RegimeAt V.field.core (fun a => V.anchors.point a + out.liftCorrection (o a)) := by
  let O := D.field.core.ordinaryDomain ∩ (fun x : Space D.n => x ∘ p.ordinary) ⁻¹' U
  let S := D.field.core.freeDomain ∩ (fun x : Space D.k => x ∘ p.free) ⁻¹' W
  obtain ⟨_,ord,free,refined,newCut⟩ := p.narrow_rooms_exact hit (cut.choose 0) points
  let E' := E.narrowTo U W cut points
  let D' := D.narrowTo O S newCut refined
  let out := p.narrow cut newCut points refined
  have oldPath : E'.path = Position.append E E.path (.narrow U W) id id := by cases E; rfl
  have newPath : D'.path = Position.append D D.path (.narrow O S) id id := by cases D; rfl
  obtain ⟨old,oldMap,oldTime⟩ := Endpoint.at_last_step oldPath
  obtain ⟨new,newMap,newTime⟩ := Endpoint.at_last_step newPath
  have left : E'.path = Position.append E E.path (.narrow U W) (E.inputAt E' old) (E.indexAt E' old) := by
    rw [oldMap,oldTime]
    exact oldPath
  have right : D'.path = Position.append D D.path (.narrow O S) (D.inputAt D' new) (D.indexAt D' new) := by
    rw [newMap,newTime]
    exact newPath
  have path : out.EmbeddedFreeSteps sub := by
    refine embedded.append_nonstore same (out := out) ⟨HEq.rfl,HEq.rfl,passive,rfl⟩ rfl
      (fun _ => rfl) old new left right ?_ rfl ?_ ?_
    · right; right; right; right; right; left
      exact ⟨U,W,O,S,rfl,rfl,ord,free⟩
    · rw [oldTime,newTime]
      exact fun _ => rfl
    · intro a b
      have inputE : E.inputAt E' a = id := oldMap
      have inputD : D.inputAt D' b = id := newMap
      rw [inputE,inputD]
      exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl
  have action : p.step (.narrow U W) (.narrow O S) := by
    right; right; right; right; right; left
    exact ⟨U,W,O,S,rfl,rfl,ord,free⟩
  refine D'.reached _ ⟨D.first_narrowTo O S newCut refined,out,⟨HEq.rfl,HEq.rfl,passive,rfl⟩,
    ⟨.narrow O S,StepRecord.of_slots action (ActualStep.narrow D O S newCut refined)
      ⟨HEq.rfl,HEq.rfl,passive,rfl⟩ passive rfl (fun _ => rfl) (by
        intro o n
        have inE : E.inputAt E' o = id := oldMap
        have inD : D.inputAt D' n = id := newMap
        rw [inE,inD]
        exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun x => rfl)⟩,
    passive,p.sameStage_narrow cut newCut points refined same ord free,
    MatchesAlongFree.narrow p before cut newCut points refined,bg,path,hit,keep,?_,?_,⟨new,newTime⟩,?_⟩
  change D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ W) ∧
    ∀ x ∈ D.field.core.freeDomain, x ∘ p.free ∈ W → x ∈ S
  refine ⟨D.history.chain.cutsAdmit_mono cuts (fun x hx => ?_), fun x hx hx' => ⟨hx,hx'⟩⟩
  let y : Space (E.n+E.k) := Fin.append E.b (x ∘ p.free)
  have reading : (fun j => y (Fin.natAdd E.n j)) = x ∘ p.free := funext fun _ => Fin.append_right _ _ _
  have here : y ∈ productSet U W := by
    refine ⟨by simpa only [y,Fin.append_left] using (cut.choose 0).2.1,?_⟩
    rwa [reading]
  have old := ((E.field.core.real_domain_product y).mp ((cut.choose 0).2.2.2 here)).2
  rwa [reading] at old
  refine ⟨fun _ closed => ?_, fun _ closed => ?_⟩
  · exact closed.advance old new ⟨HEq.rfl,HEq.rfl,passive,rfl⟩
      (p.sameStage_narrow cut newCut points refined same ord free) passive
      (MatchesAlongFree.narrow p before cut newCut points refined)
      (fun r => r.narrow cut newCut points refined ord free
        (MatchesAlongFree.narrow p before cut newCut points refined))
      (fun pairs c r nm => by
        refine pairs.append_nonstore c r nm same (out := out) ⟨HEq.rfl,HEq.rfl,passive,rfl⟩ rfl
          (fun _ => rfl) old new left right action rfl ?_ ?_ (fun h => Bool.noConfusion h)
          (.of_preimage fun _ hx hx' => ⟨hx, hx'⟩)
        · rw [oldTime,newTime]
          exact fun _ => rfl
        · intro a b
          have inputE : E.inputAt E' a = id := oldMap
          have inputD : D.inputAt D' b = id := newMap
          rw [inputE,inputD]
          exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl)
  · exact closed.advance old new ⟨HEq.rfl,HEq.rfl,passive,rfl⟩
      (p.sameStage_narrow cut newCut points refined same ord free) passive
      (MatchesAlongFree.narrow p before cut newCut points refined)
      (fun r => r.narrow cut newCut points refined ord free
        (MatchesAlongFree.narrow p before cut newCut points refined))
      (fun pairs c r nm => by
        refine pairs.append_nonstore c r nm same (out := out) ⟨HEq.rfl,HEq.rfl,passive,rfl⟩ rfl
          (fun _ => rfl) old new left right action rfl ?_ ?_ (fun h => Bool.noConfusion h)
          (.of_preimage fun _ hx hx' => ⟨hx, hx'⟩)
        · rw [oldTime,newTime]
          exact fun _ => rfl
        · intro a b
          have inputE : E.inputAt E' a = id := oldMap
          have inputD : D.inputAt D' b = id := newMap
          rw [inputE,inputD]
          exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl)

  · intro o reg mem
    have inside : ∀ a, D.anchors.point a + p.liftCorrection (o a) ∈ productSet O S := by
      obtain ⟨B, hB⟩ := reg
      intro a
      have real : D.anchors.point a + p.liftCorrection (o a) ∈ D.field.core.realDomain := by
        have h := B.admissible a
        rw [hB] at h
        exact h
      obtain ⟨ordD, freeD⟩ := (D.field.core.real_domain_product _).mp real
      have hproj : p.project (D.anchors.point a + p.liftCorrection (o a)) = E.anchors.point (sub a) + o a := by
        rw [p.project_add, hit a, p.project_liftCorrection]
      have old := mem a
      rw [← hproj] at old
      obtain ⟨oldU, oldW⟩ := old
      refine ⟨⟨ordD, ?_⟩, ⟨freeD, ?_⟩⟩
      · rw [show (fun j => p.project (D.anchors.point a + p.liftCorrection (o a)) (Fin.castAdd E.k j)) =
          D.field.ordinaryInput (D.anchors.point a + p.liftCorrection (o a)) ∘ p.ordinary from
          funext fun _ => Fin.append_left _ _ _] at oldU
        exact oldU
      · rw [show (fun j => p.project (D.anchors.point a + p.liftCorrection (o a)) (Fin.natAdd E.n j)) =
          D.field.freeInput (D.anchors.point a + p.liftCorrection (o a)) ∘ p.free from
          funext fun _ => Fin.append_right _ _ _] at oldW
        exact oldW
    exact RegimeAt.recut (newCut.choose 0) reg inside

#print axioms replay_named_narrow_regime

end Retention

/-- Every correction of a list of operations follows a selection, with only
product cuts between the two. -/
def Instruction.SelectsBeforeCorrectionsUpToCuts (is : List Instruction) : Prop :=
  ∀ j : ℕ, is[j]? = some Instruction.adjust → ∃ j' : ℕ, j' < j ∧ is[j']? = some Instruction.select ∧
    ∀ t : ℕ, j' < t → t < j → ∃ c : Instruction, is[t]? = some c ∧ c.IsCut

/-- Corrections which follow selections follow them up to cuts. -/
theorem Instruction.SelectsBeforeCorrections.upToCuts {is : List Instruction}
    (h : Instruction.SelectsBeforeCorrections is) : Instruction.SelectsBeforeCorrectionsUpToCuts is := by
  intro j hj
  obtain ⟨j', rfl, sel⟩ := h j hj
  exact ⟨j', by omega, sel, fun t h₁ h₂ => by omega⟩

/-- A move is not a product cut. -/
theorem Move.instruction_not_cut {n l : ℕ} {b : Space n} {c : Space l} (M : Move b c) :
    ¬ M.instruction.IsCut := by
  cases M <;> exact id

/-- A run of actual product cuts from a chart. -/
inductive CutSteps (E₁ : Endpoint source) : Endpoint source → List Instruction → Prop
  | nil : CutSteps E₁ E₁ []
  | snoc {E₂ E₃ : Endpoint source} {is : List Instruction} {i : Instruction}
      (rest : CutSteps E₁ E₂ is) (step : ActualStep E₂ E₃ i) (cut : i.IsCut) :
      CutSteps E₁ E₃ (is ++ [i])

namespace CutSteps

variable {E₁ E₂ : Endpoint source} {is : List Instruction}

/-- A run of cuts appends its cuts to the instructions. -/
theorem instructions (h : CutSteps E₁ E₂ is) : E₂.instructions = E₁.instructions ++ is := by
  induction h with
  | nil => simp
  | snoc _ step _ ih => rw [step.instructions, ih, List.append_assoc]

/-- A run of cuts ends at a later chart on the same anchors. -/
theorem earlier (h : CutSteps E₁ E₂ is) : ∃ g : E₁.Earlier E₂, E₁.indexAt E₂ g = id := by
  induction h with
  | nil => exact ⟨Or.inl rfl, Endpoint.indexAt_refl _⟩
  | @snoc E₂ E₃ is i _ step cut ih =>
    obtain ⟨g, hg⟩ := ih
    cases step
    case narrow O S cut' points =>
      have path : (E₂.narrowTo O S cut' points).path = Position.append E₂ E₂.path (.narrow O S) id id := by
        cases E₂; rfl
      obtain ⟨g', _, hg'⟩ := Endpoint.at_last_step path
      exact ⟨g.trans g', by rw [Endpoint.indexAt_trans g g', hg, hg', Function.comp_id]⟩
    all_goals first | exact False.elim cut | exact (Move.instruction_not_cut _ cut).elim

end CutSteps

variable {E D J : Endpoint source}

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Replay a selection followed by product cuts, with the selection chosen for
a correction which follows the cuts: the old selection read on the replaying
chart, further restricted so that the replayed corrected points form a regime
on the last replayed cut. -/
theorem Retention.replay_select_cuts_regime [flag : Retention.StoreFlag] {s : ℕ → ℕ} (hs : StrictMono s)
    (p : Retention E D) {u v w : ℕ → ℕ} (cofinal : StrictMono (v ∘ w))
    (data : p.NamedReplayData J (s ∘ (v ∘ w)) (u ∘ w)) (slice : D.FirstSlice) {Cond : Bool → Prop}
    (closed : ∀ strict, Cond strict → p.ClosedThrough (s ∘ (v ∘ w)) strict)
    {E₂ : Endpoint source} {is : List Instruction} (cuts : CutSteps (E.selectAnchors s hs) E₂ is) :
    ∀ offset : ℕ → Space (E₂.n+E₂.k), Tendsto offset atTop (𝓝 0) →
      (∀ a i, offset a (Fin.natAdd E₂.n (E₂.oldFree i)) = 0) →
      RegimeAt (E₂.slots 0).core (fun a => E₂.anchors.point a + offset a) →
    Reached source fun V => ∃ (out : Retention E₂ V) (z : ℕ → ℕ),
      out.sameInsertion p ∧ out.NamedReplayData J ((v ∘ w) ∘ z) ((u ∘ w) ∘ z) ∧
      (∃ h : D.Earlier V, D.indexAt V h = z) ∧ (p.ExtraStoresWidths → out.ExtraStoresWidths) ∧
      p.ClosesTo out (s ∘ (v ∘ w)) ((v ∘ w) ∘ z) ∧
      (∃ js, p.StagedTrace Cond out (.select :: is) js) ∧
      RegimeAt V.field.core (fun a => V.anchors.point a + out.liftCorrection (offset (((v ∘ w) ∘ z) a))) := by
  obtain ⟨pass,same,room,bg,steps,hits,added,cutsP⟩ := data
  induction cuts with
  | nil =>
    intro offset small fixed ok
    obtain ⟨_,_,same₁,_,_,_,hits₁,_,cuts₁,_⟩ :=
      Retention.replay_named_selection (p := p) hs strictMono_id cofinal (fun _ => rfl) same pass steps room bg
        hits added cutsP
    have slice₁ : (D.selectAnchors id strictMono_id).FirstSlice :=
      slice.of_first_eq (D.first_selectAnchors id strictMono_id).symm
    obtain ⟨z,hz,regime⟩ := Retention.exists_correction_regime_of_slice
      (p := p.selectAnchors hs strictMono_id) offset small fixed ok same₁ hits₁ cuts₁ slice₁
    let D₂ := D.selectAnchors z hz
    let q := p.selectAnchors hs hz
    obtain ⟨ins₂,pass₂,same₂,room₂,bg₂,steps₂,hits₂,added₂,cuts₂,closed₂,⟨g₂,time₂⟩⟩ :=
      Retention.replay_named_selection (p := p) hs hz (cofinal.comp hz) (fun _ => rfl) same pass steps room bg
        hits added cutsP
    have regime₂ : RegimeAt D₂.field.core (fun a =>
        D₂.anchors.point a + q.liftCorrection (offset (((v ∘ w) ∘ z) a))) := regime
    have selectAction : p.step .select .select := by
      right; right; right; right; right; right; left
      exact ⟨rfl,rfl⟩
    have selectRecord : p.StepRecord q .select .select :=
      Retention.StepRecord.of_slots selectAction (ActualStep.select D z hz) ins₂ pass₂ rfl (fun _ => rfl) (by
        intro o n
        have inE : E.inputAt (E.selectAnchors s hs) o = id := E.history.subsequence_inputAt s hs o
        have inD : D.inputAt D₂ n = id := D.history.subsequence_inputAt z hz n
        rw [inE,inD]
        exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun x => rfl)
    exact D₂.reached _ ⟨q,z,ins₂,⟨pass₂,same₂,room₂,bg₂,steps₂,hits₂,added₂,cuts₂⟩,⟨g₂,time₂⟩,
      selectRecord.extraStores (ActualStep.select E s hs),closed₂,
      ⟨[.select],.cons (ActualStep.select E s hs) pass selectRecord
        (fun _ => ⟨⟨_,same⟩,room,fun strict h => ⟨_,closed strict h⟩⟩) (.nil q)⟩,regime₂⟩
  | @snoc E₂ E₃ is i rest step cut ih =>
    cases step
    case narrow O S cutO points =>
      rintro (offset : ℕ → Space (E₂.n + E₂.k)) small fixed ok
      have ok₂ : RegimeAt (E₂.slots 0).core (fun a => E₂.anchors.point a + offset a) :=
        RegimeAt.of_recut (K := (E₂.slots 0).core) (U := O) (W := S) (h := cutO.choose 0) ok
      have inside : ∀ a, E₂.anchors.point a + offset a ∈ productSet O S := by
        obtain ⟨B, hB⟩ := ok
        intro a
        have h := B.admissible a
        rw [hB] at h
        exact h
      apply Reached.elim (ih offset small fixed ok₂)
      rintro V ⟨out,z,sameO,⟨pass',stage',room',bg',steps',hits',added',cuts'⟩,⟨g,time⟩,widths,closedO,
        ⟨js,trace⟩,regime⟩
      apply Reached.elim (Retention.replay_named_narrow_regime (p := out) cutO points stage' pass' steps' room'
        bg' hits' added' cuts')
      rintro V' ⟨_,out',ins',⟨j,record⟩,pass'',stage'',room'',bg'',steps'',hits'',added'',cuts'',closed',
        ⟨g',time'⟩,transport⟩
      have regime' := transport (fun a => offset (((v ∘ w) ∘ z) a)) regime (fun a => inside _)
      refine V'.reached _ ⟨out',z,Retention.sameInsertion_trans ins' sameO,
        ⟨pass'',stage'',room'',bg'',steps'',hits'',added'',cuts''⟩,
        ⟨g.trans g',by rw [Endpoint.indexAt_trans g g',time,time',Function.comp_id]⟩,
        fun hw => record.extraStores (ActualStep.narrow E₂ O S cutO points) (widths hw),
        ⟨fun strict h => closed'.1 strict (closedO.1 strict h),fun strict h => closed'.2 strict (closedO.2 strict h)⟩,
        ⟨js ++ [j],trace.append (.cons (ActualStep.narrow E₂ O S cutO points) pass' record
          (fun _ => ⟨⟨_,stage'⟩,room',fun strict h => ⟨_,closedO.1 strict (closed strict h)⟩⟩) (.nil out'))⟩,
        regime'⟩
    all_goals first | exact False.elim cut | exact (Move.instruction_not_cut _ cut).elim

#print axioms Retention.replay_select_cuts_regime

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Replay a selection followed by product cuts and a correction as one
selection, one cut for each cut, and one correction, recording the stage of
the running comparison before the selection and before each cut. -/
theorem ActualStep.replay_select_cuts_adjust_staged [flag : Retention.StoreFlag] {E₁ E₂ E₃ : Endpoint source} {i₁ i₂ : Instruction}
    {is : List Instruction} (step₁ : ActualStep E E₁ i₁) (h₁ : i₁ = .select) (cuts : CutSteps E₁ E₂ is)
    (step₂ : ActualStep E₂ E₃ i₂) (h₂ : i₂ = .adjust)
    (past : E.Earlier E₃) (p : Retention E D) {u v w : ℕ → ℕ} (cofinal : StrictMono (v ∘ w))
    (data : p.NamedReplayData J (E.indexAt E₃ past ∘ (v ∘ w)) (u ∘ w))
    (slice : D.FirstSlice) {Cond : Bool → Prop}
    (closed : ∀ strict, Cond strict → p.ClosedThrough (E.indexAt E₃ past ∘ (v ∘ w)) strict) :
    p.StagedAdvance E₃ J (v ∘ w) (u ∘ w) Cond (i₁ :: (is ++ [i₂])) := by
  cases step₁
  case select s hs =>
    cases step₂
    case adjust offset small fixed ok =>
      have path : (E₂.adjustCoordinates offset small fixed ok).path =
          Position.append E₂ E₂.path .adjust id id := by
        cases E₂; rfl
      obtain ⟨ga,_,timeA⟩ := Endpoint.at_last_step path
      obtain ⟨gc,timeC⟩ := cuts.earlier
      have g₁ : E.Earlier (E.selectAnchors s hs) := E.history.subsequence_earlier s hs
      have tick : E.indexAt _ past = s := by
        have sel : E.indexAt (E.selectAnchors s hs) g₁ = s := E.history.subsequence_indexAt s hs g₁
        rw [show past = g₁.trans (gc.trans ga) from Subsingleton.elim _ _,Endpoint.indexAt_trans g₁ (gc.trans ga),
          Endpoint.indexAt_trans gc ga,timeA,timeC,sel,Function.comp_id,Function.comp_id]
      rw [tick] at data closed
      apply Reached.elim (Retention.replay_select_cuts_regime hs p cofinal data slice closed cuts
        offset small fixed ok)
      rintro V ⟨q,z,insQ,⟨pass₂,same₂,room₂,bg₂,steps₂,hits₂,added₂,cuts₂⟩,⟨g₂,time₂⟩,widthsQ,closedQ,
        ⟨js,trace⟩,regime₂⟩
      apply Reached.elim (Retention.replay_direct_adjustment (p := q) offset small fixed ok regime₂ same₂ pass₂
        steps₂ room₂ bg₂ hits₂ added₂ cuts₂)
      rintro V' ⟨_,out,insO,slotsO,actO,mapsO,passO,sameO,roomO,bgO,stepsO,hitsO,addedO,cutsO,⟨gO,timeO⟩⟩
      have adjustAction : q.step .adjust .adjust := by simp [Retention.step]
      have adjustRecord : q.StepRecord out .adjust .adjust :=
        Retention.StepRecord.of_slots adjustAction actO insO passO rfl (fun x => slotsO _) mapsO
      refine V'.reached _ ⟨out,z,Retention.sameInsertion_trans insO insQ,
        ⟨passO,sameO,roomO,bgO,stepsO,hitsO,addedO,cutsO⟩,
        ⟨g₂.trans gO,by rw [Endpoint.indexAt_trans g₂ gO,time₂,timeO,Function.comp_id]⟩,
        fun widths => adjustRecord.extraStores (ActualStep.adjust E₂ offset small fixed ok) (widthsQ widths),
        fun past' => ?_,
        ⟨js ++ [.adjust],trace.append (.cons (ActualStep.adjust E₂ offset small fixed ok) pass₂ adjustRecord
          (fun h => False.elim h) (.nil out))⟩⟩
      rw [show past' = past from Subsingleton.elim _ _,tick]
      exact ⟨fun strict h => (closedQ.1 strict h).adjust insO slotsO actO mapsO passO sameO roomO,
        fun strict h => (closedQ.2 strict h).adjust insO slotsO actO mapsO passO sameO roomO⟩
    all_goals first | cases h₂ | exact (Move.instruction_ne_adjust _ h₂).elim
  all_goals first | cases h₁ | exact (Move.instruction_ne_select _ h₁).elim

#print axioms ActualStep.replay_select_cuts_adjust_staged

namespace Endpoint.Earlier

variable {I : Endpoint source}

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- From a specified reached comparison whose chart has a refined first
chart, replay a continuation whose corrections follow selections up to
product cuts, operation by operation, recording the stage of each running
comparison. -/
theorem replay_paired_cuts_suffix_staged [flag : Retention.StoreFlag] (past : I.Earlier E) (p : Retention I D)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    {u v : ℕ → ℕ} (hv : StrictMono v) (slice : D.FirstSlice)
    (paired : Instruction.SelectsBeforeCorrectionsUpToCuts (E.instructions.drop I.path.length))
    (data : p.NamedReplayData J (I.indexAt E past ∘ v) u) :
    p.StagedAdvance E J v u (fun strict => p.ClosedThrough (I.indexAt E past ∘ v) strict)
      (E.instructions.drop I.path.length) := by
  let Claims (V : Endpoint source) :=
    ∀ (atV : I.Earlier V) (v : ℕ → ℕ), StrictMono v → p.NamedReplayData J (I.indexAt V atV ∘ v) u →
      p.StagedAdvance V J v u (fun strict => p.ClosedThrough (I.indexAt V atV ∘ v) strict)
        (V.instructions.drop I.path.length)
  have begin : Claims I := by
    intro h r _ known
    have same : I.indexAt I h = id := Endpoint.indexAt_refl h
    rw [same,Function.id_comp] at known
    have none : I.instructions.drop I.path.length = [] :=
      List.drop_of_length_le (by simp [Endpoint.instructions])
    exact D.reached _ ⟨p,id,⟨HEq.rfl,HEq.rfl,known.passive,rfl⟩,known,
      ⟨Or.inl rfl,Endpoint.indexAt_refl _⟩,id,
      fun past => ⟨fun _ closed => by rw [Endpoint.indexAt_refl past,Function.id_comp] at closed; exact closed,
        fun _ closed => by rw [Endpoint.indexAt_refl past,Function.id_comp] at closed; exact closed⟩,
      [],by rw [none]; exact .nil p⟩
  have lenOf {U : Endpoint source} (atU : I.Earlier U) : I.path.length ≤ U.instructions.length := by
    rcases atU with eq | ⟨r,hr,eq⟩
    · subst eq
      simp [Endpoint.instructions]
    · subst eq
      simpa [Endpoint.instructions] using (U.ordered.length_before hr).le
  have advance {U V : Endpoint source} {i : Instruction} (atU : I.Earlier U) (next : U.Earlier V)
      (step : ActualStep U V i) (noAdj : i ≠ .adjust) (previous : Claims U) : Claims V := by
    intro atV r hr known
    have cond : ∀ strict, p.ClosedThrough (I.indexAt V atV ∘ r) strict →
        p.ClosedThrough (I.indexAt U atU ∘ (U.indexAt V next ∘ r)) strict := by
      intro strict h
      rw [show atV = atU.trans next from Subsingleton.elim _ _,Endpoint.indexAt_trans atU next] at h
      exact h
    rw [show atV = atU.trans next from Subsingleton.elim _ _] at known
    let tick := U.indexAt V next
    have hTick : StrictMono tick := Endpoint.indexAt_strictMono next
    have earlier : p.NamedReplayData J (I.indexAt U atU ∘ (tick ∘ r)) u := by
      have reference := Endpoint.indexAt_trans atU next
      rw [reference] at known
      exact known
    apply Reached.elim (previous atU (tick ∘ r) (hTick.comp hr) earlier)
    rintro W ⟨q,a,sameQ,dataQ,⟨front,time⟩,widthsQ,closedQ,js₁,trace₁⟩
    have hA : StrictMono a := time ▸ Endpoint.indexAt_strictMono front
    apply Reached.elim (step.replay_named_staged noAdj calculus arrays next q (hr.comp hA) dataQ
      (Cond := fun strict => p.ClosedThrough (I.indexAt V atV ∘ r) strict)
      (fun strict h => ⟨_, (closedQ atU).1 strict (cond strict h)⟩))
    rintro Z ⟨out,c,sameOut,dataOut,⟨tail,endTime⟩,widthsOut,closedOut,js₂,trace₂⟩
    have closure : ∀ past : I.Earlier V, p.ClosesTo out (I.indexAt V past ∘ r) (r ∘ (a ∘ c)) := by
      intro past
      rw [show past = atU.trans next from Subsingleton.elim _ _,Endpoint.indexAt_trans atU next]
      exact ⟨fun strict h => (closedOut next).1 strict ((closedQ atU).1 strict h),
        fun strict h => (closedOut next).2 strict ((closedQ atU).2 strict h)⟩
    have both : D.indexAt Z (front.trans tail) = a ∘ c := by
      rw [Endpoint.indexAt_trans front tail,time,endTime]
    have drop : V.instructions.drop I.path.length = U.instructions.drop I.path.length ++ [i] := by
      rw [step.instructions,List.drop_append_of_le_length (lenOf atU)]
    exact Z.reached _ ⟨out,a ∘ c,Retention.sameInsertion_trans sameOut sameQ,dataOut,⟨front.trans tail,both⟩,
      widthsOut ∘ widthsQ,closure,js₁ ++ js₂,by rw [drop]; exact (trace₁.mono cond).append trace₂⟩
  have advance₃ {U U₁ U₂ V : Endpoint source} {is : List Instruction} (atU : I.Earlier U) (next : U.Earlier V)
      (first : ActualStep U U₁ .select) (cuts : CutSteps U₁ U₂ is) (second : ActualStep U₂ V .adjust)
      (previous : Claims U) : Claims V := by
    intro atV r hr known
    have cond : ∀ strict, p.ClosedThrough (I.indexAt V atV ∘ r) strict →
        p.ClosedThrough (I.indexAt U atU ∘ (U.indexAt V next ∘ r)) strict := by
      intro strict h
      rw [show atV = atU.trans next from Subsingleton.elim _ _,Endpoint.indexAt_trans atU next] at h
      exact h
    rw [show atV = atU.trans next from Subsingleton.elim _ _] at known
    let tick := U.indexAt V next
    have hTick : StrictMono tick := Endpoint.indexAt_strictMono next
    have earlier : p.NamedReplayData J (I.indexAt U atU ∘ (tick ∘ r)) u := by
      have reference := Endpoint.indexAt_trans atU next
      rw [reference] at known
      exact known
    apply Reached.elim (previous atU (tick ∘ r) (hTick.comp hr) earlier)
    rintro W ⟨q,a,sameQ,dataQ,⟨front,time⟩,widthsQ,closedQ,js₁,trace₁⟩
    have hA : StrictMono a := time ▸ Endpoint.indexAt_strictMono front
    have sliceQ : W.FirstSlice := slice.of_first_eq front.first_eq
    apply Reached.elim (first.replay_select_cuts_adjust_staged rfl cuts second rfl next q (hr.comp hA) dataQ sliceQ
      (Cond := fun strict => p.ClosedThrough (I.indexAt V atV ∘ r) strict)
      (fun strict h => (closedQ atU).1 strict (cond strict h)))
    rintro Z ⟨out,c,sameOut,dataOut,⟨tail,endTime⟩,widthsOut,closedOut,js₂,trace₂⟩
    have closure : ∀ past : I.Earlier V, p.ClosesTo out (I.indexAt V past ∘ r) (r ∘ (a ∘ c)) := by
      intro past
      rw [show past = atU.trans next from Subsingleton.elim _ _,Endpoint.indexAt_trans atU next]
      exact ⟨fun strict h => (closedOut next).1 strict ((closedQ atU).1 strict h),
        fun strict h => (closedOut next).2 strict ((closedQ atU).2 strict h)⟩
    have both : D.indexAt Z (front.trans tail) = a ∘ c := by
      rw [Endpoint.indexAt_trans front tail,time,endTime]
    have drop : V.instructions.drop I.path.length =
        U.instructions.drop I.path.length ++ (.select :: (is ++ [.adjust])) := by
      rw [second.instructions,cuts.instructions,first.instructions,
        show U.instructions ++ [.select] ++ is ++ [.adjust] = U.instructions ++ (.select :: (is ++ [.adjust])) by
          simp,
        List.drop_append_of_le_length (lenOf atU)]
    exact Z.reached _ ⟨out,a ∘ c,Retention.sameInsertion_trans sameOut sameQ,dataOut,⟨front.trans tail,both⟩,
      widthsOut ∘ widthsQ,closure,js₁ ++ js₂,by rw [drop]; exact (trace₁.mono cond).append trace₂⟩
  have le : I.path.length ≤ E.path.length := by
    rcases past with rfl | ⟨p,hp,rfl⟩
    · rfl
    · exact (E.ordered.length_before hp).le
  have path : ∀ j, I.path.length + j ≤ E.path.length →
      (E.instructions.drop I.path.length)[j]? ≠ some .adjust → Claims (E.atStep (I.path.length+j)) := by
    intro j
    refine Nat.strong_induction_on j ?_
    intro j ih hj notAdj
    rcases j with _ | j
    · have eq : E.atStep (I.path.length+0) = I := past.atStep_length
      rw [eq]
      exact begin
    have bound : I.path.length+j < E.path.length := by omega
    have size : I.path.length+j < E.instructions.length := by
      simpa [Endpoint.instructions] using bound
    let i := E.instructions[I.path.length+j]'size
    have read : E.instructions[I.path.length+j]? = some i := List.getElem?_eq_getElem size
    have readRest : (E.instructions.drop I.path.length)[j]? = some i := by
      rw [List.getElem?_drop]
      exact read
    have real := E.each_actual (I.path.length+j) i read
    have next := E.atStep_mono (Nat.le_succ (I.path.length+j)) hj
    by_cases hi : i = .adjust
    · obtain ⟨j',lt,sel,between⟩ := paired j (hi ▸ readRest)
      have readSel : E.instructions[I.path.length+j']? = some .select := by
        rw [List.getElem?_drop] at sel
        exact sel
      have first := E.each_actual (I.path.length+j') .select readSel
      have chain : ∀ t, t ≤ j - (j'+1) →
          ∃ is, CutSteps (E.atStep (I.path.length+j'+1)) (E.atStep (I.path.length+j'+1+t)) is := by
        intro t
        induction t with
        | zero => exact fun _ => ⟨[],.nil⟩
        | succ t iht =>
          intro ht
          obtain ⟨is,c⟩ := iht (by omega)
          obtain ⟨c',readC,isCut⟩ := between (j'+1+t) (by omega) (by omega)
          have readE : E.instructions[I.path.length+j'+1+t]? = some c' := by
            rw [List.getElem?_drop] at readC
            rw [show I.path.length+j'+1+t = I.path.length+(j'+1+t) by omega]
            exact readC
          exact ⟨is ++ [c'],.snoc c (E.each_actual (I.path.length+j'+1+t) c' readE) isCut⟩
      obtain ⟨is,cuts⟩ := chain (j - (j'+1)) le_rfl
      have endCuts : I.path.length+j'+1+(j - (j'+1)) = I.path.length+j := by omega
      rw [endCuts] at cuts
      have atU : I.Earlier (E.atStep (I.path.length+j')) :=
        past.atStep_after (by simp [Endpoint.instructions]) (by omega)
      have nextAll := E.atStep_mono (show I.path.length+j' ≤ I.path.length+j+1 by omega) hj
      have notAdj' : (E.instructions.drop I.path.length)[j']? ≠ some .adjust := by
        rw [sel]
        intro h
        cases h
      exact advance₃ atU nextAll first cuts (hi ▸ real) (ih j' (by omega) (by omega) notAdj')
    · have atU : I.Earlier (E.atStep (I.path.length+j)) :=
        past.atStep_after (by simp [Endpoint.instructions]) bound.le
      have notAdj' : (E.instructions.drop I.path.length)[j]? ≠ some .adjust := by
        rw [readRest]
        intro h
        exact hi (Option.some.inj h)
      exact advance atU next real hi (ih j (by omega) bound.le notAdj')
  have none : (E.instructions.drop I.path.length)[E.path.length - I.path.length]? = none :=
    List.getElem?_eq_none (by simp only [List.length_drop,Endpoint.instructions,List.length_map]; omega)
  have full := path (E.path.length - I.path.length) (by omega) (by rw [none]; intro h; cases h)
  have atEnd : E.atStep (I.path.length+(E.path.length - I.path.length)) = E := by
    rw [Nat.add_sub_of_le le,E.atStep_length]
  rw [atEnd] at full
  exact full past v hv data

end Endpoint.Earlier

set_option backward.isDefEq.respectTransparency false in
/-- An admitted chart replays a continuation whose corrections follow
selections up to product cuts as an admitted chart, operation by operation,
with the stage of each running comparison. -/
theorem Retention.Admitted.replay_paired_cuts_staged [flag : Retention.StoreFlag] {I E D : Endpoint source} (past : I.Earlier E)
    {p : Retention I D} {v : ℕ → ℕ} (hv : StrictMono v) (h : p.Admitted (I.indexAt E past ∘ v))
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    (paired : Instruction.SelectsBeforeCorrectionsUpToCuts (E.instructions.drop I.path.length)) :
    Reached source fun V => ∃ (out : Retention E V) (w : ℕ → ℕ),
      StrictMono w ∧ out.Admitted (v ∘ w) ∧ out.sameInsertion p ∧ out.KeepsAddedAt D w ∧
      (∃ g : D.Earlier V, D.indexAt V g = w) ∧
      p.ClosesTo out (I.indexAt E past ∘ v) (v ∘ w) ∧
      ∃ js, p.StagedTrace (fun strict => p.ClosedThrough (I.indexAt E past ∘ v) strict) out
        (E.instructions.drop I.path.length) js := by
  have data : p.NamedReplayData D (I.indexAt E past ∘ v) id :=
    ⟨h.passive,h.stage,h.room,h.background,h.steps,h.hits,p.keepsAdded_self,h.cuts⟩
  apply Reached.elim (past.replay_paired_cuts_suffix_staged p calculus arrays hv h.slice paired data)
  rintro V ⟨out,w,same,dataOut,⟨g,time⟩,widths,closedOut,js,trace⟩
  have hw : StrictMono w := time ▸ Endpoint.indexAt_strictMono g
  exact V.reached _ ⟨out,w,hw,
    ⟨⟨dataOut.passive,dataOut.stage,dataOut.room,dataOut.background,dataOut.steps,dataOut.hits,
      Retention.primitive_transport past.first_eq g.first_eq same h.primitive⟩,
      widths h.widths,dataOut.cuts,h.slice.of_first_eq g.first_eq⟩,same,dataOut.added,⟨g,time⟩,
      closedOut past,js,trace⟩

set_option backward.isDefEq.respectTransparency false in
/-- `Retention.Admitted.replay_paired` for corrections which follow selections
up to product cuts. -/
theorem Retention.Admitted.replay_paired_cuts [flag : Retention.StoreFlag] {I E D : Endpoint source} (past : I.Earlier E)
    {p : Retention I D} {v : ℕ → ℕ} (hv : StrictMono v) (h : p.Admitted (I.indexAt E past ∘ v))
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    (paired : Instruction.SelectsBeforeCorrectionsUpToCuts (E.instructions.drop I.path.length)) :
    Reached source fun V => ∃ (out : Retention E V) (w : ℕ → ℕ),
      StrictMono w ∧ out.Admitted (v ∘ w) ∧ out.sameInsertion p ∧ out.KeepsAddedAt D w ∧
      (∃ g : D.Earlier V, D.indexAt V g = w) ∧
      p.ClosesTo out (I.indexAt E past ∘ v) (v ∘ w) ∧
      ∃ js, p.Trace out (E.instructions.drop I.path.length) js := by
  apply Reached.elim (h.replay_paired_cuts_staged past hv calculus arrays paired)
  rintro V ⟨out,w,hw,adm,same,added,time,closes,js,trace⟩
  exact V.reached _ ⟨out,w,hw,adm,same,added,time,closes,js,trace.toTrace⟩

#print axioms Instruction.SelectsBeforeCorrections.upToCuts
#print axioms CutSteps.instructions
#print axioms CutSteps.earlier
#print axioms Endpoint.Earlier.replay_paired_cuts_suffix_staged
#print axioms Retention.Admitted.replay_paired_cuts_staged
#print axioms Retention.Admitted.replay_paired_cuts

end Hilbert16.CleanRoom
