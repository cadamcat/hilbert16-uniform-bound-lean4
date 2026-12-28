import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.BlockLiteralFactors
import Hilbert16.CleanRoom.Tools.BlockSelections
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.PairedCorrectionSuffix
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
import Hilbert16.CleanRoom.Tools.StageAddedInputs
import Hilbert16.CleanRoom.Tools.StageStarts
import Hilbert16.CleanRoom.Tools.StageTrace
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The block of a retested start between two earlier stages

An active block retests the stages of its chart. For two earlier charts
`Y` and `U` of that chart, where `U` continues `Y` by a list of changes,
the start contains the retest of this list between its stages at `Y` and
at `U`. This part of the start is an active block of `Y` itself: it starts
with the stage of `Y`, which retests `Y`, and has one structural change for
each change of the old list.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:233–262,302–318,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A replayable change is structural. -/
theorem Change.Replayable.structural {m k : ℕ} {c : Change m k} (h : c.Replayable) : c.Structural := by
  cases c <;> first | trivial | exact h.elim

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The part of a retested start between its stages at two earlier charts
is an active block of the first one, with one structural change for each
change between the two charts. -/
theorem Segment.RetestsStagesPlain.block {Z I V : Endpoint source} {B : Segment Z I V}
    (stages : B.RetestsStagesPlain) {Y U : Endpoint source} (hY : Y.Earlier U) (hU : U.Earlier Z)
    (lt : Y.path.length < U.path.length) (ltU : U.path.length < Z.path.length)
    (cs : List (Change Y.m Y.k)) (replayable : ∀ c ∈ cs, c.Replayable)
    (expands : Y.instructions ++ cs.flatMap Change.instructions = U.instructions) :
    ∃ (W W' : Endpoint source) (hW' : W'.Earlier I) (Q : Segment Y W W'),
      Q.RetestsStagesPlain ∧ Q.retention.Closed Q.clock ∧ B.retention.sameInsertion Q.retention ∧
      (∀ j : Fin (Y.d+1), ∃ j' : Fin (Z.d+1), j'.val = j.val ∧
        (B.retention.slot j').val = (Q.retention.slot j).val) ∧
      (∀ c ∈ Q.changes, c.Structural) ∧ (∀ c ∈ Q.changes, c.Replayable) ∧ Q.changes.length = cs.length ∧
      (cs.filterMap Change.shape).length = (Q.changes.filterMap Change.shape).length ∧
      (∀ a < W.n - Y.n, ∀ sh ∈ Q.changes.filterMap Change.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
      (∀ᶠ a in atTop, Q.clock (W.indexAt I (Q.earlier.trans hW') a) =
        Y.indexAt Z (hY.trans hU) (B.clock a)) ∧
      W.PassesAdded W' Q.earlier (W.n - Y.n) Q.retention.freshFree ∧ W.n - Y.n ≤ W'.n ∧
      (Instruction.SelectsBeforeCorrections (U.instructions.drop Y.path.length) →
        Instruction.SelectsBeforeCorrections (W'.instructions.drop W.path.length)) ∧
      (W'.instructions.drop W.path.length).flatMap (Instruction.literalExponents W.m) =
        ((U.instructions.drop Y.path.length).flatMap (Instruction.literalExponents Y.m)).map
          (Hilbert16.FlagSequences.extendScaleCoefficient Q.retention.node) ∧
      ∃ (g : Retention U W') (s : ℕ → ℕ), g.Starts s ∧ g.Closed s ∧ B.retention.sameInsertion g ∧
          (∀ j : Fin (U.d+1), ∃ j' : Fin (Z.d+1), j'.val = j.val ∧ (B.retention.slot j').val = (g.slot j).val) ∧
        (∀ᶠ a in atTop, s (W'.indexAt I hW' a) = U.indexAt Z hU (B.clock a)) ∧
        g.AlongFree (fun x => Q.retention.project (W.inputAt W' Q.earlier x) = Y.inputAt U hY (g.project x)) ∧
        ((W = Y ∧ Q.changes.flatMap Change.instructions = cs.flatMap Change.instructions) ∨
          ∃ (E₀ E₁ D₁ : Endpoint source) (q₁ : Retention E₀ W) (q₂ : Retention E₁ D₁), E₀ = Y ∧ q₁.Passive ∧
            q₁.Trace q₂ (cs.flatMap Change.instructions) (Q.changes.flatMap Change.instructions)) ∧
      W'.path.length + (Z.path.length - U.path.length) = I.path.length := by
  have identityCase : Z = I → HEq B.retention (Retention.identity Z) → B.clock = id →
      ∃ (W W' : Endpoint source) (hW' : W'.Earlier I) (Q : Segment Y W W'),
        Q.RetestsStagesPlain ∧ Q.retention.Closed Q.clock ∧ B.retention.sameInsertion Q.retention ∧
        (∀ j : Fin (Y.d+1), ∃ j' : Fin (Z.d+1), j'.val = j.val ∧
          (B.retention.slot j').val = (Q.retention.slot j).val) ∧
        (∀ c ∈ Q.changes, c.Structural) ∧ (∀ c ∈ Q.changes, c.Replayable) ∧ Q.changes.length = cs.length ∧
        (cs.filterMap Change.shape).length = (Q.changes.filterMap Change.shape).length ∧
        (∀ a < W.n - Y.n, ∀ sh ∈ Q.changes.filterMap Change.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
        (∀ᶠ a in atTop, Q.clock (W.indexAt I (Q.earlier.trans hW') a) =
          Y.indexAt Z (hY.trans hU) (B.clock a)) ∧
        W.PassesAdded W' Q.earlier (W.n - Y.n) Q.retention.freshFree ∧ W.n - Y.n ≤ W'.n ∧
        (Instruction.SelectsBeforeCorrections (U.instructions.drop Y.path.length) →
          Instruction.SelectsBeforeCorrections (W'.instructions.drop W.path.length)) ∧
        (W'.instructions.drop W.path.length).flatMap (Instruction.literalExponents W.m) =
          ((U.instructions.drop Y.path.length).flatMap (Instruction.literalExponents Y.m)).map
            (Hilbert16.FlagSequences.extendScaleCoefficient Q.retention.node) ∧
        ∃ (g : Retention U W') (s : ℕ → ℕ), g.Starts s ∧ g.Closed s ∧ B.retention.sameInsertion g ∧
          (∀ j : Fin (U.d+1), ∃ j' : Fin (Z.d+1), j'.val = j.val ∧ (B.retention.slot j').val = (g.slot j).val) ∧
          (∀ᶠ a in atTop, s (W'.indexAt I hW' a) = U.indexAt Z hU (B.clock a)) ∧
          g.AlongFree (fun x => Q.retention.project (W.inputAt W' Q.earlier x) = Y.inputAt U hY (g.project x)) ∧
          ((W = Y ∧ Q.changes.flatMap Change.instructions = cs.flatMap Change.instructions) ∨
            ∃ (E₀ E₁ D₁ : Endpoint source) (q₁ : Retention E₀ W) (q₂ : Retention E₁ D₁), E₀ = Y ∧ q₁.Passive ∧
              q₁.Trace q₂ (cs.flatMap Change.instructions) (Q.changes.flatMap Change.instructions)) ∧
      W'.path.length + (Z.path.length - U.path.length) = I.path.length := by
    rintro rfl hid hc
    have hB : B.retention = Retention.identity Z := eq_of_heq hid
    obtain ⟨hm,hk⟩ := hY.counts
    obtain ⟨hmZ,hkZ⟩ := (hY.trans hU).counts
    obtain ⟨hmU,hkU⟩ := hU.counts
    let Q : Segment Y Y U :=
      { retention := Retention.identity Y, clock := id, initial := Or.inl ⟨rfl,HEq.rfl,rfl⟩,
        earlier := hY, sameFlag := hm, sameFree := hk, changes := cs, expands := expands }
    refine ⟨Y,U,hU,Q,.inl ⟨rfl,HEq.rfl,rfl⟩,.unchanged Y,?_,?_,fun c hc => (replayable c hc).structural,replayable,
      rfl,rfl,fun a ha => absurd ha (by omega),?_,?_,by omega,id,?_,Retention.identity U,id,Or.inl ⟨rfl,HEq.rfl,rfl⟩,
      .unchanged U,?_,?_,?_,?_,
      Or.inl ⟨rfl,rfl⟩,by omega⟩
    · rw [hB]
      exact Retention.identity_sameInsertion hmZ hkZ
    · intro j
      have bound : j.val < Z.d+1 := lt_of_lt_of_le j.isLt (Nat.succ_le_succ (hY.trans hU).d_le)
      refine ⟨⟨j.val,bound⟩,rfl,?_⟩
      rw [hB]
      rfl
    · rw [hc]
      exact Eventually.of_forall fun _ => rfl
    · rw [Nat.sub_self]
      exact Endpoint.PassesAdded.of_none hY fun j hj => hj j rfl
    · change _ = List.map (Hilbert16.FlagSequences.extendScaleCoefficient
        (OrderIso.refl (Fin Y.m)).toOrderEmbedding) _
      rw [show Hilbert16.FlagSequences.extendScaleCoefficient (OrderIso.refl (Fin Y.m)).toOrderEmbedding = id from
        funext extendScaleCoefficient_refl,List.map_id]
    · rw [hB]
      exact Retention.identity_sameInsertion hmU hkU
    · intro j
      have bound : j.val < Z.d+1 := lt_of_lt_of_le j.isLt (Nat.succ_le_succ hU.d_le)
      refine ⟨⟨j.val,bound⟩,rfl,?_⟩
      rw [hB]
      rfl
    · rw [hc]
      exact Eventually.of_forall fun _ => rfl
    · intro _
      refine Eventually.of_forall fun _ _ => Eventually.of_forall fun x => ?_
      change (Retention.identity Y).project (Y.inputAt U hY x) = Y.inputAt U hY ((Retention.identity U).project x)
      rw [Retention.identity_project,Retention.identity_project]
  rcases stages with ⟨eq,hid,hc⟩ | ⟨skip,front,whole,corrections,within⟩
  · exact identityCase eq hid hc
  have steps : List.Forall₂ (B.retention.EmbeddedStepPlain B.clock) Z.path
      ((I.path.drop skip).take Z.path.length) := by
    rw [List.take_of_length_le (le_of_eq whole.length_eq.symm)]
    exact whole
  obtain ⟨W',hW',g',t',start',closed',frontW',ins',lenW',selW',embW',slotsW',clkW'⟩ :=
    Retention.stage_starts B.retention B.clock within front steps hU ltU
  obtain ⟨W,hW,g,t,start,cs',closedQ,frontW,ins,lenW,selW,embW,slotsW,clkW,alongW,expandsW,struct,reps,length,shapes,
      keeps,
      traceW⟩ :=
    Retention.stage_block g' t' ins'.2.2.1 frontW' selW' embW' hY lt cs replayable expands
  obtain ⟨hm,hk⟩ := hW.counts
  let Q : Segment Y W W' :=
    { retention := g, clock := t, initial := start, earlier := hW, sameFlag := hm, sameFree := hk,
      changes := cs', expands := expandsW }
  have insQ : B.retention.sameInsertion g :=
    ⟨ins.1.trans ins'.1,ins.2.1.trans ins'.2.1,ins.2.2.1,ins.2.2.2.trans ins'.2.2.2⟩
  have stagesQ : Q.RetestsStagesPlain := by
    refine .inr ⟨skip,selW,?_,corrections.prefix (Q := Q) (hW.trans hW') (hY.trans hU) insQ,frontW⟩
    change List.Forall₂ (g.EmbeddedStepPlain t) Y.path (W.path.drop skip)
    exact embW
  have slotsQ : ∀ j : Fin (Y.d+1), ∃ j' : Fin (Z.d+1), j'.val = j.val ∧
      (B.retention.slot j').val = (g.slot j).val := by
    intro j
    obtain ⟨j₁,hj₁,e₁⟩ := slotsW j
    obtain ⟨j₂,hj₂,e₂⟩ := slotsW' j₁
    exact ⟨j₂,hj₂.trans hj₁,e₂.trans e₁⟩
  have clockQ : ∀ᶠ a in atTop, t (W.indexAt I (hW.trans hW') a) =
      Y.indexAt Z (hY.trans hU) (B.clock a) := by
    filter_upwards [(Endpoint.indexAt_strictMono hW').tendsto_atTop.eventually clkW,clkW'] with a h₁ h₂
    rw [Endpoint.indexAt_trans hW hW',Endpoint.indexAt_trans hY hU]
    simp only [Function.comp_apply]
    rw [h₁,h₂]
  have sizeW : W.n - Y.n = W'.n - U.n := ins.2.2.2
  have passQ : W.PassesAdded W' hW (W.n - Y.n) g.freshFree := by
    have base := g'.passesAdded_of_embedded corrections hW' hU embW' ins' (p := W.path.length)
      (by omega) (by omega)
    have fresh : g.freshFree = g'.freshFree := fresh_eq_of_heq hY.counts.2 hW.counts.2 ins.2.1
    rw [fresh,sizeW]
    exact base.congr hW.atStep_length rfl hW
  have pairedQ : Instruction.SelectsBeforeCorrections (U.instructions.drop Y.path.length) →
      Instruction.SelectsBeforeCorrections (W'.instructions.drop W.path.length) := by
    intro h
    rw [lenW]
    exact Instruction.SelectsBeforeCorrections.of_embedded g' embW' h
  have literalQ : (W'.instructions.drop W.path.length).flatMap (Instruction.literalExponents W.m) =
      ((U.instructions.drop Y.path.length).flatMap (Instruction.literalExponents Y.m)).map
        (Hilbert16.FlagSequences.extendScaleCoefficient g.node) := by
    rw [lenW]
    exact literal_flatMap_congr hY.counts.1 hW.counts.1 (ins'.1.trans insQ.1.symm) _ _
      (Retention.embedded_literal_suffix g' embW' Y.path.length)
  exact ⟨W,W',hW',Q,stagesQ,closedQ,insQ,slotsQ,struct,reps,length,shapes,keeps,clockQ,passQ,by omega,pairedQ,
    literalQ,g',t',start',closed',ins',slotsW',clkW',alongW,Or.inr traceW,
    by have := whole.length_eq; simp only [List.length_drop] at this; omega⟩

/-- A comparison adds exactly the inputs it does not retain. -/
theorem Retention.card_added {X I : Endpoint source} (p : Retention X I) :
    Nat.card {j : Fin (I.n+I.k) // j ∉ range p.position} = (I.n+I.k) - (X.n+X.k) := by
  classical
  have hr : Fintype.card (range p.position) = X.n+X.k := by
    rw [Set.card_range_of_injective p.position_injective,Fintype.card_fin]
  have hs : Fintype.card {x // x ∈ range p.position} = X.n+X.k :=
    (Fintype.card_congr (Equiv.refl _)).trans hr
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_fin,hs]

/-- An active block has references of any count equal to its number of
added inputs. -/
theorem References.exists_of_card {X I V : Endpoint source} (B : Segment X I V) {r : ℕ}
    (card : Nat.card {j : Fin (I.n+I.k) // j ∉ range B.retention.position} = r) :
    ∃ refs : Fin r ↪ Fin (I.n+I.k), References B refs := by
  let e := Finite.equivFinOfCardEq card
  refine ⟨e.symm.toEmbedding.trans (Function.Embedding.subtype _),?_⟩
  intro j
  constructor
  · rintro ⟨a,rfl⟩
    exact (e.symm a).2
  · intro hj
    refine ⟨e ⟨j,hj⟩,?_⟩
    simp

/-- Two blocks with the same added ordinary count and the same free
counts have references of the same count. -/
theorem References.of_counts {X I V Z J E : Endpoint source} {B : Segment X I V} {B' : Segment Z J E}
    {r : ℕ} {refs' : Fin r ↪ Fin (J.n+J.k)} (h : References B' refs')
    (ordinary : I.n - X.n = J.n - Z.n) (free₁ : X.k = Z.k) (free₂ : I.k = J.k) :
    ∃ refs : Fin r ↪ Fin (I.n+I.k), References B refs := by
  apply References.exists_of_card
  have le₁ : X.n ≤ I.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding B.retention.ordinary
  have le₂ : Z.n ≤ J.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding B'.retention.ordinary
  have le₃ : X.k ≤ I.k := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding B.retention.free.toEmbedding
  rw [B.retention.card_added,h.card,B'.retention.card_added]
  omega

#print axioms Change.Replayable.structural
#print axioms Segment.RetestsStagesPlain.block
#print axioms Retention.card_added
#print axioms References.exists_of_card
#print axioms References.of_counts

end Hilbert16.CleanRoom
