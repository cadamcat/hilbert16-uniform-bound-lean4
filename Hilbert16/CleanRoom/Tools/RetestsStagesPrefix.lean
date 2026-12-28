import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Transport
/-! # The active block of an ancestor stage

When an active chart retests the original chart operation by operation,
each ancestor stage is retested by the corresponding stage of the
active chart. That stage, with no further operation, is an active block
of the ancestor which again retests it operation by operation, with
the same number of added inputs.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–239,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A retest used as an active block with no further operation. -/
def Retention.stageSegment {Y J : Endpoint source} (g : Retention Y J) (t : ℕ → ℕ)
    (start : g.Starts t) : Segment Y J J where
  retention := g
  clock := t
  initial := start
  earlier := Or.inl rfl
  sameFlag := rfl
  sameFree := rfl
  changes := []
  expands := by simp

/-- The added inputs of an active block are counted by its references. -/
theorem References.card {X I V : Endpoint source} {B : Segment X I V} {r : ℕ}
    {refs : Fin r ↪ Fin (I.n+I.k)} (h : References B refs) :
    r = Nat.card {j : Fin (I.n+I.k) // j ∉ range B.retention.position} := by
  calc r = Nat.card (Fin r) := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    _ = Nat.card (range refs) := Nat.card_congr (Equiv.ofInjective _ refs.injective)
    _ = _ := Nat.card_congr (Equiv.subtypeEquivRight h)

/-- References of a stage block with a prescribed count of added inputs. -/
theorem Retention.stageSegment_references {Y J : Endpoint source} (g : Retention Y J) (t : ℕ → ℕ)
    (start : g.Starts t) {r : ℕ} (card : Nat.card {j : Fin (J.n+J.k) // j ∉ range g.position} = r) :
    ∃ refs : Fin r ↪ Fin (J.n+J.k), References (g.stageSegment t start) refs := by
  let e := Finite.equivFinOfCardEq card
  refine ⟨e.symm.toEmbedding.trans (Function.Embedding.subtype _),?_⟩
  intro j
  constructor
  · rintro ⟨a,rfl⟩
    exact (e.symm a).2
  · intro hj
    refine ⟨e ⟨j,hj⟩,?_⟩
    simp

/-- A stage block keeps its own anchors. -/
theorem Retention.stageSegment_anchorsKept {Y J : Endpoint source} (g : Retention Y J) (t : ℕ → ℕ)
    (start : g.Starts t) : J.AnchorsKept J (g.stageSegment t start).earlier := by
  unfold Endpoint.AnchorsKept
  apply Eventually.of_forall
  intro a
  rw [Endpoint.inputAt_self, Endpoint.indexAt_self_RetestFreeCorrectionCase]
  rfl

/-- All stages of a history carry the flag signature of its endpoint. -/
theorem StageChain.path_counts {Tag₀ : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀}
    {b₀ : Space n₀} {P₀ : RealPacketField Tag₀ F₀ n₀ b₀} {A₀ : PacketRegimeWitness P₀.core}
    {source₀ : RootCertificate P₀ A₀} {m' k' : ℕ} {F' : FlagSignature m' k'} {free : Fin k₀ ↪o Fin k'}
    {Tag' : Type} {n' d' : ℕ} {b' : Space n'} {Y : Fin (d'+1) → RealPacketField Tag' F' n' b'}
    {B : PacketRegimeWitness (Y 0).core} (H : StageChain source₀ free Y B) :
    ∀ q ∈ H.path, q.before.m = m' ∧ q.before.k = k' := by
  induction H with
  | start => simp [StageChain.path]
  | absorb H _ _ _ _ _ _ ih | move H _ _ _ ih | implicit H _ _ _ _ _ _ _ ih | adjust H _ _ _ _ ih
  | narrow H _ _ _ _ ih | subsequence H _ _ ih =>
    intro q hq
    simp only [StageChain.path, Position.append] at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨q',hq',eq⟩ := List.mem_map.mp hq
      subst eq
      exact ih q' hq'
    · rw [List.mem_singleton] at hq
      subst hq
      exact ⟨rfl,rfl⟩

/-- Every stage of a chart has its flag and free counts. -/
theorem Endpoint.atStep_counts (E : Endpoint source) (c : ℕ) :
    (E.atStep c).m = E.m ∧ (E.atStep c).k = E.k := by
  unfold Endpoint.atStep
  cases hq : E.path[c]? with
  | none => exact ⟨rfl,rfl⟩
  | some q => exact E.history.chain.path_counts q (List.mem_of_getElem? hq)

/-- Identity retentions of two charts with the same counts have the same
insertion. -/
theorem Retention.identity_sameInsertion {X Y : Endpoint source} (hm : Y.m = X.m) (hk : Y.k = X.k) :
    (Retention.identity X).sameInsertion (Retention.identity Y) := by
  have node : ∀ a b : ℕ, a = b →
      HEq (OrderIso.refl (Fin a)).toOrderEmbedding (OrderIso.refl (Fin b)).toOrderEmbedding := by
    rintro a _ rfl
    rfl
  refine ⟨node _ _ hm,node _ _ hk,⟨fun i => by simp [Retention.identity],fun j hj => (hj ⟨j,rfl⟩).elim⟩,
    by simp⟩

/-- Earlier stages of one calculation carry its flag counts. -/
theorem Endpoint.Earlier.counts {D E : Endpoint source} (h : D.Earlier E) : D.m = E.m ∧ D.k = E.k := by
  rcases h with rfl | ⟨q,hq,rfl⟩
  · exact ⟨rfl,rfl⟩
  · exact E.history.chain.path_counts q hq

/-- The corrections of a start before an earlier stage keep the added
inputs of the anchors for the retest which ends at that stage. -/
theorem Segment.CorrectionsKeepAdded.prefix {Z I V Y W W' : Endpoint source} {B : Segment Z I V}
    {Q : Segment Y W W'} (h : B.CorrectionsKeepAdded) (hW : W.Earlier I) (hY : Y.Earlier Z)
    (ins : B.retention.sameInsertion Q.retention) : Q.CorrectionsKeepAdded := by
  intro c hc a
  have lenW : W.instructions.length = W.path.length := by simp [Endpoint.instructions]
  have lt : c < W.path.length := by
    have := (List.getElem?_eq_some_iff.mp hc).1
    omega
  have hcI : I.instructions[c]? = some .adjust := by
    rw [← hc,← hW.instructions_eq,List.getElem?_take_of_lt lt]
  have e₀ : I.atStep c = W.atStep c := hW.atStep_le lt.le
  have e₁ : I.atStep (c+1) = W.atStep (c+1) := hW.atStep_le lt
  obtain ⟨_,hkY⟩ := hY.counts
  obtain ⟨_,hkW⟩ := hW.counts
  have size : W.n - Y.n = I.n - Z.n := ins.2.2.2
  have fresh : Q.retention.freshFree = B.retention.freshFree := fresh_eq_of_heq hkY hkW ins.2.1
  unfold Segment.CorrectionsKeepAdded at h
  rw [size,fresh]
  exact (h c hcI a).congr e₀ e₁

/-- An unchanged active block retests the chart by the identity. -/
theorem Segment.retestsStages_of_identity {X V : Endpoint source} (B : Segment X X V)
    (hB : B.retention = Retention.identity X) (hc : B.clock = id) : B.RetestsStagesPlain :=
  .inl ⟨rfl,by rw [hB],hc⟩

/-- A run of selections in front of the old operations, each old
operation then paired with its replay, retests the chart. -/
theorem Segment.retestsStages_of_front {Z I V : Endpoint source} (B : Segment Z I V) {skip : ℕ}
    (selected : ∀ y ∈ I.path.take skip, y.instruction = .select)
    (steps : List.Forall₂ (B.retention.EmbeddedStepPlain B.clock) Z.path (I.path.drop skip))
    (corrections : B.CorrectionsKeepAdded) (within : B.retention.FrontWithin skip) :
    B.RetestsStagesPlain :=
  .inr ⟨skip,selected,steps,corrections,within⟩

#print axioms Endpoint.Earlier.counts
#print axioms Segment.CorrectionsKeepAdded.prefix
#print axioms Segment.retestsStages_of_front
#print axioms References.card
#print axioms Retention.stageSegment_references
#print axioms Retention.stageSegment_anchorsKept
#print axioms Endpoint.atStep_counts
#print axioms Segment.retestsStages_of_identity

end Hilbert16.CleanRoom
