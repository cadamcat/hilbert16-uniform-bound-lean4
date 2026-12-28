import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.OrdinaryStore
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.Tools.NamedReplayAdvance
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.ReplayedBlockWidth
import Hilbert16.CleanRoom.Tools.RetestRightSelection
import Hilbert16.CleanRoom.Tools.StoredCenterSection
import Hilbert16.CleanRoom.Tools.StoredCenterStart
/-! # The chart with its ordinary inputs stored

The ordinary inputs of a chart are stored one after the other, and the
anchors of the stored chart are then selected at the indices of a later
chart. The stored chart is a named replay of the start: each store shifts the
clock by a fixed tail, and the selection makes the anchors hit the later
indices. The stores and the selection form a plain segment with exact hits
which keeps every name and input in place.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:84–98,247–269,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Stores of the same ordinary input on charts of the same counts are the
same operation. -/
theorem absorb_ordinary_congr {d n m k d' n' m' k' : ℕ} (hd : d = d') (hn : n = n') (hm : m = m')
    (hk : k = k') (j : Fin n) (j' : Fin n') (hj : j.val = j'.val) :
    Instruction.absorb (PacketFormula.ordinary j : PacketFormula d n m k) =
      Instruction.absorb (PacketFormula.ordinary j' : PacketFormula d' n' m' k') := by
  subst hd hn hm hk
  obtain rfl : j = j' := Fin.ext hj
  rfl

/-- A replayable change stays replayable when its counts are recast. -/
theorem Change.Replayable.cast {m k m' k' : ℕ} (hm : m = m') (hk : k = k') {c : Change m k}
    (h : c.Replayable) : (Change.cast hm hk c).Replayable := by
  subst hm
  subst hk
  exact h

set_option maxHeartbeats 4000000 in
/-- The first ordinary inputs of a chart stored one after the other: the
stored chart is a named replay of the start on a shifted clock, through a
plain segment with exact hits which keeps every name and input in place. -/
theorem Endpoint.stored_prefix (calculus : Packages.FormulaPacketClosure source) (X : Endpoint source) :
    ∀ c ≤ X.n, ∃ (V : Endpoint source) (h : X.Earlier V) (p : Retention X V) (N : ℕ) (S : Segment X X V),
      V.instructions = X.instructions ++ X.ordinaryStores.take c ∧ V.n = X.n ∧ V.m = X.m ∧
      V.k = X.k ∧ V.d = X.d + c ∧ X.indexAt V h = (· + N) ∧
      p.NamedReplayData X (· + N) (· + N) ∧
      S.Plain ∧ S.Hits ∧ S.changes.flatMap Change.instructions = X.ordinaryStores.take c ∧
      (∀ ch ∈ S.changes, ch.Replayable) ∧
      (∀ i, (p.node i).val = i.val) ∧ (∀ i, (p.ordinary i).val = i.val) ∧
      (∀ i, (p.free i).val = i.val) ∧ (∀ i, (p.slot i).val = i.val) ∧
      ∃ e : X.n + X.k = V.n + V.k, ∀ x i, S.input x i = x (Fin.cast e i) := by
  intro c
  induction c with
  | zero =>
    intro _
    refine ⟨X, Or.inl rfl, Retention.identity X, 0, Segment.identity X, by simp, rfl, rfl, rfl, rfl, ?_, ?_,
      ⟨rfl,rfl⟩, Segment.identity_hits X, by simp [Segment.identity], by simp [Segment.identity],
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, ?_⟩
    · have e := Endpoint.indexAt_refl (Or.inl rfl : X.Earlier X)
      funext a
      exact congrFun e a
    · have data := Retention.identity_namedReplayData X
      have e : (fun a : ℕ => a + 0) = id := funext fun a => rfl
      rw [e]
      exact data
    · intro x i
      rw [Segment.identity_input]
      rfl
  | succ c ih =>
    intro hc
    obtain ⟨V, h, p, N, S, instr, hn, hm, hk, hd, idx, data, Splain, Shits, Sinstr, Srep, pnode, pord, pfree,
      pslot, e, Sinput⟩ := ih (by omega)
    let j : Fin V.n := ⟨c, by omega⟩
    obtain ⟨ok, pos, stored, _⟩ := V.store_ordinary (calculus.1 V).1 j
    let f : PacketFormula (V.d + 1) V.n V.m V.k := .ordinary j
    let V' := (V.history.absorb f trivial ok pos stored).endpoint
    let St : Segment V V V' := V.history.storeSegment f trivial ok pos stored
    let tail := (Stage.store_tail V.slots V.anchors f ok V.history.ready stored).choose
    have step : V.Earlier V' := St.earlier
    have tick : V.indexAt V' step = (· + tail) := by
      funext a
      exact congrFun (V.history.storeSegment_index f trivial ok pos stored) a
    have Stplain : St.Plain := ⟨rfl, rfl⟩
    have stAt : St.atStart = id :=
      Stplain.input.symm.trans (V.history.storeSegment_input f trivial ok pos stored)
    have takeEq : X.ordinaryStores.take (c + 1) = X.ordinaryStores.take c ++ [.absorb f] := by
      rw [List.take_add_one]
      congr 1
      have lt : c < X.ordinaryStores.length := by simp [Endpoint.ordinaryStores]; omega
      rw [List.getElem?_eq_getElem lt]
      simp only [Option.toList_some, List.cons.injEq, and_true]
      simp only [Endpoint.ordinaryStores, List.getElem_ofFn]
      exact (absorb_ordinary_congr (by omega) hn hm hk j _ rfl).symm
    refine ⟨V', h.trans step, p.storeRight f trivial ok pos stored, N + tail, S.extend St, ?_, hn, hm, hk, ?_, ?_,
      ?_, Splain, Shits.extend (V.history.storeSegment_hits f trivial ok pos stored) Stplain, ?_, ?_,
      pnode, pord, pfree, ?_, e, ?_⟩
    · have e1 : V'.instructions = V.instructions ++ [.absorb f] := V.history.absorb_instructions f trivial ok pos stored
      rw [e1, instr, List.append_assoc, takeEq]
    · change V.d + 1 = X.d + (c + 1)
      omega
    · rw [Endpoint.indexAt_trans h step, idx, tick]
      funext a
      simp only [Function.comp_apply]
      omega
    · have d' := data.storeRight f trivial ok pos stored
      have e : ((· + N) ∘ Retention.storeClock f ok stored) = (· + (N + tail)) := by
        funext a
        simp only [Function.comp_apply, Retention.storeClock]
        omega
      rw [e] at d'
      exact d'
    · rw [Segment.extend_changes, List.flatMap_append, Change.flatMap_cast, Sinstr, takeEq]
      rfl
    · intro ch hch
      rw [Segment.extend_changes] at hch
      rcases List.mem_append.mp hch with hch | hch
      · exact Srep ch hch
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hch
        change c' ∈ [Change.store f] at hc'
        rw [List.mem_singleton] at hc'
        subst hc'
        exact Change.Replayable.cast _ _ trivial
    · intro i
      change (Retention.extraSlot p.slot i).val = i.val
      rw [Retention.extraSlot_apply]
      exact pslot i
    · intro x i
      rw [Segment.extend_input, stAt]
      exact Sinput x i

set_option maxHeartbeats 4000000 in
/-- The chart with all its ordinary inputs stored and its anchors selected at
the indices of a later chart along a shifted clock: a named replay of the
start whose anchors are those of the start at the later indices, through a
plain segment with exact hits which keeps every name and input in place. -/
theorem Endpoint.stored_selected (calculus : Packages.FormulaPacketClosure source) {X Z : Endpoint source}
    (past : X.Earlier Z) :
    ∃ (X₂ : Endpoint source) (h : X.Earlier X₂) (p : Retention X X₂) (v : ℕ → ℕ) (S : Segment X X X₂),
      X₂.instructions = X.instructions ++ X.ordinaryStores ++ [.select] ∧ X₂.n = X.n ∧ X₂.m = X.m ∧
      X₂.k = X.k ∧ X₂.d = X.d + X.n ∧ StrictMono v ∧ X.indexAt X₂ h = X.indexAt Z past ∘ v ∧
      p.NamedReplayData X (X.indexAt Z past ∘ v) (X.indexAt Z past ∘ v) ∧
      S.Plain ∧ S.Hits ∧ S.changes.flatMap Change.instructions = X.ordinaryStores ++ [.select] ∧
      (∀ ch ∈ S.changes, ch.Replayable) ∧
      (∀ i, (p.node i).val = i.val) ∧ (∀ i, (p.ordinary i).val = i.val) ∧
      (∀ i, (p.free i).val = i.val) ∧ (∀ i, (p.slot i).val = i.val) ∧
      ∃ e : X.n + X.k = X₂.n + X₂.k, ∀ x i, S.input x i = x (Fin.cast e i) := by
  obtain ⟨V, h, p, N, S, instr, hn, hm, hk, hd, idx, data, Splain, Shits, Sinstr, Srep, pnode, pord, pfree,
    pslot, e, Sinput⟩ := X.stored_prefix calculus X.n le_rfl
  have hI := Endpoint.indexAt_strictMono past
  let t : ℕ → ℕ := fun a => X.indexAt Z past (a + N) - N
  have big (a : ℕ) : N ≤ X.indexAt Z past (a + N) := (Nat.le_add_left N a).trans (hI.id_le (a + N))
  have ht : StrictMono t := by
    intro a a' lt
    have := hI (Nat.add_lt_add_right lt N)
    have h1 := big a
    have h2 := big a'
    simp only [t]
    omega
  have shift : (· + N) ∘ t = X.indexAt Z past ∘ (· + N) := by
    funext a
    simp only [Function.comp_apply, t]
    have := big a
    omega
  have hv : StrictMono (· + N : ℕ → ℕ) := fun _ _ lt => Nat.add_lt_add_right lt N
  let X₂ := V.selectAnchors t ht
  let Ssel : Segment V V X₂ := Segment.selectPrefix V t ht
  have step : V.Earlier X₂ := Ssel.earlier
  have tick : V.indexAt X₂ step = t := V.history.subsequence_indexAt t ht step
  have selAt : Ssel.atStart = id := V.history.subsequence_inputAt t ht Ssel.earlier
  have full : X.ordinaryStores.take X.n = X.ordinaryStores :=
    List.take_of_length_le (by simp [Endpoint.ordinaryStores])
  refine ⟨X₂, h.trans step, p.selectRight ht, (· + N), S.extend Ssel, ?_, hn, hm, hk, ?_, hv, ?_, ?_,
    Splain, Shits.extend (Segment.selectPrefix_hits V t ht) ⟨rfl, rfl⟩, ?_, ?_, pnode, pord, pfree, pslot, e, ?_⟩
  · have e' : X₂.instructions = V.instructions ++ [.select] := V.history.subsequence_instructions t ht
    rw [e', instr, full]
  · rw [← hd]
    rfl
  · rw [Endpoint.indexAt_trans h step, idx, tick, shift]
  · have d' := data.selectRight ht
    rw [shift] at d'
    exact d'
  · rw [Segment.extend_changes, List.flatMap_append, Change.flatMap_cast, Sinstr, full]
    rfl
  · intro ch hch
    rw [Segment.extend_changes] at hch
    rcases List.mem_append.mp hch with hch | hch
    · exact Srep ch hch
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hch
      change c' ∈ [Change.select] at hc'
      rw [List.mem_singleton] at hc'
      subst hc'
      exact Change.Replayable.cast _ _ trivial
  · intro x i
    rw [Segment.extend_input, selAt]
    exact Sinput x i

#print axioms absorb_ordinary_congr
#print axioms Change.Replayable.cast
#print axioms Endpoint.stored_prefix
#print axioms Endpoint.stored_selected

end Hilbert16.CleanRoom
