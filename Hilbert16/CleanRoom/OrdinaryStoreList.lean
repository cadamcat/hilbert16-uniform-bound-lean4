import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryStore
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseMonomials
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.ReverseWidth
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreExtend
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StoreTransport
/-! # Storing the ordinary block before a substitution

Store the independent ordinary coordinates in order, preserving the
regular width, the original inputs and the selected start. This is a
finite part of the list of scalar calculations before the first
replacement. The stores leave all earlier slot numbers unchanged.
Source: `05-elimination.tex:48–58,84–98,254–269,334–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

theorem Width.shift_add {d n m k : ℕ} (w : Width d n m k) (i j : ℕ) :
    HEq ((w.shift i).shift j) (w.shift (i + j)) := by
  induction j with
  | zero => rw [shift_zero]; rfl
  | succ j ih =>
    rw [← Nat.add_assoc i j 1, shift_succ, shift_succ]
    exact castSucc_heq (by omega) rfl rfl rfl _ _ ih

#print axioms Width.shift_add

namespace Endpoint

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

private theorem cast_store_ordinary_list {m k m' k' d l : ℕ} (hm : m = m') (hk : k = k') (z : Fin l) :
    Change.cast hm hk (Change.store (PacketFormula.ordinary z : PacketFormula d l m k)) =
      Change.store (PacketFormula.ordinary z : PacketFormula d l m' k') := by
  subst hm hk
  rfl

set_option maxHeartbeats 1000000 in
theorem store_ordinary_list (U : Endpoint source)
    (closure : ∀ (E : Endpoint source) (g : PacketFormula (E.d + 1) E.n E.m E.k),
      Stage.wellFormed E.slots E.anchors g → E.history.Formed g)
    (w : StageWidth U) (regular : w.Regular U) :
    ∀ t ≤ U.n,
      ∃ (Y : Fin (U.d + t + 1) → RealPacketField U.Tag U.F U.n U.b)
        (B : PacketRegimeWitness (Y 0).core) (H : StageHistory source Y B)
        (W : Segment U U H.endpoint),
        W.retention = Retention.identity U ∧ W.clock = id ∧ W.Hits ∧ W.changes.length = t ∧
        (∀ c ∈ W.changes, c.Auxiliary) ∧
        U.inputAt H.endpoint W.earlier = id ∧
        (∃ N : ℕ, ∀ a, U.indexAt H.endpoint W.earlier a = a + N) ∧
        (∀ j : Fin U.n, j.val < t → W.earlier.Stores (.ordinary j)) ∧
        (∀ j : Fin U.n, j.val < t → ∃ i < t, ∃ (d l : ℕ) (z : Fin l), z.val = j.val ∧
          W.changes[i]? = some (.store (.ordinary z : PacketFormula d l U.m U.k))) ∧
        ∃ v : StageWidth H.endpoint, HEq v (w.shift t) ∧ v.Regular H.endpoint ∧
          ∀ x ∈ H.endpoint.field.core.realDomain, H.value v.formula x = U.history.value w.formula x := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨U.slots, U.anchors, U.history, Segment.identity U, rfl, rfl, Segment.identity_hits U,
      rfl, by simp [Segment.identity], U.inputAt_self _, ⟨0, congrFun (U.indexAt_self _)⟩, ?_, ?_, w, ?_, regular, fun _ _ => rfl⟩
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · rw [Width.shift_zero]; rfl
  | succ t ih =>
    intro ht
    obtain ⟨Y, B, H, W, retain, clock, hits, len, onlyStores, input, ⟨N, index⟩, slots, literal, v, eq, reg, value⟩ :=
      ih (by omega)
    let j : Fin U.n := ⟨t, ht⟩
    let f : PacketFormula (U.d + t + 1) U.n U.m U.k := .ordinary j
    obtain ⟨ok, pos, stored, read⟩ := H.endpoint.store_ordinary (closure H.endpoint) j
    let S := H.storeSegment f trivial ok pos stored
    let H' := H.absorb f trivial ok pos stored
    have same := H.absorb_inputAt f trivial ok pos stored S.earlier
    have newInput : U.inputAt H'.endpoint (W.extend S).earlier = id := by
      funext x
      exact (congrFun (inputAt_trans W.earlier S.earlier) x).trans
        ((congrArg _ (congrFun same x)).trans (congrFun input x))
    refine ⟨_, _, H', W.extend S, retain, clock,
      hits.extend (H.storeSegment_hits f trivial ok pos stored)
        (H.storeSegment_plain f trivial ok pos stored), ?_, ?_, newInput, ?_, ?_, ?_,
      ⟨v.exponent, v.strict, v.unit.map Fin.castSucc id id id⟩, ?_,
      H.width_regular_absorb f trivial ok pos stored v reg, ?_⟩
    · rw [Segment.extend_changes, List.length_append, len]
      rfl
    · intro c hc
      rw [Segment.extend_changes] at hc
      rcases List.mem_append.mp hc with left | right
      · exact onlyStores c left
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp right
        have h : a = .store f := List.mem_singleton.mp ha
        rw [h]
        exact (Change.Auxiliary.ordinary (d := U.d + t + 1) (m := U.m) (k := U.k) j).cast _ _
    · obtain ⟨N₀, shift⟩ : ∃ N₀ : ℕ, H.endpoint.indexAt H'.endpoint S.earlier =
          fun i => i + N₀ := ⟨_, H.absorb_indexAt f trivial ok pos stored S.earlier⟩
      refine ⟨N₀ + N, fun a => ?_⟩
      rw [indexAt_trans W.earlier S.earlier, shift, Function.comp_apply, index, Nat.add_assoc]
    · intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with lt | last
      · exact (slots l lt).extend S.earlier
      · obtain rfl : l = j := Fin.ext last
        obtain ⟨a, ha⟩ := read
        refine ⟨a, fun x hx => ?_⟩
        refine (ha x hx).trans ?_
        exact congrArg (fun y : Space (U.n + U.k) => y (Fin.castAdd U.k j))
          ((congrFun same x).trans (congrFun newInput x).symm)
    · intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with lt | last
      · obtain ⟨i, hi, d, l', z, hz, at_i⟩ := literal l lt
        refine ⟨i, by omega, d, l', z, hz, ?_⟩
        rw [Segment.extend_changes, List.getElem?_append_left (by omega)]
        exact at_i
      · refine ⟨t, by omega, U.d + t + 1, U.n, j, last.symm, ?_⟩
        rw [Segment.extend_changes, List.getElem?_append_right (by omega), len, Nat.sub_self]
        exact congrArg some (cast_store_ordinary_list _ _ j)
    · rw [Width.shift_succ]
      exact Width.castSucc_heq (by dsimp only [StageHistory.endpoint]; omega) rfl rfl rfl
        v (w.shift t) eq
    · intro x hx
      have inside := S.earlier.inside x hx
      rw [congrFun same x] at inside
      have e := PacketFormula.eval_map_eqOn Fin.castSucc
        (base := fun i => (Y i).value)
        (base' := fun i => (Stage.store Y B f ok stored i).value)
        (Stage.store Y B f ok stored 0).core.realDomain_open
        (fun i => Stage.store_value_castSucc Y B _ ok stored i)
        (Stage.store_scale Y B _ ok stored) v.formula hx
      exact e.trans (value x inside)

#print axioms store_ordinary_list

end Endpoint
end Hilbert16.CleanRoom
