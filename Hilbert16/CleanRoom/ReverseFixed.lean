import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaMapReverse
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseBlock
import Hilbert16.CleanRoom.ReverseKept
import Hilbert16.CleanRoom.ReverseWidth
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StoreTransport
/-! # The reverse block on the types of the start

Stores keep the tag, flag signature, ordinary inputs and base point of
the start, so the reverse Taylor block reaches a history of the same
types. Its input map is the identity, it keeps the anchors, the base
slots and the scale, and each stored slot is, on the room, the reverse
Taylor polynomial of the corresponding base slot of the start.
Source: `05-elimination.tex:51–66,254–281`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

theorem reverse_block_fixed
    (closure : ∀ (E : Endpoint source) (g : PacketFormula (E.d + 1) E.n E.m E.k),
      Stage.wellFormed E.slots E.anchors g → E.history.Formed g)
    {X I : Endpoint source} (V : Segment X I I)
    (valid : ∀ (j : ℕ) (c : Change I.m I.k), V.changes[j]? = some c → V.validChange j c)
    {n' : ℕ} (hn : I.n = n' + 1) (depth : ℕ) (w : StageWidth I) (hw : w.Regular I) :
    ∀ (i : ℕ) (hi : i ≤ I.d + 1),
      ∃ (Y' : Fin (I.d + i + 1) → RealPacketField I.Tag I.F I.n I.b)
        (B' : PacketRegimeWitness (Y' 0).core) (H' : StageHistory source Y' B')
        (W : Segment X I H'.endpoint),
        W.retention = V.retention ∧ W.clock = V.clock ∧
        (∀ (j : ℕ) (c : Change I.m I.k), W.changes[j]? = some c → W.validChange j c) ∧
        W.changes = V.changes ++ (reverseBlock n' (I.d + 1) I.m I.k depth).take i ∧
        I.AnchorsKept H'.endpoint W.earlier ∧ I.inputAt H'.endpoint W.earlier = id ∧
        (∃ N : ℕ, ∀ a, I.indexAt H'.endpoint W.earlier a = a + N) ∧
        (∀ j : Fin (I.d + 1), (Y' (Fin.castLE (by omega) j)).value = (I.slots j).value) ∧
        EqOn (Y' 0).scale (I.slots 0).scale (Y' 0).core.realDomain ∧
        (∀ (s : ℕ) (hs : s < i), ∀ x ∈ (Y' 0).core.realDomain,
          (Y' ⟨I.d + 1 + s, by omega⟩).value x =
            I.history.value ((PacketFormula.base ⟨s, by omega⟩ :
              PacketFormula (I.d + 1) I.n I.m I.k).reverseTaylor ⟨n', by omega⟩ depth) x) ∧
        (∀ {k' : ℕ} (free : Fin k' → Fin I.k) (ρ : ℕ → ℝ) (pw : ℕ),
          (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
          RoomIn I.anchors.point ρ pw (frozenSlice free I.anchors.point) I.field.core.realDomain →
          RoomIn H'.endpoint.anchors.point (ρ ∘ I.indexAt H'.endpoint W.earlier) pw
            (frozenSlice free H'.endpoint.anchors.point) H'.endpoint.field.core.realDomain) ∧
        ∃ v : StageWidth H'.endpoint, HEq v (w.shift i) ∧ v.Regular H'.endpoint ∧
          ∀ x ∈ H'.endpoint.field.core.realDomain, H'.value v.formula x = I.history.value w.formula x := by
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨I.slots, I.anchors, I.history, V, rfl, rfl, valid, by simp,
      Endpoint.anchorsKept_refl _, Endpoint.inputAt_refl _,
      ⟨0, fun a => congrFun (Endpoint.indexAt_refl V.earlier) a⟩, fun j => rfl, fun _ _ => rfl,
      fun s hs => absurd hs (Nat.not_lt_zero s),
      fun free ρ pw _ room => (congrArg (fun f => RoomIn I.anchors.point (ρ ∘ f) pw
        (frozenSlice free I.anchors.point) I.field.core.realDomain)
        (Endpoint.indexAt_refl V.earlier)).mpr room,
      w, heq_of_eq (Width.shift_zero w).symm, hw, fun _ _ => rfl⟩
  | succ i ih =>
    intro hi
    obtain ⟨Y', B', H', W, hret, hclock, validW, hch, kW, idW, shiftW, baseW, scaleW, slotsW, roomW,
      v, hv, regv, vW⟩ := ih (by omega)
    let f : PacketFormula (I.d + i + 1) I.n I.m I.k := .base ⟨i, by omega⟩
    let w' : Fin I.n := ⟨n', by omega⟩
    have ok : (H'.packet f).isSome := rfl
    have pos : ((H'.packet f).get ok).Positive := H'.positive _
    obtain ⟨adm', ok', pos', stored', valid'⟩ :=
      H'.reverse_store_valid (closure H'.endpoint) W validW f trivial ok pos w' depth
    have idS := H'.absorb_inputAt _ adm' ok' pos' stored'
      (H'.storeSegment (f.reverseTaylor w' depth) adm' ok' pos' stored').earlier
    have inside : ∀ x ∈ (Stage.store Y' B' (f.reverseTaylor w' depth) ok' stored' 0).core.realDomain,
        x ∈ (Y' 0).core.realDomain := by
      intro x hx
      have e := Endpoint.Earlier.inside
        (H'.storeSegment (f.reverseTaylor w' depth) adm' ok' pos' stored').earlier x hx
      rwa [congrFun idS x] at e
    refine ⟨_, _, H'.absorb (f.reverseTaylor w' depth) adm' ok' pos' stored',
      W.extend (H'.storeSegment (f.reverseTaylor w' depth) adm' ok' pos' stored'),
      hret, hclock, valid', ?_,
      kW.trans (H'.absorb_anchorsKept _ adm' ok' pos' stored'
        (H'.storeSegment (f.reverseTaylor w' depth) adm' ok' pos' stored').earlier),
      ?_, ?_, ?_, ?_, ?_, ?_, ⟨v.exponent, v.strict, v.unit.map Fin.castSucc id id id⟩, ?_,
      H'.width_regular_absorb _ adm' ok' pos' stored' v regv, ?_⟩
    · -- the changes
      have lt : i < I.d + 1 := by omega
      have block := reverseBlock_getElem? (n := n') (m := I.m) (k := I.k) (depth := depth) lt
      have hd' : H'.endpoint.d + 1 = I.d + 1 + i := by
        show I.d + i + 1 = I.d + 1 + i
        omega
      have hn' : H'.endpoint.n = n' + 1 := hn
      have same : Change.cast W.sameFlag.symm W.sameFree.symm
          (Change.store (f.reverseTaylor w' depth)) =
          Change.store ((PacketFormula.base (Fin.castAdd i (⟨i, lt⟩ : Fin (I.d + 1))) :
            PacketFormula (I.d + 1 + i) (n' + 1) I.m I.k).reverseTaylor (Fin.last n') depth) :=
        Change.cast_store_reverse hd' hn' W.sameFlag.symm W.sameFree.symm ⟨i, by omega⟩
          (Fin.castAdd i (⟨i, lt⟩ : Fin (I.d + 1))) rfl w' (Fin.last n') rfl depth
      have single : (H'.storeSegment _ adm' ok' pos' stored').changes.map
          (Change.cast W.sameFlag.symm W.sameFree.symm) =
          [Change.store ((PacketFormula.base (Fin.castAdd i (⟨i, lt⟩ : Fin (I.d + 1))) :
            PacketFormula (I.d + 1 + i) (n' + 1) I.m I.k).reverseTaylor (Fin.last n') depth)] :=
        congrArg (fun c => [c]) same
      refine (Segment.extend_changes W _).trans ?_
      rw [hch, single, List.take_succ, block, Option.toList_some, List.append_assoc]
    · -- the input map
      funext x
      have t := congrFun (Endpoint.inputAt_trans W.earlier
        (H'.storeSegment (f.reverseTaylor w' depth) adm' ok' pos' stored').earlier) x
      exact t.trans ((congrArg (I.inputAt H'.endpoint W.earlier) (congrFun idS x)).trans
        (congrFun idW x))
    · -- the index map
      obtain ⟨N, hN⟩ := shiftW
      have seg := (H'.storeSegment (f.reverseTaylor w' depth) adm' ok' pos' stored').earlier
      have e₁ := Endpoint.indexAt_trans W.earlier seg
      obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, H'.endpoint.indexAt
          (H'.absorb (f.reverseTaylor w' depth) adm' ok' pos' stored').endpoint seg =
          fun a => a + N₀ :=
        ⟨_, H'.absorb_indexAt (f.reverseTaylor w' depth) adm' ok' pos' stored' seg⟩
      refine ⟨N₀ + N, fun a => ?_⟩
      have t := congrFun e₁ a
      rw [hN₀] at t
      simp only [Function.comp_apply] at t
      rw [hN] at t
      exact t.trans (by omega)
    · -- the base slots
      intro j
      have e : (Fin.castLE (by omega) j : Fin (I.d + i + 1 + 1)) =
          Fin.castSucc (Fin.castLE (by omega) j : Fin (I.d + i + 1)) := Fin.ext rfl
      show (Stage.store Y' B' (f.reverseTaylor w' depth) ok' stored'
        (Fin.castLE (by omega) j)).value = _
      rw [e]
      exact (Stage.store_value_castSucc Y' B' _ ok' stored' _).trans (baseW j)
    · -- the scale
      intro x hx
      exact (Stage.store_scale Y' B' _ ok' stored' hx).trans (scaleW (inside x hx))
    · -- the stored reverse Taylor slots
      intro s hs x hx
      have hx' := inside x hx
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with lt | eq
      · have e : (⟨I.d + 1 + s, by omega⟩ : Fin (I.d + i + 1 + 1)) =
            Fin.castSucc (⟨I.d + 1 + s, by omega⟩ : Fin (I.d + i + 1)) := Fin.ext rfl
        show (Stage.store Y' B' (f.reverseTaylor w' depth) ok' stored'
          ⟨I.d + 1 + s, by omega⟩).value x = _
        rw [e]
        exact (congrFun (Stage.store_value_castSucc Y' B' _ ok' stored' _) x).trans (slotsW s lt x hx')
      · subst eq
        have atStep : (H'.absorb _ adm' ok' pos' stored').endpoint.instructions[
            H'.endpoint.instructions.length]? = some (.absorb (f.reverseTaylor w' depth)) := by
          rw [H'.absorb_instructions _ adm' ok' pos' stored']
          simp
        have stored := Endpoint.Earlier.stored
          (H'.storeSegment (f.reverseTaylor w' depth) adm' ok' pos' stored').earlier
          (f.reverseTaylor w' depth) atStep
          ⟨I.d + 1 + s, by first | omega | (dsimp only [StageHistory.endpoint]; omega)⟩
          (by show I.d + 1 + s = I.d + s + 1; omega) x hx
        rw [congrFun idS x] at stored
        refine stored.trans ?_
        have hle : I.d + 1 ≤ I.d + s + 1 := by omega
        have hmap : ((PacketFormula.base ⟨s, by omega⟩ : PacketFormula (I.d + 1) I.n I.m I.k).reverseTaylor
            ⟨n', by omega⟩ depth).map (Fin.castLE hle) id id id = f.reverseTaylor w' depth := by
          rw [PacketFormula.map_reverseTaylor]
          rfl
        have eqon := PacketFormula.eval_map_eqOn (Fin.castLE hle)
          (base := fun j => (I.slots j).value) (base' := fun j => (Y' j).value)
          (Y' 0).core.realDomain_open (fun j => baseW j) scaleW
          ((PacketFormula.base ⟨s, by omega⟩ : PacketFormula (I.d + 1) I.n I.m I.k).reverseTaylor
            ⟨n', by omega⟩ depth)
        show PacketFormula.eval (fun j => (Y' j).value) (Y' 0).scale (f.reverseTaylor w' depth) (id x) =
          PacketFormula.eval (fun j => (I.slots j).value) (I.slots 0).scale _ x
        rw [← hmap]
        exact eqon hx'
    · -- the rooms about the anchors
      intro k' free ρ pw unit room
      have seg := (H'.storeSegment (f.reverseTaylor w' depth) adm' ok' pos' stored').earlier
      have R := H'.roomIn_absorb (f.reverseTaylor w' depth) adm' ok' pos' stored'
        (roomW free ρ pw unit room) ((Endpoint.indexAt_strictMono W.earlier).tendsto_atTop.eventually unit)
      have e₁ := Endpoint.indexAt_trans W.earlier seg
      have e₂ := H'.absorb_indexAt (f.reverseTaylor w' depth) adm' ok' pos' stored' seg
      rw [e₂] at e₁
      exact (congrArg (fun g => RoomIn
        (H'.absorb (f.reverseTaylor w' depth) adm' ok' pos' stored').endpoint.anchors.point (ρ ∘ g) pw
        (frozenSlice free
          (H'.absorb (f.reverseTaylor w' depth) adm' ok' pos' stored').endpoint.anchors.point)
        (H'.absorb (f.reverseTaylor w' depth) adm' ok' pos' stored').endpoint.field.core.realDomain)
        e₁).mpr R
    · -- the width
      rw [Width.shift_succ]
      exact Width.castSucc_heq
        (by first | rfl | omega | (dsimp only [StageHistory.endpoint]; omega)) rfl W.sameFlag.symm W.sameFree.symm v
        (w.shift i) hv
    · -- the width value
      intro x hx
      have e := PacketFormula.eval_map_eqOn Fin.castSucc
        (base := fun j => (Y' j).value)
        (base' := fun j => (Stage.store Y' B' (f.reverseTaylor w' depth) ok' stored' j).value)
        (Stage.store Y' B' (f.reverseTaylor w' depth) ok' stored' 0).core.realDomain_open
        (fun j => Stage.store_value_castSucc Y' B' _ ok' stored' j)
        (Stage.store_scale Y' B' _ ok' stored') v.formula hx
      exact e.trans (vW x (inside x hx))

#print axioms reverse_block_fixed

end Hilbert16.CleanRoom
