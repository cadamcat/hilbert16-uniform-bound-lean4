import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseBlock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StoreTransport
import Hilbert16.Retest.PrefixSupport
/-! # The request width carried through the reverse Taylor block -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace PacketFormula

theorem map_map_slots {c₁ c₂ c₃ n m k : ℕ} (τ : Fin c₁ → Fin c₂) (τ' : Fin c₂ → Fin c₃) :
    ∀ g : PacketFormula c₁ n m k,
      (g.map τ id id id).map τ' id id id = g.map (τ' ∘ τ) id id id
  | .base _ => rfl
  | .ordinary _ => rfl
  | .const _ => rfl
  | .monomial _ => rfl
  | .add f g => congrArg₂ PacketFormula.add (map_map_slots τ τ' f) (map_map_slots τ τ' g)
  | .mul f g => congrArg₂ PacketFormula.mul (map_map_slots τ τ' f) (map_map_slots τ τ' g)
  | .deriv j f => congrArg (PacketFormula.deriv j) (map_map_slots τ τ' f)
  | .freeDeriv j f => congrArg (PacketFormula.freeDeriv j) (map_map_slots τ τ' f)
  | .analytic s G U args =>
      congrArg (PacketFormula.analytic s G U) (funext fun i => map_map_slots τ τ' (args i))

theorem map_slots_id {c n m k : ℕ} (τ : Fin c → Fin c) (hτ : ∀ i, τ i = i) :
    ∀ g : PacketFormula c n m k, g.map τ id id id = g
  | .base i => congrArg PacketFormula.base (hτ i)
  | .ordinary _ => rfl
  | .const _ => rfl
  | .monomial _ => rfl
  | .add f g => congrArg₂ PacketFormula.add (map_slots_id τ hτ f) (map_slots_id τ hτ g)
  | .mul f g => congrArg₂ PacketFormula.mul (map_slots_id τ hτ f) (map_slots_id τ hτ g)
  | .deriv j f => congrArg (PacketFormula.deriv j) (map_slots_id τ hτ f)
  | .freeDeriv j f => congrArg (PacketFormula.freeDeriv j) (map_slots_id τ hτ f)
  | .analytic s G U args =>
      congrArg (PacketFormula.analytic s G U) (funext fun i => map_slots_id τ hτ (args i))

end PacketFormula

namespace Width

/-- Read a width on slots shifted by `i` new stores. -/
def shift {d n m k : ℕ} (i : ℕ) (w : Width d n m k) : Width (d + i) n m k :=
  ⟨w.exponent, w.strict, w.unit.map (Fin.castAdd i) id id id⟩

theorem shift_zero {d n m k : ℕ} (w : Width d n m k) : w.shift 0 = w := by
  obtain ⟨e, s, u⟩ := w
  simp only [shift, Width.mk.injEq, true_and, heq_eq_eq]
  exact PacketFormula.map_slots_id _ (fun _ => rfl) u

theorem shift_succ {d n m k : ℕ} (i : ℕ) (w : Width d n m k) :
    w.shift (i + 1) = ⟨(w.shift i).exponent, (w.shift i).strict,
      (w.shift i).unit.map Fin.castSucc id id id⟩ := by
  obtain ⟨e, s, u⟩ := w
  simp only [shift, Width.mk.injEq, true_and, heq_eq_eq]
  rw [PacketFormula.map_map_slots]
  rfl

theorem castSucc_heq {d₁ d₂ n₁ n₂ m₁ m₂ k₁ k₂ : ℕ} (hd : d₁ = d₂) (hn : n₁ = n₂)
    (hm : m₁ = m₂) (hk : k₁ = k₂) (w₁ : Width d₁ n₁ m₁ k₁) (w₂ : Width d₂ n₂ m₂ k₂)
    (h : HEq w₁ w₂) :
    HEq (⟨w₁.exponent, w₁.strict, w₁.unit.map Fin.castSucc id id id⟩ : Width (d₁ + 1) n₁ m₁ k₁)
      (⟨w₂.exponent, w₂.strict, w₂.unit.map Fin.castSucc id id id⟩ : Width (d₂ + 1) n₂ m₂ k₂) := by
  subst hd hn hm hk
  obtain rfl := eq_of_heq h
  rfl

theorem shift_heq {d₁ d₂ n₁ n₂ m₁ m₂ k₁ k₂ : ℕ} (hd : d₁ = d₂) (hn : n₁ = n₂)
    (hm : m₁ = m₂) (hk : k₁ = k₂) (w₁ : Width d₁ n₁ m₁ k₁) (w₂ : Width d₂ n₂ m₂ k₂)
    (h : HEq w₁ w₂) (i : ℕ) : HEq (w₁.shift i) (w₂.shift i) := by
  subst hd hn hm hk
  obtain rfl := eq_of_heq h
  rfl

end Width

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- `reverse_block_segment`, also carrying a regular width of the start
through the stores: after `i` stores the width read on the old slots
is a regular width of the reached chart, whose base is that of the start.
Source: `05-elimination.tex:51–66,254–281`. -/
theorem reverse_block_width
    (closure : ∀ (E : Endpoint source) (g : PacketFormula (E.d + 1) E.n E.m E.k),
      Stage.wellFormed E.slots E.anchors g → E.history.Formed g)
    {X I : Endpoint source} (V : Segment X I I)
    (valid : ∀ (j : ℕ) (c : Change I.m I.k), V.changes[j]? = some c → V.validChange j c)
    {n' : ℕ} (hn : I.n = n' + 1) (depth : ℕ) (w : StageWidth I) (hw : w.Regular I) :
    ∀ i ≤ I.d + 1, ∃ (Tag' : Type) (m' k' n'' d' : ℕ) (F' : FlagSignature m' k')
      (b' : Space n'') (Y' : Fin (d' + 1) → RealPacketField Tag' F' n'' b')
      (B' : PacketRegimeWitness (Y' 0).core) (H' : StageHistory source Y' B')
      (W : Segment X I H'.endpoint),
      H'.endpoint.d = I.d + i ∧ H'.endpoint.n = I.n ∧ HEq H'.endpoint.b I.b ∧ W.retention = V.retention ∧ W.clock = V.clock ∧
      (∀ (j : ℕ) (c : Change I.m I.k), W.changes[j]? = some c → W.validChange j c) ∧
      W.changes = V.changes ++ (reverseBlock n' (I.d + 1) I.m I.k depth).take i ∧
      ∃ v : StageWidth H'.endpoint, HEq v (w.shift i) ∧ v.Regular H'.endpoint := by
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨_, _, _, _, _, _, _, _, _, I.history, V, rfl, rfl, HEq.rfl, rfl, rfl, valid, by simp, w,
      heq_of_eq (Width.shift_zero w).symm, hw⟩
  | succ i ih =>
    intro hi
    obtain ⟨_, _, _, _, _, _, _, _, _, H', W, hd, hnE, hb, hret, hclock, validW, hch, v, hv, regv⟩ :=
      ih (by omega)
    revert W hd hnE hb v
    generalize H'.endpoint = E
    intro W hd hnE hb hret hclock validW hch v hv regv
    let f : PacketFormula (E.d + 1) E.n E.m E.k := .base ⟨i, by omega⟩
    let w' : Fin E.n := ⟨n', by omega⟩
    have ok : (E.history.packet f).isSome := rfl
    have pos : ((E.history.packet f).get ok).Positive := E.history.positive _
    obtain ⟨adm', ok', pos', stored', valid'⟩ :=
      E.history.reverse_store_valid (closure E) W validW f trivial ok pos w' depth
    refine ⟨_, _, _, _, _, _, _, _, _, E.history.absorb _ adm' ok' pos' stored',
      W.extend (E.history.storeSegment _ adm' ok' pos' stored'), ?_, hnE, hb, hret, hclock, valid',
      ?_, ⟨v.exponent, v.strict, v.unit.map Fin.castSucc id id id⟩, ?_,
      E.history.width_regular_absorb _ adm' ok' pos' stored' v regv⟩
    · change E.d + 1 = I.d + (i + 1)
      omega
    · have lt : i < I.d + 1 := by omega
      have block := reverseBlock_getElem? (n := n') (m := I.m) (k := I.k) (depth := depth) lt
      have hd' : E.d + 1 = I.d + 1 + i := by omega
      have hn' : E.n = n' + 1 := by omega
      have same : Change.cast W.sameFlag.symm W.sameFree.symm (Change.store (f.reverseTaylor w' depth)) =
          Change.store ((PacketFormula.base (Fin.castAdd i (⟨i, lt⟩ : Fin (I.d + 1))) :
            PacketFormula (I.d + 1 + i) (n' + 1) I.m I.k).reverseTaylor (Fin.last n') depth) :=
        Change.cast_store_reverse hd' hn' W.sameFlag.symm W.sameFree.symm ⟨i, by omega⟩
          (Fin.castAdd i (⟨i, lt⟩ : Fin (I.d + 1))) rfl w' (Fin.last n') rfl depth
      have single : (E.history.storeSegment _ adm' ok' pos' stored').changes.map
          (Change.cast W.sameFlag.symm W.sameFree.symm) =
          [Change.store ((PacketFormula.base (Fin.castAdd i (⟨i, lt⟩ : Fin (I.d + 1))) :
            PacketFormula (I.d + 1 + i) (n' + 1) I.m I.k).reverseTaylor (Fin.last n') depth)] :=
        congrArg (fun c => [c]) same
      refine (Segment.extend_changes W _).trans ?_
      rw [hch, single, List.take_succ, block, Option.toList_some, List.append_assoc]
    · rw [Width.shift_succ]
      exact Width.castSucc_heq (by omega) hnE W.sameFlag.symm W.sameFree.symm v (w.shift i) hv

#print axioms PacketFormula.map_map_slots
#print axioms PacketFormula.map_slots_id
#print axioms Width.shift_zero
#print axioms Width.shift_succ
#print axioms Width.shift_heq
#print axioms reverse_block_width

end Hilbert16.CleanRoom
