import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReversePositive
import Hilbert16.CleanRoom.ReverseStore
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreExtend
import Hilbert16.CleanRoom.StoreSegment
/-! # The reverse Taylor block at the start of a lifted segment -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A stored reverse Taylor polynomial of a base slot is the same change
after reading its counts and indices through equalities. -/
theorem Change.cast_store_reverse {d₁ n₁ m₁ k₁ d₂ n₂ m₂ k₂ : ℕ} (hd : d₁ = d₂) (hn : n₁ = n₂)
    (hm : m₁ = m₂) (hk : k₁ = k₂) (i₁ : Fin d₁) (i₂ : Fin d₂) (hi : i₁.val = i₂.val)
    (w₁ : Fin n₁) (w₂ : Fin n₂) (hw : w₁.val = w₂.val) (J : ℕ) :
    Change.cast hm hk (Change.store
      ((PacketFormula.base i₁ : PacketFormula d₁ n₁ m₁ k₁).reverseTaylor w₁ J)) =
    Change.store ((PacketFormula.base i₂ : PacketFormula d₂ n₂ m₂ k₂).reverseTaylor w₂ J) := by
  subst hd hn hm hk
  obtain rfl : i₁ = i₂ := Fin.ext hi
  obtain rfl : w₁ = w₂ := Fin.ext hw
  rfl

theorem reverseBlock_getElem? {n d m k depth i : ℕ} (h : i < d) :
    (reverseBlock n d m k depth)[i]? = some (Change.store
      ((PacketFormula.base (Fin.castAdd i (⟨i, h⟩ : Fin d)) : PacketFormula (d + i) (n + 1) m k).reverseTaylor
        (Fin.last n) depth)) := by
  unfold reverseBlock
  rw [List.getElem?_ofFn, dif_pos h]

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace StageHistory

variable {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- The admissibility half of `extend_reverse_store`, for a segment
which need not hit its start exactly. -/
theorem reverse_store_valid
    (closure : ∀ g : PacketFormula (d + 1) N M K, Stage.wellFormed Y B g → H.Formed g)
    {X I : Endpoint source} (V : Segment X I H.endpoint)
    (valid : ∀ (j : ℕ) (c : Change I.m I.k), V.changes[j]? = some c → V.validChange j c)
    (f : PacketFormula (d + 1) N M K) (adm : Stage.wellFormed Y B f)
    (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive) (w : Fin N) (J : ℕ) :
    ∃ (adm' : Stage.wellFormed Y B (f.reverseTaylor w J))
      (ok' : (H.packet (f.reverseTaylor w J)).isSome)
      (pos' : ((H.packet (f.reverseTaylor w J)).get ok').Positive)
      (stored' : Stage.canStore Y B (f.reverseTaylor w J) ok'),
      ∀ (j : ℕ) (c : Change I.m I.k),
        (V.extend (H.storeSegment _ adm' ok' pos' stored')).changes[j]? = some c →
          (V.extend (H.storeSegment _ adm' ok' pos' stored')).validChange j c := by
  have adm' : Stage.wellFormed Y B (f.reverseTaylor w J) :=
    PacketFormula.admissible_reverseTaylor f w adm J
  obtain ⟨ok', _, storable⟩ := closure _ adm'
  have pos' := H.reverse_positive f ok pos w J ok'
  obtain ⟨stored', _⟩ := storable pos'
  exact ⟨adm', ok', pos', stored',
    Segment.extend_valid V _ valid (H.storeSegment_structural _ adm' ok' pos' stored')⟩

end StageHistory

/-- With the formula closure on every chart, a segment ending at its
start `I` can be continued by the reverse Taylor polynomials of all the
base slots of `I` in the last ordinary coordinate, in order, keeping every
change admissible; retention and clock are unchanged. This is the
`reverseBlock` that opens a lifted segment (Comparison:148–155).
Source: `05-elimination.tex:254–281`. -/
theorem reverse_block_segment
    (closure : ∀ (E : Endpoint source) (g : PacketFormula (E.d + 1) E.n E.m E.k),
      Stage.wellFormed E.slots E.anchors g → E.history.Formed g)
    {X I : Endpoint source} (V : Segment X I I)
    (valid : ∀ (j : ℕ) (c : Change I.m I.k), V.changes[j]? = some c → V.validChange j c)
    {n' : ℕ} (hn : I.n = n' + 1) (depth : ℕ) :
    ∀ i ≤ I.d + 1, ∃ (Tag' : Type) (m' k' n'' d' : ℕ) (F' : FlagSignature m' k')
      (b' : Space n'') (Y' : Fin (d' + 1) → RealPacketField Tag' F' n'' b')
      (B' : PacketRegimeWitness (Y' 0).core) (H' : StageHistory source Y' B')
      (W : Segment X I H'.endpoint),
      H'.endpoint.d = I.d + i ∧ H'.endpoint.n = I.n ∧ W.retention = V.retention ∧ W.clock = V.clock ∧
      (∀ (j : ℕ) (c : Change I.m I.k), W.changes[j]? = some c → W.validChange j c) ∧
      W.changes = V.changes ++ (reverseBlock n' (I.d + 1) I.m I.k depth).take i := by
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨_, _, _, _, _, _, _, _, _, I.history, V, rfl, rfl, rfl, rfl, valid, by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨_, _, _, _, _, _, _, _, _, H', W, hd, hnE, hret, hclock, validW, hch⟩ := ih (by omega)
    revert W hd hnE
    generalize H'.endpoint = E
    intro W hd hnE hret hclock validW hch
    let f : PacketFormula (E.d + 1) E.n E.m E.k := .base ⟨i, by omega⟩
    let w : Fin E.n := ⟨n', by omega⟩
    have ok : (E.history.packet f).isSome := rfl
    have pos : ((E.history.packet f).get ok).Positive := E.history.positive _
    obtain ⟨adm', ok', pos', stored', valid'⟩ :=
      E.history.reverse_store_valid (closure E) W validW f trivial ok pos w depth
    refine ⟨_, _, _, _, _, _, _, _, _, E.history.absorb _ adm' ok' pos' stored',
      W.extend (E.history.storeSegment _ adm' ok' pos' stored'), ?_, hnE, hret, hclock, valid', ?_⟩
    · change E.d + 1 = I.d + (i + 1)
      omega
    · have lt : i < I.d + 1 := by omega
      have block := reverseBlock_getElem? (n := n') (m := I.m) (k := I.k) (depth := depth) lt
      have hd' : E.d + 1 = I.d + 1 + i := by omega
      have hn' : E.n = n' + 1 := by omega
      have same : Change.cast W.sameFlag.symm W.sameFree.symm (Change.store (f.reverseTaylor w depth)) =
          Change.store ((PacketFormula.base (Fin.castAdd i (⟨i, lt⟩ : Fin (I.d + 1))) :
            PacketFormula (I.d + 1 + i) (n' + 1) I.m I.k).reverseTaylor (Fin.last n') depth) :=
        Change.cast_store_reverse hd' hn' W.sameFlag.symm W.sameFree.symm ⟨i, by omega⟩
          (Fin.castAdd i (⟨i, lt⟩ : Fin (I.d + 1))) rfl w (Fin.last n') rfl depth
      have single : (E.history.storeSegment _ adm' ok' pos' stored').changes.map
          (Change.cast W.sameFlag.symm W.sameFree.symm) =
          [Change.store ((PacketFormula.base (Fin.castAdd i (⟨i, lt⟩ : Fin (I.d + 1))) :
            PacketFormula (I.d + 1 + i) (n' + 1) I.m I.k).reverseTaylor (Fin.last n') depth)] :=
        congrArg (fun c => [c]) same
      refine (Segment.extend_changes W _).trans ?_
      rw [hch, single, List.take_succ, block, Option.toList_some, List.append_assoc]

#print axioms Change.cast_store_reverse
#print axioms reverseBlock_getElem?
#print axioms StageHistory.reverse_store_valid
#print axioms reverse_block_segment

end Hilbert16.CleanRoom
