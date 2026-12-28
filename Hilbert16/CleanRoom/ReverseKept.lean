import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseBlock
import Hilbert16.CleanRoom.ReverseWidth
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StoreTransport
/-! # The reverse block keeps the anchors and the inputs

Stores do not move the inputs and only drop finitely many anchors, so
after the reverse Taylor block the input map of the start is the
identity and it carries the reached anchors to the old ones.
Source: `05-elimination.tex:51–66,254–281`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- A stage keeps its own anchors. -/
theorem Endpoint.anchorsKept_refl {X : Endpoint source} (h : X.Earlier X) : X.AnchorsKept X h :=
  Eventually.of_forall fun _ => by simp [Endpoint.inputAt, Endpoint.indexAt]

/-- `reverse_block_width`, also stating that the input map of the start
is the identity and carries the reached anchors to the old ones. -/
theorem reverse_block_kept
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
      I.AnchorsKept H'.endpoint W.earlier ∧
      HEq (I.inputAt H'.endpoint W.earlier) (@id (Space (I.n + I.k))) ∧
      ∃ v : StageWidth H'.endpoint, HEq v (w.shift i) ∧ v.Regular H'.endpoint := by
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨_, _, _, _, _, _, _, _, _, I.history, V, rfl, rfl, HEq.rfl, rfl, rfl, valid, by simp,
      Endpoint.anchorsKept_refl _, heq_of_eq (Endpoint.inputAt_refl _), w,
      heq_of_eq (Width.shift_zero w).symm, hw⟩
  | succ i ih =>
    intro hi
    obtain ⟨_, _, _, _, _, _, _, _, _, H', W, hd, hnE, hb, hret, hclock, validW, hch, kW, idW, v, hv,
      regv⟩ := ih (by omega)
    revert W hd hnE hb v
    generalize H'.endpoint = E
    intro W hd hnE hb hret hclock validW hch kW idW v hv regv
    let f : PacketFormula (E.d + 1) E.n E.m E.k := .base ⟨i, by omega⟩
    let w' : Fin E.n := ⟨n', by omega⟩
    have ok : (E.history.packet f).isSome := rfl
    have pos : ((E.history.packet f).get ok).Positive := E.history.positive _
    obtain ⟨adm', ok', pos', stored', valid'⟩ :=
      E.history.reverse_store_valid (closure E) W validW f trivial ok pos w' depth
    refine ⟨_, _, _, _, _, _, _, _, _, E.history.absorb _ adm' ok' pos' stored',
      W.extend (E.history.storeSegment _ adm' ok' pos' stored'), ?_, hnE, hb, hret, hclock, valid',
      ?_, kW.trans (E.history.absorb_anchorsKept _ adm' ok' pos' stored'
        (E.history.storeSegment _ adm' ok' pos' stored').earlier), ?_, ⟨v.exponent, v.strict, v.unit.map Fin.castSucc id id id⟩, ?_,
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
    · have eq : I.inputAt _ (W.extend (E.history.storeSegment _ adm' ok' pos' stored')).earlier =
          I.inputAt E W.earlier := by
        funext x
        have t := congrFun (Endpoint.inputAt_trans W.earlier
          (E.history.storeSegment _ adm' ok' pos' stored').earlier) x
        exact t.trans (congrArg (I.inputAt E W.earlier)
          (congrFun (E.history.absorb_inputAt _ adm' ok' pos' stored' _) x))
      exact (heq_of_eq eq).trans idW
    · rw [Width.shift_succ]
      exact Width.castSucc_heq (by omega) hnE W.sameFlag.symm W.sameFree.symm v (w.shift i) hv

#print axioms Endpoint.anchorsKept_refl
#print axioms reverse_block_kept

end Hilbert16.CleanRoom
