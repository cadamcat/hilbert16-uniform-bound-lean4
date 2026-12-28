import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.CertifiedWordData
import Hilbert16.CleanRoom.Calculus.PreparedDerivativeFamilies
import Hilbert16.CleanRoom.Calculus.PreparedDerivativeSuccessors
import Hilbert16.CleanRoom.Calculus.PreparedTerminalSuccessors
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DerivHistories
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.Separation.SuccessorFamilies
/-! # The prepared answers of a finite derivative request

All derivative requests draw their first tests from one answer of the
base packet. The prepared successor operations follow the word on the
same base histories, retaining the numerical receipts.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:245–313,356–402`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.OwningSymbols Hilbert16.PacketCalculus Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

variable (hm : 0 < m)

/-- The prepared successors at every word, with the original preparation
at the empty word. -/
def PreparedTerminalSuccessors.words (P : PreparedTerminalSuccessors D) :
    ∀ w : List (ComplexDerivativeSlot (n + k)), PreparedTerminalSuccessors (retainedWordPacket hm C D w).2
  | [] => P
  | slot :: w =>
    let K := wordKept hm C D w slot
    (P.words w).derivative K K.evaluationMap.coverage (retainedKept_cutoffJets hm _ _ slot)
      (retainedKept_readsWords hm _ _ slot)

-- The room and backstep of each test stay those of the selected base answer.
theorem PreparedTerminalSuccessors.wordAnswer (P : PreparedTerminalSuccessors D) (a : P.Answer)
    (joinless : (P.request a).retainedJoins = ∅) :
    ∀ (w : List (ComplexDerivativeSlot (n + k))) (r : PacketRequest m n k b),
      (wordBase hm C D w r).Refines (P.request a) → r.retainedJoins = ∅ →
      let S := P.words hm w
      ∃ aw : S.Answer, r.Refines (S.request aw) ∧ (S.request aw).retainedJoins = ∅ ∧
        (S.request aw).backstep = (P.request a).backstep ∧
        ∀ T : ControlledHistoryFamily D (P.request a), P.admits a T →
        ∃ U : ControlledHistoryFamily (retainedWordPacket hm C D w).2 (S.request aw),
          S.admits aw U ∧ FamilyFollows U T ∧ U.family.threshold = T.family.threshold
  | [], _, refines, _ =>
    ⟨a, refines, joinless, rfl, fun T admitted => ⟨T, admitted, FamilyFollows.refl T, rfl⟩⟩
  | slot :: w, r, refines, noJoins => by
    let H := P.words hm w
    let K := wordKept hm C D w slot
    let cover := K.evaluationMap.coverage
    let cutoffs := retainedKept_cutoffJets hm (retainedWordPacket hm C D w).1 (retainedWordPacket hm C D w).2 slot
    let readsWords := retainedKept_readsWords hm (retainedWordPacket hm C D w).1 (retainedWordPacket hm C D w).2 slot
    obtain ⟨aw, ready, joins, backstep, reads⟩ := P.wordAnswer a joinless w (wordStep hm C D w slot r) refines
      (prepare_derivRaised_joins _ _ noJoins)
    let answered : PreparedDerivativeAnswer H K := ⟨aw, r, ready, joins.trans noJoins.symm⟩
    refine ⟨answered,
      PacketRequest.overlay_refines_left (derivRaised_refines _ _ r) ((K.evaluationMap.refines _).trans ready),
      joins, backstep, ?_⟩
    intro T admitted
    obtain ⟨U, oldHeld, follows, threshold⟩ := reads T admitted
    let V := answered.family cover cutoffs readsWords U oldHeld
    have same : FamilyFollows V U := by
      refine ⟨fun i => ⟨rfl, rfl, rfl, rfl, fun sign j => ?_⟩,
        fun i => answered.family_lift (reads := readsWords) U oldHeld i, fun _ _ _ h => h, fun _ => rfl⟩
      have geometry : (V.family.test i).geometry = (U.family.test i).geometry :=
        answered.family_geometry (cover := cover) (cutoffs := cutoffs) (reads := readsWords) U oldHeld i
      rw [geometry]
    exact ⟨V, answered.admits_own cover cutoffs readsWords U oldHeld, same.trans follows, threshold⟩

/-- All base demands have one common joinless request, fixed before the
finite derivative comparisons and the marked families. -/
theorem exists_joinless_word_request (L : ℕ) (Q : PacketRequest m n k b) (joins : Q.retainedJoins = ∅) :
    ∃ B : PacketRequest m n k b, B.retainedJoins = ∅ ∧
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ L → (wordBase hm C D w Q).Refines B := by
  classical
  let words := (Hilbert16.OrdinaryPacketPackages.wordsUpTo (n := n) (k := k) L).toList
  let joined (l : List (List (ComplexDerivativeSlot (n + k)))) :=
    l.foldr (fun w acc => unionReq (wordBase hm C D w Q) acc) Q
  have joinless (l) : (joined l).retainedJoins = ∅ := by
    induction l with
    | nil => exact joins
    | cons w l ih =>
      change (wordBase hm C D w Q).retainedJoins ∪ (joined l).retainedJoins = ∅
      rw [wordBase_joins hm C D w Q joins, ih, Finset.empty_union]
  have contained (l) : ∀ w ∈ l, (wordBase hm C D w Q).Refines (joined l) := by
    induction l with
    | nil => intro w h; exact (List.not_mem_nil h).elim
    | cons w l ih =>
      intro v h
      rcases List.mem_cons.mp h with rfl | old
      · exact unionReq_refines_left _ _
      · exact (ih v old).trans (unionReq_refines_right _ _)
  exact ⟨joined words, joinless words, fun w hw =>
    contained words w (Finset.mem_toList.mpr (Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr hw))⟩

#print axioms PreparedTerminalSuccessors.words
#print axioms PreparedTerminalSuccessors.wordAnswer
#print axioms exists_joinless_word_request

end Hilbert16.CleanRoom.JointGrowth
