import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedWordData
import Hilbert16.CleanRoom.Calculus.PositiveWordRepresentatives
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.WeakenSame
import Hilbert16.CleanRoom.Calculus.WordSymbolDemands
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # Evaluation of the word packets at the original controls

Compose the evaluation preparations before applying them to a test. The requested word labels are
then evaluated on an overlay of the working request, with its original numerical controls and
ordinary room. Coverage of the original evaluation gives coverage of the requested word labels.
Source: `04-calculus.tex:46–77,95–127,245–313,356–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- The prepared evaluation of a retained packet of a word is the composition of its derivative
evaluations. -/
private def wordEvaluationMap (hm : 0 < m) (C : PacketCore Tag F n b) (D : PacketData C) :
    ∀ w : List (ComplexDerivativeSlot (n + k)), LooseEvaluationMap C (retainedWordPacket hm C D w).1
  | [] => LooseEvaluationMap.identity C
  | slot :: w => (wordEvaluationMap hm C D w).comp (wordKept hm C D w slot).evaluationMap
      (retainedKept_readsWords hm _ _ slot)

private theorem wordEvaluationMap_prepare (hm : 0 < m) (C : PacketCore Tag F n b) (D : PacketData C) :
    ∀ (w : List (ComplexDerivativeSlot (n + k))) (S : PacketRequest m n k b),
      (wordEvaluationMap hm C D w).prepare S = wordPrepared hm C D w S
  | [], _ => rfl
  | slot :: w, S => wordEvaluationMap_prepare hm C D w ((wordKept hm C D w slot).evaluationMap.prepare S)

private theorem test_weaken_overlay (T : PacketTest F n b R) (S : PacketRequest m n k b)
    (h : (S.overlay R).Refines R) : T.weaken h = T.withItems (S.overlay R) := by
  have geometry : (T.weaken h).geometry = T.geometry :=
    restrictAngularGeometry_self _ T.geometry_backstep.symm _
  cases T
  simp only [PacketTest.withItems, PacketTest.weaken] at geometry ⊢
  congr 1

/-- At the prepared demand of a word, its evaluation keeps the original lifts and covers every
point covered by the original evaluation. Its test family uses the word demands at the original
numerical controls and ordinary rooms. -/
theorem exists_wordEvaluation_at_controls (hm : 0 < m) (D : PacketData C)
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (w : List (ComplexDerivativeSlot (n + k))) (S : PacketRequest m n k b)
    (hS : (wordPrepared hm C D w S).Refines R) :
    ∃ E' : ∀ i, PacketEvaluation (retainedWordPacket hm C D w).1 ((A.withItems (S.overlay R)).test i),
      (∀ i, (E' i).lift = (E i).lift) ∧
      ∀ i z, (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z →
        ((A.withItems (S.overlay R)).test i).CoverAt (E' i).domain (E' i).backgroundRawDomain z := by
  classical
  let M := wordEvaluationMap hm C D w
  have hprepare : (M.prepare S).Refines R := by
    rwa [wordEvaluationMap_prepare]
  have transport (i : ι) (T : PacketTest F n b (S.overlay R))
      (hT : T = (A.withItems (S.overlay R)).test i)
      (e : PacketEvaluation (retainedWordPacket hm C D w).1 T) (hlift : e.lift = (E i).lift)
      (covers : ∀ z, (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z →
        T.CoverAt e.domain e.backgroundRawDomain z) :
      ∃ e' : PacketEvaluation (retainedWordPacket hm C D w).1 ((A.withItems (S.overlay R)).test i),
        e'.lift = (E i).lift ∧ ∀ z, (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z →
          ((A.withItems (S.overlay R)).test i).CoverAt e'.domain e'.backgroundRawDomain z := by
    subst T
    exact ⟨e, hlift, covers⟩
  have paid (i : ι) := transport i _ (test_weaken_overlay (A.test i) S _)
    (M.evaluateOverlay hprepare (E i)) (M.evaluateOverlay_lift hprepare (E i))
    (fun z hz => M.coverage S R hprepare (A.test i) (E i) z hz)
  choose evaluation lifts coverage using paid
  exact ⟨evaluation, lifts, coverage⟩

/-- The family controls of a test are retained when its finite demands are changed. -/
theorem withinControls_on_word_items {A : ControlledPacketTests F b R ι} {K : FamilyControls m}
    (h : A.WithinControls K) (S : PacketRequest m n k b) :
    (A.withItems (S.overlay R)).WithinControls K :=
  { h with }

/-- Every word packet carries the prepared family at the original controls. -/
theorem carries_on_word_items (hm : 0 < m) (D : PacketData C) {A : ControlledPacketTests F b R ι}
    (h : D.carrier.Carries A) (w : List (ComplexDerivativeSlot (n + k))) (S : PacketRequest m n k b) :
    (retainedWordPacket hm C D w).2.carrier.Carries (A.withItems (S.overlay R)) :=
  retainedWordPacket_carries hm C D w { h with }

/-- The word evaluation covers a requested label one band deeper on the preceding fringe. -/
theorem word_label_covered_on_fringe {Q : PacketCore Tag F n b}
    {T : PacketTest F n b R} (e : PacketEvaluation Q T) {sign : Bool} {p : Fin m}
    (hp : p.val + 1 < m) {α : Space (p.val + 1)}
    (label : (sign, (⟨⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩, α⟩ : PacketLabel m)) ∈ R.labels)
    {z : ℂ} (fringe : z ∈ (T.geometry.room sign p).fringe)
    (cover : T.CoverAt e.domain e.backgroundRawDomain z) :
    z ∈ e.domain sign ⟨⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩, α⟩ :=
  cover.1 _ _ (Or.inl ⟨⟨p.val + 1, hp⟩, α, rfl, label,
    (SourceAlgebra.fringe_subset_next_belowSide T.geometry hp fringe).1⟩)

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.exists_wordEvaluation_at_controls
#print axioms Hilbert16.CleanRoom.Cleanup.withinControls_on_word_items
#print axioms Hilbert16.CleanRoom.Cleanup.carries_on_word_items
#print axioms Hilbert16.CleanRoom.Cleanup.word_label_covered_on_fringe
