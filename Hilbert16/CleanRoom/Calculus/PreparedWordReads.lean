import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveFringeSymbolGrowth
import Hilbert16.CleanRoom.Calculus.WeakenSame
/-! # Prepared word evaluations and their owning symbol bounds -/

noncomputable section

namespace Hilbert16
open Blueprint OwningSymbols CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Q : PacketCore Tag F n b} {W : PacketRequest m n k b} {ι : Type}

private theorem test_weaken_overlay (T : PacketTest F n b W) (S : PacketRequest m n k b)
    (h : (S.overlay W).Refines W) : T.weaken h = T.withItems (S.overlay W) := by
  have geometry : (T.weaken h).geometry = T.geometry :=
    restrictAngularGeometry_self _ T.geometry_backstep.symm _
  cases T
  simp only [PacketTest.withItems, PacketTest.weaken] at geometry ⊢
  congr 1

/-- At the prepared demand of a word, its evaluation keeps the original lifts and covers every
point covered by the original evaluation. Its test family uses the word demands at the original
numerical controls and ordinary rooms. Source: `04-calculus.tex:46–77,95–127,245–313`. -/
theorem Blueprint.LooseEvaluationMap.exists_evaluation_at_controls (M : LooseEvaluationMap C Q)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (S : PacketRequest m n k b) (hprepare : (M.prepare S).Refines W) :
    ∃ E' : ∀ i, PacketEvaluation Q ((A.withItems (S.overlay W)).test i),
      (∀ i, (E' i).lift = (E i).lift) ∧
      ∀ i z, (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z →
        ((A.withItems (S.overlay W)).test i).CoverAt (E' i).domain (E' i).backgroundRawDomain z := by
  classical
  have transport (i : ι) (T : PacketTest F n b (S.overlay W))
      (hT : T = (A.withItems (S.overlay W)).test i)
      (e : PacketEvaluation Q T) (hlift : e.lift = (E i).lift)
      (covers : ∀ z, (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z →
        T.CoverAt e.domain e.backgroundRawDomain z) :
      ∃ e' : PacketEvaluation Q ((A.withItems (S.overlay W)).test i),
        e'.lift = (E i).lift ∧ ∀ z, (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z →
          ((A.withItems (S.overlay W)).test i).CoverAt e'.domain e'.backgroundRawDomain z := by
    subst T
    exact ⟨e, hlift, covers⟩
  have paid (i : ι) := transport i _ (test_weaken_overlay (A.test i) S _)
    (M.evaluateOverlay hprepare (E i)) (M.evaluateOverlay_lift hprepare (E i))
    (fun z hz => M.coverage S W hprepare (A.test i) (E i) z hz)
  choose evaluation lifts coverage using paid
  exact ⟨evaluation, lifts, coverage⟩

end Hilbert16
