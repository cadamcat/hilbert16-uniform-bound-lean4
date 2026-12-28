import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
/-! # Explicit free rules after varying the ordinary backgrounds -/

noncomputable section

namespace Hilbert16.Blueprint

private theorem globalFreeNodeRule_of_freeData {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (q : ℕ) (B : ℝ) (tuning : Fin k → ℝ)
    (P Q : FreePath F) (hfree : P.freeLog = Q.freeLog)
    (huncapped : P.uncappedAnchor = Q.uncappedAnchor) (hanchor : P.anchor = Q.anchor)
    (hscale : ∀ c : Fin k,
      P.scale (F.freeNode c) (Q.anchor - B) = Q.scale (F.freeNode c) (Q.anchor - B))
    (l : Fin k) :
    GlobalFreeNodeRule A q P B tuning l → GlobalFreeNodeRule A q Q B tuning l := by
  intro h
  simpa only [GlobalFreeNodeRule, hfree, huncapped, hanchor, hscale] using h

/- Source: 02-flags.tex:288–336,338–364,389–392; 03-separation.tex:106–112.
Use the same anchor sequence/index/backstep/tunings as X at member q.
Transport the same global rules from X.path q to P. For each free-child scale,
use free_agreement on BOTH paths at anchor-B (hback and X.backstep), then
the global freeLog equality. Dependent reference logarithms may change with
the ordinary backgrounds; do not require equality of the whole referenceLog. -/
theorem ExplicitFlagPaths.globalRules_on_variation {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {B : ℝ} (X : ExplicitFlagPaths A B)
    (hglobal : X.GlobalRules) (q : ℕ) (P : FreePath F)
    (hfree : P.freeLog = (X.path q).freeLog) (hanchor : P.anchor = (X.path q).anchor)
    (huncapped : P.uncappedAnchor = (X.path q).uncappedAnchor)
    (hback : P.start < P.anchor - B) : FollowsFreeRules P := by
  refine ⟨A, X.subsequence q, B, X.tuning q, ?_⟩
  intro l
  have hscale : ∀ c : Fin k,
      P.scale (F.freeNode c) (P.anchor - B) =
        (X.path q).scale (F.freeNode c) ((X.path q).anchor - B) := by
    intro c
    have hlog :
        P.referenceLog (F.freeNode c) (P.anchor - B) =
          (X.path q).referenceLog (F.freeNode c) ((X.path q).anchor - B) := by
      calc
        P.referenceLog (F.freeNode c) (P.anchor - B) =
            (P.freeLog (P.anchor - B) c).re := by
              simpa using P.free_agreement c (P.anchor - B) hback
        _ = ((X.path q).freeLog ((X.path q).anchor - B) c).re := by
          have heval := congrArg
            (fun f : ℂ → ComplexSpace k => (f ((P.anchor - B : ℝ) : ℂ) c).re) hfree
          simpa [hanchor] using heval
        _ = (X.path q).referenceLog (F.freeNode c) ((X.path q).anchor - B) := by
          simpa using ((X.path q).free_agreement c
            ((X.path q).anchor - B) (X.backstep q)).symm
    change Real.exp (P.referenceLog (F.freeNode c) (P.anchor - B)) =
      Real.exp ((X.path q).referenceLog (F.freeNode c) ((X.path q).anchor - B))
    exact congrArg Real.exp hlog
  have hscale' : ∀ c : Fin k,
      (X.path q).scale (F.freeNode c) (P.anchor - B) =
        P.scale (F.freeNode c) (P.anchor - B) := by
    intro c
    simpa only [← hanchor] using (hscale c).symm
  exact globalFreeNodeRule_of_freeData A (X.subsequence q) B (X.tuning q)
    (X.path q) P hfree.symm huncapped.symm hanchor.symm hscale' l (hglobal q l)

end Hilbert16.Blueprint
