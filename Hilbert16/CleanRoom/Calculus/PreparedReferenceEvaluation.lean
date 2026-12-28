import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.OwnPathEstimates
import Hilbert16.CleanRoom.Calculus.PreparedBefore
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Graph evaluation on the prepared free continuation
Source: 04-calculus.tex:34–77,795–812,839–855.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- An evaluation may use the entire free path of the prepared reference.
Its real backgrounds and numerical comparisons agree with the reading
family through the reading cut. The ordinary input is the reading test. -/
def PreparedBeforeData.evaluationFamily_of_entireReference
    {A B : ControlledPacketTests F b R ι} {reserve : ℝ} {nonnegative : 0 ≤ reserve}
    (P : PreparedBeforeData A reserve nonnegative) {oldSource : Set (Space (n + k))} {oldFree : Set (Space k)}
    {H : RateThreshold m}
    (path : ∀ i, (B.test i).path = wholePath P.reference i)
    (ordinary : ∀ i, (B.test i).ordinary = (A.test i).ordinary)
    (threshold : B.threshold = A.threshold)
    (later : ∀ i, (A.test i).workingAnchor ≤ (B.test i).workingAnchor)
    (starts : ∀ i t, (A.test i).workingAnchor - R.backstep ≤ t → H.Ready (A.test i).path t →
      (B.test i).workingAnchor - R.backstep ≤ t) :
    GraphEvaluationFamily oldSource oldFree A H where
  actual := B
  free_log_eq i z _ := by rw [path i]; exact congrFun (P.freeLog i) z
  ordinary_eq := ordinary
  free_anchor_eq i := by rw [path i]; exact P.anchor i
  uncapped_anchor_eq i := by rw [path i]; exact P.marks i
  anchor_le := later
  real_background_eq i t past _ := by
    rw [path i]
    have same := (P.backgrounds i).closure
      ((P.reference.test i).path.referenceBackground_smooth.continuous)
      ((A.test i).path.referenceBackground_smooth.continuous)
    rw [closure_Ioi] at same
    exact same past
  ready i z target := by
    have eval (e : RateExpression m) : e.eval (B.test i).path z.re = e.eval (A.test i).path z.re := by
      rw [path i]
      exact (RateExpression.eval_congr
        (P := wholePath P.reference i) (Q := (P.reference.test i).path) rfl rfl e z.re).trans
          (P.rateAgreement i e target.1.1)
    refine ⟨starts i z.re target.1.1 target.1.2.2, fun e he shape => ?_, fun e he => ?_⟩
    · rw [eval]
      exact target.1.2.1 e (threshold ▸ he) shape
    · rw [eval]
      exact target.1.2.2 e he

#print axioms PreparedBeforeData.evaluationFamily_of_entireReference

end Hilbert16.CleanRoom
