import Hilbert16.CleanRoom.Calculus.CurvePath
import Hilbert16.CleanRoom.Calculus.TrialAdmission
import Hilbert16.CleanRoom.Calculus.ProvisionalFamily
/-! # Readiness of curve paths at the points of trials

A rate and gap expression reads the logarithms and the rates at its column only, so a threshold in rates and gaps is
ready on a path wherever another path with the same logarithms and rates is ready. A curve path over a trial whose
background is the real background of the chart near the point has the logarithms and rates of the reference member
at the point, since the trial matches the first real jets there.
Source: `02-flags.tex:288–336`; `03-separation.tex:91–112`; `04-calculus.tex:36–77,663–694`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A rate or gap expression reads the logarithms and the rates at its column only. -/
theorem rateGap_eval_congr {e : RateExpression m} (shape : RateGapExpression e) {P Q : FreePath F} {u : ℝ}
    (same : ∀ l, Q.referenceLog l u = P.referenceLog l u ∧ Q.rate l u = P.rate l u) :
    e.eval Q u = e.eval P u := by
  rcases shape with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, _, rfl⟩ | ⟨i, j, _, rfl⟩ <;>
    simp only [RateExpression.eval, (same _).1, (same _).2]

/-- A common threshold is ready on a path at a column where its logarithms and rates are those of a ready path. -/
theorem CommonFar.ready_of_same {n₁ : ℕ} {b₁ : Space n₁} {R : PacketRequest m n₁ k b₁} {ι : Type}
    {A : ControlledPacketTests F b₁ R ι} {H : RateThreshold m} (common : CommonFar A H) {P Q : FreePath F} {u : ℝ}
    (same : ∀ l, Q.referenceLog l u = P.referenceLog l u ∧ Q.rate l u = P.rate l u) (ready : H.Ready P u) :
    H.Ready Q u := by
  intro e he
  rw [rateGap_eval_congr (common e he) same]
  exact ready e he

end Hilbert16.CleanRoom
