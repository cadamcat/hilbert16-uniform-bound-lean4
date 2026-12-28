import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedPoints
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.Separation.GoodPhase
/-! # Exact inputs of the certified points of a served strip -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b W ι} {near : Set (ComplexSpace n)} {order : ℕ}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}

/-- The ordinary match on the served strip and its unchanged free
functions give equality of full packet inputs at any matched point. -/
theorem WindowFrameServing.input_eq_of_ordinaryMatch {X : WindowFrameTrials K near order A}
    (S : WindowFrameServing K mark power R X) (i : ι) {z : ℂ}
    (same : X.tests.value i z = (A.test i).ordinary.value z) :
    (S.actual.test i).input z = (A.test i).input z := by
  unfold PacketTest.input
  rw [S.free_log i, S.ordinary i, X.tests.test_value, same]

/-- At the touched columns, the served family and the matched strip give
the exact values, rates, and logarithms of a certified point. In the case
which uses the preceding side, the same served member keeps that side
point above the lower edge of its own preceding room.
Source: `03-separation.tex:106–112,1128–1147`; `04-calculus.tex:695–817`. -/
theorem WindowFrameServing.certifiedPoint_of_matchedStrip {X : WindowFrameTrials K near order A}
    (S : WindowFrameServing K mark power R X) (i : ι)
    (E : PacketEvaluation C (S.actual.test i)) {lift : Bool → Fin m → Tag} (lifts : E.lift = lift)
    (atPoint : X.tests.value i (X.point i) = (A.test i).ordinary.value (X.point i))
    (error : (S.actual.test i).geometry.error.value (X.point i).re ≤ 1 / 10)
    (earlier : ∀ hj : 0 < (X.band i).val,
      ((A.test i).geometry.room (X.sign i) ⟨(X.band i).val - 1, by omega⟩).upper (X.point i).re ≤
        signedHeight (X.sign i) (X.point i) →
      let w := sidePointBefore (A.test i) (X.sign i) (X.band i) hj (X.point i)
      w ∈ ((S.actual.test i).geometry.room (X.sign i) ⟨(X.band i).val - 1, by omega⟩).domain ∧
        X.tests.value i w = (A.test i).ordinary.value w) :
    CertifiedPointClauses (A.test i) lift (S.actual.test i) E (X.sign i) (X.band i) (X.point i) := by
  refine ⟨S.input_eq_of_ordinaryMatch i atPoint, lifts, S.rate_eq i, S.logarithm_eq i, (S.usable i).1, error, ?_⟩
  intro hj above
  let w := sidePointBefore (A.test i) (X.sign i) (X.band i) hj (X.point i)
  obtain ⟨room, ordinary⟩ := earlier hj above
  have re : w.re = (X.point i).re := by simp [w, sidePointBefore, atHeight]
  have height : signedHeight (X.sign i) w =
      ((A.test i).geometry.room (X.sign i) ⟨(X.band i).val - 1, by omega⟩).side (X.point i).re := by
    exact Hilbert16.Separation.signedHeight_atHeight _ _ _
  have lower := room.2.1
  rw [re, height] at lower
  exact ⟨lower, S.input_eq_of_ordinaryMatch i ordinary⟩

#print axioms WindowFrameServing.input_eq_of_ordinaryMatch
#print axioms WindowFrameServing.certifiedPoint_of_matchedStrip

end Hilbert16.CleanRoom
