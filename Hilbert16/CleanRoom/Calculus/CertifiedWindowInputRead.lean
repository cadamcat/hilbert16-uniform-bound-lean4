import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedOnServedColumn
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.Tools.JointLawTrackedLiftPoints
/-! # Exact reads of the two supplied inputs and of the real column -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {R W Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b W ι} {near : Set (ComplexSpace n)} {order : ℕ}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}

/-- The measured side point belongs to its original band room on the
same column. -/
theorem sidePointBefore_mem_room (O : PacketTest F n b Q) {z : ℂ} {sign : Bool} {j : Fin m}
    (past : O.geometry.commonStart < z.re) (hj : 0 < j.val) :
    sidePointBefore O sign j hj z ∈ (O.geometry.room sign ⟨j.val - 1, by omega⟩).domain := by
  let P := O.geometry.room sign ⟨j.val - 1, by omega⟩
  have after : P.start < z.re := by dsimp [P]; rwa [O.geometry.common_start]
  obtain ⟨low, middle, high⟩ := P.ordered z.re after
  have collar := P.collar_positive z.re after
  have side := P.side_positive z.re after
  have re : (sidePointBefore O sign j hj z).re = z.re := by simp [sidePointBefore, atHeight]
  have height : signedHeight sign (sidePointBefore O sign j hj z) = P.side z.re := signedHeight_atHeight _ _ _
  exact ⟨by rwa [re], by rw [re, height]; linarith, by rw [re, height]; linarith⟩

/-- The real point uses the zeroth jet of the same selected two-point
trial, while an off-ray point uses its prescribed first value.
Source: `04-calculus.tex:695–817`. -/
theorem WindowFrameTrials.ordinary_at_original {X : WindowFrameTrials K near order A}
    (i : ι) (O : PacketTest F n b Q) {z : ℂ} (column : z.re = (X.point i).re)
    (domain : z ∈ O.ordinary.domain) (offRay : z.im ≠ 0 → X.point i = z)
    (touches : X.tests.value i (X.point i) = O.ordinary.value (X.point i))
    (anchorValue : X.tests.reference i (X.point i).re = O.ordinary.real_reference (X.point i).re) :
    X.tests.value i z = O.ordinary.value z := by
  by_cases real : z.im = 0
  · have zr : (z.re : ℂ) = z := Complex.ext rfl (by simp [real])
    rw [← zr] at domain ⊢
    rw [X.tests.real_value, O.ordinary.real_agreement _ domain, column, anchorValue]
  · rwa [offRay real] at touches

/-- The original samples can be read on a trial built over a wider
reference band. The two matches still refer to the original input and
its original preceding side.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:695–817`. -/
theorem WindowFrameServing.certifiedPoint_forOriginal {X : WindowFrameTrials K near order A}
    (S : WindowFrameServing K mark power R X) (i : ι) (O : PacketTest F n b Q)
    (E : PacketEvaluation C (S.actual.test i)) {lift : Bool → Fin m → Tag} (lifts : E.lift = lift)
    {sign : Bool} {j : Fin m} {z : ℂ} (column : z.re = (X.point i).re)
    (atInput : X.tests.value i z = O.ordinary.value z) (free : (A.test i).path.freeLog = O.path.freeLog)
    (rates : ∀ l, (A.test i).path.rate l z.re = O.path.rate l z.re)
    (logs : ∀ l, (A.test i).path.referenceLog l z.re = O.path.referenceLog l z.re)
    (room : z ∈ ((S.actual.test i).geometry.room sign j).domain)
    (error : (S.actual.test i).geometry.error.value (X.point i).re ≤ 1 / 10)
    (earlier : ∀ hj : 0 < j.val,
      (O.geometry.room sign ⟨j.val - 1, by omega⟩).upper z.re ≤ signedHeight sign z →
      let w := sidePointBefore O sign j hj z
      w ∈ ((S.actual.test i).geometry.room sign ⟨j.val - 1, by omega⟩).domain ∧ X.tests.value i w = O.ordinary.value w) :
    CertifiedPointClauses O lift (S.actual.test i) E sign j z := by
  have exactInput {w : ℂ} (matched : X.tests.value i w = O.ordinary.value w) : (S.actual.test i).input w = O.input w := by
    unfold PacketTest.input
    rw [S.free_log i, free, S.ordinary i, X.tests.test_value, matched]
  refine ⟨exactInput atInput, lifts, fun l => ?_, fun l => ?_, room, column.symm ▸ error, fun hj high => ?_⟩
  · exact (column.symm ▸ S.rate_eq i l).trans (rates l)
  · exact (column.symm ▸ S.logarithm_eq i l).trans (logs l)
  · obtain ⟨inRoom, matched⟩ := earlier hj high
    have bound := inRoom.2.1
    have re : (sidePointBefore O sign j hj z).re = z.re := by simp [sidePointBefore, atHeight]
    have height : signedHeight sign (sidePointBefore O sign j hj z) =
        (O.geometry.room sign ⟨j.val - 1, by omega⟩).side z.re := signedHeight_atHeight _ _ _
    rw [re, height] at bound
    exact ⟨bound, exactInput matched⟩

#print axioms sidePointBefore_mem_room
#print axioms WindowFrameTrials.ordinary_at_original
#print axioms WindowFrameServing.certifiedPoint_forOriginal

end Hilbert16.CleanRoom
