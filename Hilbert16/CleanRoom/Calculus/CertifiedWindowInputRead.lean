import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Tools.JointLawTrackedLiftPoints
/-! # Exact reads of the two supplied inputs and of the real column -/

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

end Hilbert16.CleanRoom
