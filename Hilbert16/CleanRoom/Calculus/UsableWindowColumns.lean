import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsDomainRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedWindowInputRead
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
/-! # Usable off-ray points on the same column -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}

/-- A usable real point has a positive-height usable point on its
column within any prescribed strip. An existing off-ray point is used
at its exact original position.
Source: `03-separation.tex:115–121,142–147`; `04-calculus.tex:695–817`. -/
theorem exists_usable_offRay_onColumn (T : PacketTest F n b R) {sign : Bool} {j : Fin m}
    {z : ℂ} (held : z ∈ usablePacketBand T sign j) (up : 0 ≤ signedHeight sign z)
    {width : ℝ} (width₀ : 0 < width) (strip : |z.im| ≤ width) :
    ∃ p : ℂ, p.re = z.re ∧ p.im ≠ 0 ∧ |p.im| ≤ width ∧ p ∈ usablePacketBand T sign j ∧
      0 ≤ signedHeight sign p ∧ (z.im ≠ 0 → p = z) := by
  by_cases off : z.im ≠ 0
  · exact ⟨z, rfl, off, strip, held, up, fun _ => rfl⟩
  have real : z.im = 0 := not_ne_iff.mp off
  let B := T.geometry.room sign j
  have start : B.start < z.re := held.1.1
  have zero : signedHeight sign z = 0 := by simp [signedHeight, real]
  have lower : B.lower z.re < 0 := held.1.2.1.trans_eq zero
  obtain ⟨_, middle, high⟩ := B.ordered _ start
  have good := (B.collar_small _ start).1
  have collar := B.collar_positive _ start
  have sideWidth := B.side_positive _ start
  have side : 0 < B.side z.re := by linarith
  let height := min width (B.side z.re) / 2
  have positive : 0 < height := half_pos (lt_min width₀ side)
  have belowWidth : height ≤ width := (half_le_self (lt_min width₀ side).le).trans (min_le_left _ _)
  have belowSide : height ≤ B.side z.re := (half_le_self (lt_min width₀ side).le).trans (min_le_right _ _)
  let p := atHeight sign z.re height
  have re : p.re = z.re := by simp [p, atHeight]
  have highP : signedHeight sign p = height := signedHeight_atHeight _ _ _
  have absP : |p.im| = height := by
    cases sign <;> simp [p, atHeight, lateralSign, abs_of_nonneg positive.le]
  refine ⟨p, re, ?_, absP.trans_le belowWidth, ?_, highP.symm ▸ positive.le, fun h => (h real).elim⟩
  · intro zeroP
    rw [zeroP, abs_zero] at absP
    exact positive.ne' absP.symm
  · exact ⟨⟨by rwa [re], by rw [re, highP]; linarith, by rw [re, highP]; linarith⟩, by rwa [re, highP]⟩

/-- At a column above the preceding upper edge the point is off the real
ray. -/
theorem not_real_above_sidePointBefore (T : PacketTest F n b R) {sign : Bool} {j : Fin m}
    (hj : 0 < j.val) {z : ℂ} (past : T.geometry.commonStart < z.re)
    (high : (T.geometry.room sign ⟨j.val - 1, by omega⟩).upper z.re ≤ signedHeight sign z) : z.im ≠ 0 := by
  let B := T.geometry.room sign (⟨j.val - 1, by omega⟩ : Fin m)
  have start : B.start < z.re := by dsimp [B]; rwa [T.geometry.common_start]
  obtain ⟨_, middle, upper⟩ := B.ordered z.re start
  have good := (B.collar_small _ start).1
  have collar := B.collar_positive _ start
  have width := B.side_positive _ start
  have positive : 0 < B.upper z.re := by linarith
  intro real
  have zero : signedHeight sign z = 0 := by simp [signedHeight, real]
  exact (not_le_of_gt positive) (high.trans_eq zero)

#print axioms exists_usable_offRay_onColumn
#print axioms not_real_above_sidePointBefore

end Hilbert16.CleanRoom
