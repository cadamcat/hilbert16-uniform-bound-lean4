import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialCommonContourSetup
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
/-! # Common contour parameters with the original side power -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- The common numerical floors for the contour regime also serve any
admissible side power. Source: `02-flags.tex:581–630`. -/
theorem initialCommon_admissibleContourSetup_exists
    (m : ℕ) {C w θ : ℝ} (Cnonnegative : 0 ≤ C)
    (weight : 2 ≤ w) (θPositive : 0 < θ) (θHalf : θ ≤ 1 / 2) (p : ℕ) :
    ∃ floor : ℝ, ∀ {k : ℕ} {F : FlagSignature m k} {P : FreePath F}
      {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
      (H : PathEstimates P D N width start) (wide : 4 ≤ width) (Cbound : H.constant ≤ C)
      (pbound : H.polylogPower ≤ p) (ε : Fin m → ℝ) (angle : ∀ j, θ ≤ ε j ∧ ε j ≤ 1 / 2)
      (s K : ℝ) (starts : start ≤ s) (KLower : 2 ≤ K) (KUpper : K ≤ 4),
      (∀ u, s < u → H.error.value u ≤ 1 / 100) →
      (∀ j u, s < u → floor ≤ P.referenceLog j u) →
      (∀ j l u, s < u → j < l → floor ≤ P.referenceLog j u - P.referenceLog l u) →
      ∃ S : Setup H, S.C = C ∧ S.Pw = p ∧ S.w = w ∧ S.K = K ∧
        S.ε = ε ∧ S.εmin = θ ∧ S.S0 = s := by
  obtain ⟨floor, build⟩ := initialCommon_contourSetup_exists m Cnonnegative weight θPositive θHalf p
  refine ⟨floor, ?_⟩
  intro k F P D N width start H wide Cbound pbound ε angle s K starts KLower KUpper errors refs gaps
  obtain ⟨S, hC, hP, hw, _, hε, hθ, hs⟩ := build H wide Cbound pbound ε angle s starts errors refs gaps
  let S' : Setup H := { S with K := K, hK2 := KLower, hK4 := KUpper }
  exact ⟨S', hC, hP, hw, rfl, hε, hθ, hs⟩

#print axioms initialCommon_admissibleContourSetup_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
