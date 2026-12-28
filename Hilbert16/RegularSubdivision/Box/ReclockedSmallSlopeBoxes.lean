import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.RegularSubdivision.Box.ReclockedUniformBoxes
import Hilbert16.ScalarSubdivision.ActualSmallSlopeBoxes
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.ClockChangeAfterScaling
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchInnerField
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.GuardedInnerExtensions
import Hilbert16.ScalarSubdivision.StateScaling
/-! # Actual small-slope inner boxes in a compatible Euler clock -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

/-- The full small-slope child retains its lower order and larger disk
after the compatible physical clock change. The constants precede the
scale, clock center and selected physical subregion.
Source: 09-subdivision.tex:461–510. -/
theorem exists_reclockedSmallSlopeInnerBox_reg (C : RegularCriticalBranch P B n θ) (hn : 0 < n)
    {K H : ℝ} (hK : 1 ≤ K) (hH : 0 < H) :
    ∃ δ α : ℝ, 0 < δ ∧ 0 < α ∧
      ∀ (s : Space (a + 1) → ℝ)
        (D : StateScalingDomain C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)))
        (c : Space a → ℝ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
        (E : ClockChangeDomain C.positiveCenterPiece c σ) (hsub : D.region ⊆ E.region),
        (∀ x ∈ D.region,
          let q := clockBasePoint P x
          0 < s q ∧ s q ≤ δ ∧ 0 < C.radius q ∧
            (K⁻¹ * s q ≤ C.radius q ∧ C.radius q ≤ K * s q) ∧
            |innerScalingSlope s q / C.innerLeading q 1 (s q)| ≤ α ∧
            |((stateScalingPiece C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)) D).coordinate x).2| < H) →
        ∃ Q : UniformBoxForm
          (clockChangePiece (stateScalingPiece C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)) D)
            c hσ (clockChangeDomain_afterStateScaling _ D c σ E hsub)),
          Q.order = n ∧ Q.radius = H := by
  obtain ⟨δ, α, hδ, hα, hbox⟩ := C.exists_smallSlopeInnerBox hn hK hH
  refine ⟨δ, α, hδ, hα, ?_⟩
  intro s D c σ hσ E hsub hdata
  obtain ⟨Q, horder, hradius, _⟩ := hbox s D hdata
  exact ⟨reclockedUniformBox_reg Q c hσ (clockChangeDomain_afterStateScaling _ D c σ E hsub),
    horder, hradius⟩

end RegularCriticalBranch

#print axioms RegularCriticalBranch.exists_reclockedSmallSlopeInnerBox_reg

end Hilbert16.ScalarSubdivision
