import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.RegularSubdivision.Box.ReclockedUniformBoxes
import Hilbert16.RegularSubdivision.Box.RetainedOrderAbsoluteBounds
import Hilbert16.ScalarSubdivision.ActualLargeSlopeBoxes
import Hilbert16.ScalarSubdivision.ActualRetainedOrderBoxes
import Hilbert16.ScalarSubdivision.ActualSmallSlopeBoxes
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.ClockChangeAfterScaling
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchInnerField
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.GuardedInnerExtensions
import Hilbert16.ScalarSubdivision.SignedClock
import Hilbert16.ScalarSubdivision.StateScaling
/-! # Actual large and bounded inner boxes in compatible Euler clocks -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

theorem exists_reclockedLargeSlopeInnerBox_reg (C : RegularCriticalBranch P B n θ)
    {K H : ℝ} (hK : 1 ≤ K) (hH : 0 < H) :
    ∃ δ β : ℝ, 0 < δ ∧ 0 < β ∧
      ∀ (s : Space (a + 1) → ℝ)
        (D : StateScalingDomain C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)))
        (c : Space a → ℝ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
        (E : ClockChangeDomain C.positiveCenterPiece c σ) (hsub : D.region ⊆ E.region),
        (∀ x ∈ D.region,
          let q := clockBasePoint P x
          0 < s q ∧ s q ≤ δ ∧ C.radius q ≤ K * s q ∧
            β ≤ |innerScalingSlope s q / C.innerLeading q 1 (s q)| ∧
            |((stateScalingPiece C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)) D).coordinate x).2| < H) →
        ∃ Q : UniformBoxForm
          (clockChangePiece (stateScalingPiece C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)) D)
            c hσ (clockChangeDomain_afterStateScaling _ D c σ E hsub)),
          Q.order = 1 ∧ Q.radius = H := by
  obtain ⟨δ, β, hδ, hβ, hbox⟩ := C.exists_largeSlopeInnerBox hK hH
  refine ⟨δ, β, hδ, hβ, ?_⟩
  intro s D c σ hσ E hsub hdata
  obtain ⟨Q, horder, hradius, _⟩ := hbox s D hdata
  exact ⟨reclockedUniformBox_reg Q c hσ (clockChangeDomain_afterStateScaling _ D c σ E hsub), horder, hradius⟩

/-- A comparable-slope child retains its order and an absolute bound
on its actual larger disk in the new Euler clock. Its old drift is
allowed to be unbounded. Source: 09-subdivision.tex:516–541. -/
theorem exists_reclockedBoundedInnerBox_reg (C : RegularCriticalBranch P B n θ) (hn : 0 < n)
    {K H b : ℝ} (hK : 1 ≤ K) (hH : 0 < H) (hb : 0 ≤ b) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (s : Space (a + 1) → ℝ)
        (D : StateScalingDomain C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)))
        (c : Space a → ℝ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
        (E : ClockChangeDomain C.positiveCenterPiece c σ) (hsub : D.region ⊆ E.region)
        (α Γ : ℝ), 0 < α → 0 ≤ Γ →
        (∀ x ∈ D.region,
          let q := clockBasePoint P x
          0 < s q ∧ s q ≤ δ ∧ C.radius q ≤ K * s q ∧
            (α ≤ |innerScalingSlope s q / C.innerLeading q 1 (s q)| ∧
              |innerScalingSlope s q / C.innerLeading q 1 (s q)| ≤ b) ∧
            |(((P.coordinate x).1 - c (fun j => x (Fin.castAdd 2 j))) / (P.coordinate x).1) *
              innerScalingSlope s q| ≤ Γ ∧
            |((stateScalingPiece C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)) D).coordinate x).2| < H) →
        ∃ Q : UniformBoxForm
          (clockChangePiece (stateScalingPiece C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)) D)
            c hσ (clockChangeDomain_afterStateScaling _ D c σ E hsub)),
          Q.order = n + 1 ∧ Q.radius = H ∧
            ∃ M : ℝ, 0 < M ∧ ∀ x ∈ D.region, ∀ z ∈ Metric.ball (0 : ℂ) (2 * Q.radius),
              ‖Q.extension (fun j => x (Fin.castAdd 2 j))
                ((clockChangePiece (stateScalingPiece C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)) D)
                  c hσ (clockChangeDomain_afterStateScaling _ D c σ E hsub)).coordinate x).1 z‖ ≤ M := by
  obtain ⟨δ, hδ, hbox⟩ := C.exists_retainedOrderInnerBox hn hK hH hb
  refine ⟨δ, hδ, ?_⟩
  intro s D c σ hσ E hsub α Γ hα hΓ hdata
  obtain ⟨Q, horder, hradius, _, hscale⟩ := hbox s D (fun x hx =>
    ⟨(hdata x hx).1, (hdata x hx).2.1, (hdata x hx).2.2.1,
      (hdata x hx).2.2.2.1.2, (hdata x hx).2.2.2.2.2⟩)
  let E' := clockChangeDomain_afterStateScaling _ D c σ E hsub
  have hbound := C.reclocked_retained_inner_absolute_bound_reg s D Q hscale c hσ E' hα hΓ
  have habsolute : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ E'.region,
      ∀ z ∈ Metric.ball (0 : ℂ) (2 * Q.radius),
        ‖(reclockedUniformBox_reg Q c hσ E').extension
          (fun j => x (Fin.castAdd 2 j))
          ((clockChangePiece (stateScalingPiece C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)) D)
            c hσ E').coordinate x).1 z‖ ≤ M := by
    apply hbound
    intro x hx
    refine ⟨(hdata x hx).2.2.2.1.1, ?_⟩
    have hmult := signedClock_multiplier (c (fun j => x (Fin.castAdd 2 j))) hσ
      ((stateScalingPiece C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)) D).coordinate x)
    change |(σ * (signedClock _ σ
      ((stateScalingPiece C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)) D).coordinate x)).1 /
        ((stateScalingPiece C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)) D).coordinate x).1) * _| ≤ Γ
    rw [hmult]
    exact (hdata x hx).2.2.2.2.1
  exact ⟨reclockedUniformBox_reg Q c hσ E', horder, hradius, habsolute⟩

end RegularCriticalBranch

#print axioms RegularCriticalBranch.exists_reclockedLargeSlopeInnerBox_reg
#print axioms RegularCriticalBranch.exists_reclockedBoundedInnerBox_reg

end Hilbert16.ScalarSubdivision
