import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialDependentVerticalJets
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.LeadingDifference
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.VertCalc
/-! # Vertical jets of a gap between dependent logarithms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.FlagPaths

/-- The gap of two dependent logarithms is an affine exponential row whose
leading coefficient is positive. Its vertical jets are bounded in the
gap's own real scale.
Source: `02-flags.tex:338–387,409–424`. -/
theorem initialDependent_pair_vertical_jets_exists {m k : ℕ} {F : FlagSignature m k}
    (V : FlagSequence F) {d e : Fin m} (strict : d < e)
    (left : d ∉ Set.range F.freeNode) (right : e ∉ Set.range F.freeNode)
    {K M : ℝ} (cap : 0 ≤ K) (backgroundCap : 0 ≤ M) (p N : ℕ) :
    ∃ (C floor : ℝ) (q : ℕ), 0 ≤ C ∧
      ∀ (P : FreePath F) (u : ℝ), P.start < u →
        (∀ l, d < l → floor ≤ P.referenceLog l u) →
        (∀ l s, d < l → l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
        (∀ l, d < l → P.referenceLog l u / 2 ≤ P.rate l u) →
        (∀ l s, d < l → l ≤ s → P.rate s u ≤ P.rate l u) →
        floor ≤ P.referenceLog d u - P.referenceLog e u →
        (∀ l, |P.referenceBackground u l| ≤ M) →
        (∀ l, |deriv (fun w => P.referenceBackground w l) u| ≤ M) →
        ∀ {U : Set ℝ}, IsOpen U → ∀ (L β : Fin m → ℝ → ℂ),
          (∀ l, VSm (L l) U) → (∀ l, VSm (β l) U) →
          (∀ l, d < l → VJ N (K * P.referenceLog l u * plog p (P.referenceLog l u)) (L l) U) →
          (∀ l, d < l → ∀ w ∈ U, (L l w).re ≤ P.referenceLog l u + 1) →
          (∀ l, VJ N M (β l) U) →
          EqOn (L d) (fun w => ∑ l, (F.coefficient d l : ℂ) * Complex.exp (L l w) + β d w) U →
          EqOn (L e) (fun w => ∑ l, (F.coefficient e l : ℂ) * Complex.exp (L l w) + β e w) U →
          VJ N (C * (P.referenceLog d u - P.referenceLog e u) *
            plog q (P.referenceLog d u - P.referenceLog e u)) (fun w => L d w - L e w) U := by
  obtain ⟨lead, before, positive⟩ := exists_leading_difference V left right strict
  have later : d < lead := by
    by_contra! h
    rw [F.triangular d lead h, F.triangular e lead (h.trans strict.le), sub_self] at positive
    exact (lt_irrefl 0) positive
  let c (l : Fin m) := F.coefficient d l - F.coefficient e l
  obtain ⟨C, floor, q, nonnegative, estimate⟩ :=
    initialAffine_vertical_jets_from_later_exists (F := F) d lead later c before positive
      cap (add_nonneg backgroundCap backgroundCap) p N
  refine ⟨C, floor, q, nonnegative, ?_⟩
  intro P u past logs gaps rates ordered gapFloor bgValue bgRate U openU L β
    smooth bgSmooth jets realPart bgJets leftEquation rightEquation
  let βReal (w : ℝ) := P.referenceBackground w d - P.referenceBackground w e
  have realEquation : P.referenceLog d u - P.referenceLog e u =
      affSum c P.referenceLog βReal u := by
    rw [P.dependent_agreement d u past left, P.dependent_agreement e u past right]
    simp only [affSum, c, βReal, sub_mul, Finset.sum_sub_distrib]
    ring
  have valueBound : |βReal u| ≤ M + M :=
    (abs_sub _ _).trans (add_le_add (bgValue d) (bgValue e))
  have bgDiff (l : Fin m) : DifferentiableAt ℝ (fun w => P.referenceBackground w l) u :=
    ((contDiff_pi.mp P.referenceBackground_smooth l).differentiable (by simp)).differentiableAt
  have rateBound : |deriv βReal u| ≤ M + M := by
    change |deriv ((fun w => P.referenceBackground w d) - (fun w => P.referenceBackground w e)) u| ≤ _
    rw [deriv_sub (bgDiff d) (bgDiff e)]
    exact (abs_sub _ _).trans (add_le_add (bgRate d) (bgRate e))
  have verticalEquation : EqOn (fun w => L d w - L e w)
      (fun w => ∑ l, (c l : ℂ) * Complex.exp (L l w) + (β d w - β e w)) U := by
    intro w hw
    dsimp only
    rw [leftEquation hw, rightEquation hw]
    simp only [c, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  exact VJ.congr openU verticalEquation
    (estimate P u βReal realEquation gapFloor logs gaps rates ordered valueBound rateBound openU L
      (fun w => β d w - β e w) smooth ((bgSmooth d).sub (bgSmooth e)) jets realPart
      ((bgJets d).sub openU (bgJets e) (bgSmooth d) (bgSmooth e)))

#print axioms initialDependent_pair_vertical_jets_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
