import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.Pending.PrefixWeightedScaleFree
import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Scale bounds of the bin-weighted prefix values on the prefix domain alone
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/- Proof sketch (combination, no new estimate). Copy the case split of the proved
`additivePrefix_weightedScaleBound` (`Pending/PrefixWeightedScale.lean`) with `x₀` in place of the test
input: ordinary inner clock → `additivePrefix_ordinaryWeightedScaleBound`; primary clock with
`j ≤ min l r` → `additivePrefix_primaryOuterWeightedScaleBound_free` (`Pending/PrefixWeightedScaleFree.lean`;
`0 < j` from `hlead`); the double band → `additivePrefix_doubleWeightedScaleBound` with `hcap` derived
exactly as there (from the formal guard of `propOuter`); the inner band →
`additivePrefix_innerWeightedScaleBound`. All four take `x₀ ∈ additivePrefixDomain`, the ordinary ball and
the scale bounds directly.
Source: `06-additive.tex:1209–1300,1436–1550`; `07-regular.tex:459–477,528–557`. -/
/-- On a weighted band after the outer lead node, the prefix value has independent jets of logarithmic
size affine in a common bound `t` of the retained scales, at every point of the prefix domain whose
ordinary part lies in the prefix ball. Source: `06-additive.tex:1209–1300,1436–1550`;
`07-regular.tex:459–477,528–557`. -/
theorem additivePrefix_weightedScaleBound_free (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hlead : (additiveOuterLeadNode hmodel G).val < j)
    (hweighted : additiveWeightedBand hmodel G j) (N : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ x₀ ∈ additivePrefixDomain hmodel X G sign j,
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l.val →
          |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          logPlusNorm (complexIndependentJet w
            (additivePrefixValue hmodel X G word sign j hj α) x₀) ≤ A + B * t := by
  classical
  cases hc : G.clockExpression 0 with
  | ordinary v₀ =>
      have hjs : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := by
        simpa only [additiveWeightedBand, hc] using hweighted
      exact additivePrefix_ordinaryWeightedScaleBound hmodel X G word hc sign j hj α hjs N
  | primary r₀ =>
      by_cases hjmin : j ≤ min (primaryLead (G.primary r₀)).val
          (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
            F.coefficient (primaryLead (G.primary r₀))))
      · exact additivePrefix_primaryOuterWeightedScaleBound_free hmodel X G word r₀ hc sign j hj α
          (lt_of_le_of_lt (Nat.zero_le _) hlead) hjmin N
      · have hcases : j ≤ min (primaryLead (G.primary r₀)).val
            (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
              F.coefficient (primaryLead (G.primary r₀)))) ∨
            ((primaryLead (G.primary r₀)).val < j ∧
              j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) ∨
            ((primaryLead (G.primary r₀)).val < j ∧
              flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j ∧
              j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r₀)))) := by
          simpa only [additiveWeightedBand, hc] using hweighted
        rcases hcases with hfirst | hdouble | ⟨hjl, hret, hjs⟩
        · exact (hjmin hfirst).elim
        · have hcap : ∀ π ∈ X.prefactors word sign (additiveCharge hmodel G α),
              (X.formal_bound word sign (additiveCharge hmodel G α) π).choose *
                propOuter X G word sign (additiveCharge hmodel G α) ≤ 1 / 8 := by
            intro π hπ
            let G₀ := (X.formal_bound word sign (additiveCharge hmodel G α) π).choose
            have hG₀pos : 0 < G₀ :=
              (X.formal_bound word sign (additiveCharge hmodel G α) π).choose_spec.1
            have hprop_le : propOuter X G word sign (additiveCharge hmodel G α) ≤
                1 / (8 * max 1 G₀) := by
              unfold propOuter
              dsimp only
              refine (min_le_right _ _).trans ?_
              have hmem : 1 / (8 * max 1 G₀) ∈
                  (X.prefactors word sign (additiveCharge hmodel G α)).image
                    (fun π => 1 / (8 * max 1
                      (X.formal_bound word sign (additiveCharge hmodel G α) π).choose)) :=
                Finset.mem_image_of_mem _ hπ
              exact (Finset.fold_min_le _).mpr (Or.inr ⟨_, hmem, le_refl _⟩)
            have hMpos : 0 < max 1 G₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
            have hM : G₀ ≤ max 1 G₀ := le_max_right _ _
            calc
              G₀ * propOuter X G word sign (additiveCharge hmodel G α) ≤
                  G₀ * (1 / (8 * max 1 G₀)) :=
                mul_le_mul_of_nonneg_left hprop_le hG₀pos.le
              _ ≤ 1 / 8 := by
                rw [mul_one_div, div_le_iff₀ (mul_pos (by norm_num) hMpos)]
                linarith
          exact additivePrefix_doubleWeightedScaleBound hmodel X G word r₀ hc sign j hj α
            hdouble.1 hdouble.2 hcap N
        · exact additivePrefix_innerWeightedScaleBound hmodel X G word r₀ hc sign j hj α
            hjl hret hjs N

end Hilbert16.AdditiveA
