import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.MixedLayers.Pending.ReciprocalJetDerivative
import Hilbert16.MixedLayers.Pending.SmallPoleRoom
import Hilbert16.MixedLayers.Pending.TaylorCoeffSwap
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallResidueDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators Topology

 /-- Taylor coefficients of the retained regular component equal the separated recipe coefficients. Source: `08-mixed.tex:529–553,707–746`.

On the open pole room near zero rewrite the explicit outer jet using reciprocalProductJet_eq_iteratedDeriv. The joint outer product is analytic at (0,0) since its main differences are nonzero. Use taylorCoeffTwo_swap, pull out the fixed inner coefficient and l factorial, and use eventual equality for iterated derivatives. Constants: l,k,q fixed; no condition k<card-l is needed for this component identity. -/
theorem mixedSmallResidueComponent_taylor {r : ℕ} (cost : MixedCostList r)
    (c₀ ν : ℝ) (B : ℚ) (l k q : ℕ) :
    iteratedDeriv q (mixedSmallResidueComponent cost c₀ ν B l k) 0 / (q.factorial : ℂ) =
      iteratedDeriv k (mixedInnerFactor cost c₀ ν B) 0 / (k.factorial : ℂ) *
        taylorCoeffTwo (mixedOuterFactor cost c₀ ν B)
          ((mixedSlopeGroup cost c₀ ν B).card - 1 - l - k) q / (l.factorial : ℂ) := by
  classical
  let J : Finset (Fin (r + 1)) := Finset.univ \ mixedCollisionCluster cost c₀ ν
  let p := (mixedSlopeGroup cost c₀ ν B).card - 1 - l - k
  let a : ℂ := iteratedDeriv k (mixedInnerFactor cost c₀ ν B) 0 / (k.factorial : ℂ)
  have hjet : ∀ h ∈ mixedSmallPoleRoom cost c₀ ν B,
      mixedSmallOuterJet cost c₀ ν B p h =
        iteratedDeriv p (fun w => mixedOuterFactor cost c₀ ν B (w, h)) 0 /
          (p.factorial : ℂ) := by
    intro h hh
    unfold mixedSmallOuterJet
    rw [reciprocalProductJet_eq_iteratedDeriv]
    congr 2
    funext w
    simp [mixedOuterFactor, mixedCollisionCluster]
    congr 1
    funext j
    ring
    · intro j hj
      exact hh j (Finset.mem_sdiff.mp hj).2
  have hroomNear : ∀ᶠ h in 𝓝 (0 : ℂ), h ∈ mixedSmallPoleRoom cost c₀ ν B := by
    change ∀ᶠ h in 𝓝 (0 : ℂ),
      ∀ j ∉ mixedCollisionCluster cost c₀ ν,
        ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) +
          (((cost j).2 - B : ℚ) : ℂ) * h ≠ 0
    have hall : ∀ᶠ h in 𝓝 (0 : ℂ), ∀ j ∈ J,
        ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) +
          (((cost j).2 - B : ℚ) : ℂ) * h ≠ 0 := by
      rw [Filter.eventually_all_finset J]
      intro j hj
      have hnot : mixedMainCost cost c₀ j ≠ ν := by
        intro hmain
        exact (Finset.mem_sdiff.mp hj).2 (by simp [mixedCollisionCluster, hmain])
      have hzero : ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hnot)
      have hcont : ContinuousAt
          (fun h : ℂ => ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) +
            (((cost j).2 - B : ℚ) : ℂ) * h) 0 := by
        fun_prop
      exact hcont.eventually_ne (by simpa using hzero)
    filter_upwards [hall] with h hh
    intro j hj
    exact hh j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩)
  have hEq : mixedSmallResidueComponent cost c₀ ν B l k =ᶠ[𝓝 (0 : ℂ)]
      (fun h => a *
        (iteratedDeriv p (fun w => mixedOuterFactor cost c₀ ν B (w, h)) 0 /
          (p.factorial : ℂ)) / (l.factorial : ℂ)) := by
    filter_upwards [hroomNear] with h hh
    rw [mixedSmallResidueComponent, hjet h hh]
  have hderiv := Filter.EventuallyEq.iteratedDeriv_eq q hEq
  have hf : AnalyticAt ℂ (mixedOuterFactor cost c₀ ν B) (0, 0) := by
    have hprod : AnalyticAt ℂ
        (fun x : ℂ × ℂ => ∏ j ∈ J,
          (x.1 + ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) +
            (((cost j).2 - B : ℚ) : ℂ) * x.2)⁻¹) (0, 0) := by
      apply J.analyticAt_fun_prod
      intro j hj
      apply AnalyticAt.inv
      · have hfst : AnalyticAt ℂ (fun x : ℂ × ℂ => x.1) (0, 0) := analyticAt_fst
        have hsnd : AnalyticAt ℂ (fun x : ℂ × ℂ => x.2) (0, 0) := analyticAt_snd
        have hA : AnalyticAt ℂ (fun _ : ℂ × ℂ =>
            ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ)) (0, 0) := analyticAt_const
        have hB : AnalyticAt ℂ (fun _ : ℂ × ℂ =>
            (((cost j).2 - B : ℚ) : ℂ)) (0, 0) := analyticAt_const
        exact (hfst.add hA).add (hB.mul hsnd)
      · have hnot : mixedMainCost cost c₀ j ≠ ν := by
          intro hmain
          apply (Finset.mem_sdiff.mp hj).2
          simp [mixedCollisionCluster, hmain]
        simpa using (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hnot))
    change AnalyticAt ℂ
      (fun x : ℂ × ℂ => ∏ j ∈ J,
        (x.1 + ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) +
          (((cost j).2 - B : ℚ) : ℂ) * x.2)⁻¹) (0, 0)
    exact hprod
  have hswap := taylorCoeffTwo_swap (mixedOuterFactor cost c₀ ν B) hf p q
  calc
    _ = iteratedDeriv q
          (fun h => a *
            (iteratedDeriv p (fun w => mixedOuterFactor cost c₀ ν B (w, h)) 0 /
              (p.factorial : ℂ)) / (l.factorial : ℂ)) 0 / (q.factorial : ℂ) := by
          rw [hderiv]
    _ = a *
          (iteratedDeriv q
            (fun h => iteratedDeriv p (fun w => mixedOuterFactor cost c₀ ν B (w, h)) 0 /
              (p.factorial : ℂ)) 0 / (q.factorial : ℂ)) /
          (l.factorial : ℂ) := by
          rw [iteratedDeriv_div_const, iteratedDeriv_const_mul_field,
            iteratedDeriv_div_const]
          ring
    _ = a * taylorCoeffTwo (mixedOuterFactor cost c₀ ν B) p q / (l.factorial : ℂ) := by
          rw [hswap]
    _ = _ := by simp [a, p]

end Hilbert16.MixedLayers
