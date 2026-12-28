import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.DirectionalCauchy
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.GroupedRemainder
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.RemainderBall
import Hilbert16.MixedLayers.Rooms
/-! # Uniform word-jet bounds for the grouped analytic remainder -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem exists_grouped_remainder_jet_bound {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) (C : MixedCertificate K S)
    (word : List (Fin a)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (N ε : ℝ) (σ : ℕ) (hN : 0 < N) (hε : 0 < ε) :
    ∃ M L₀ δ : ℝ, 0 ≤ M ∧ 0 < δ ∧
      ∀ q : (ℂ × ℂ) × MixedCoefficientPoint S,
        q.2 ∈ mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude)
          (5 / 4 * (mixedTreeSize G).inputRadius) (5 / 4 * (mixedTreeSize G).parameterRadius) →
        L₀ ≤ q.1.1.re → ‖q.1.1‖ ≤ q.1.1.re ^ σ →
        ‖q.1.2 - (c₀ : ℂ) * q.1.1‖ ≤ δ * ‖q.1.1‖ →
        |(q.1.2 - (c₀ : ℂ) * q.1.1).re| ≤ δ * q.1.1.re →
        ‖directionalJet (fun j => mixedDirection (C.layout (Pi.single j 1))) word
            (groupedRemainder S c₀ N) q‖ ≤ M * Real.exp (-((N - ε) * q.1.1.re)) := by
  obtain ⟨M₀, L₀, δ, r, hM₀, hδ, hr, hb⟩ :=
    exists_grouped_remainder_ball_bound G Q hc₀ hrates hfast N ε σ hN hε
  let v := fun j : Fin a => mixedDirection (C.layout (Pi.single j 1))
  let V := 1 + ∑ j : Fin a, ‖v j‖
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hv : ∀ j, ‖v j‖ ≤ V := by
    intro j
    have hh := Finset.single_le_sum (f := fun j : Fin a => ‖v j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    dsimp [V]
    linarith
  let F := (2 * V * (word.length + 1) / r) ^ word.length
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨M₀ * F, L₀, δ, mul_nonneg hM₀ hF, hδ, ?_⟩
  intro q hq hL hσ hH hHre
  obtain ⟨hana, hbound⟩ := hb q hq hL hσ hH hHre
  have hh := directionalJet_bound_at_center hana hr
    (mul_nonneg hM₀ (Real.exp_pos _).le) hV hv hbound word
  exact hh.trans_eq (by dsimp [F]; ring)

end Hilbert16.MixedLayers.MixedSepExpansion
