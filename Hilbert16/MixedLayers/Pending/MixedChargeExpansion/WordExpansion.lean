import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.BaseExpansion
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ChargeJetCalculus
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.FunctionJetBound
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.FunctionJets
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.LowChargeJets
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.TailBallGeometry
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.TailJets
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
/-! # Exponential passage-tail bounds for all derivative words -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A fixed-radius Cauchy estimate transfers the value-tail expansion to every
ambient word without changing its exponential scale. -/
theorem exists_word_expansion {S : MixedSpec} {d : ℕ} {K : ScalarKernel d}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S) (word : List (Fin d))
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (P : MixedComparablePassage G c₀) (N ε : ℝ) (σ : ℕ) (hN : 0 < N) (hε : 0 < ε) :
    ∃ K₁ L₀ δ : ℝ, 0 < δ ∧ ∀ q : (ℂ × ℂ) × MixedCoefficientPoint S,
      q.2 ∈ mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude)
        (5 / 4 * (mixedTreeSize G).inputRadius) (5 / 4 * (mixedTreeSize G).parameterRadius) →
      L₀ ≤ q.1.1.re → ‖q.1.1‖ ≤ q.1.1.re ^ σ →
      ‖q.1.2 - (c₀ : ℂ) * q.1.1‖ ≤ δ * q.1.1.re →
        ‖mixedComplexJet P C word q -
          lowChargeSum (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ N q‖ ≤
            K₁ * Real.exp (-((N - ε) * q.1.1.re)) := by
  obtain ⟨Kb,T,δb,hδb,hbase⟩ := exists_base_expansion G hc₀ hrates hfast P N (ε / 2) (σ + 1) hN (by positivity)
  obtain ⟨τ,hτ,hcharge⟩ := exists_low_charge_word_jets G C hc₀ hrates hfast N
  obtain ⟨r,L₀,δ,hr,hr1,hδ,hL₀,hball⟩ := exists_tail_ball G hc₀ P σ T δb τ hδb hτ
  obtain ⟨A,hA,hCauchy⟩ := exists_functionJet_bound C word
  let B := |Kb| * Real.exp |N - ε / 2|
  let K₁ := A * B / r ^ word.length
  have hB : 0 ≤ B := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hK₁ : 0 ≤ K₁ := div_nonneg (mul_nonneg hA hB) (pow_nonneg hr.le _)
  refine ⟨K₁,L₀,δ,hδ,fun q hq hL hp hH => ?_⟩
  obtain ⟨Hb,hHb,hgeom⟩ := hball q hq hL hp hH
  let U := Metric.ball q r
  have hchargeSub : U ⊆ chargeJetDomain G c₀ Hb τ := fun z hz => (hgeom z hz).2.2.2.2.1
  have hpass : U ⊆ mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius ×ˢ
      mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
        (2 * (mixedTreeSize G).parameterRadius) := by
    intro z hz
    have h := (hgeom z hz).1
    have ha := (mixedTreeSize G).amplitude_positive
    have hi := (mixedTreeSize G).input_positive
    have hp := (mixedTreeSize G).parameter_positive
    exact ⟨h.1,by exact ⟨by linarith [h.2.1],by linarith [h.2.2.1],
      by linarith [h.2.2.2.1],by linarith [h.2.2.2.2]⟩⟩
  have hlow := (hcharge Hb hHb word).1.mono hchargeSub
  have hlowJet : EqOn
      (functionJet C word (lowChargeSum (mixedComparableComplexRecipe S c₀) c₀ N))
      (lowChargeSum (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ N) U :=
    fun z hz => (hcharge Hb hHb word).2 (hchargeSub hz)
  have htail := passageTail_analytic_jet C word P N U Metric.isOpen_ball hpass hlow hlowJet
  let M := B * Real.exp (-((N - ε / 2) * q.1.1.re))
  have hvalue : ∀ z ∈ U, ‖passageTail P N z‖ ≤ M := by
    intro z hz
    obtain ⟨hpass',hT,hp',hH',hjet',hRe⟩ := hgeom z hz
    have hb := hbase z hpass' hT hp' hH'
    change ‖passageTail P N z‖ ≤ Kb * Real.exp (-((N - ε / 2) * z.1.1.re)) at hb
    refine hb.trans ?_
    calc Kb * Real.exp (-((N - ε / 2) * z.1.1.re)) ≤
        |Kb| * Real.exp (-((N - ε / 2) * z.1.1.re)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
      _ ≤ |Kb| * (Real.exp |N - ε / 2| * Real.exp (-((N - ε / 2) * q.1.1.re))) :=
          mul_le_mul_of_nonneg_left (exp_shift_bound _ _ _ hRe) (abs_nonneg _)
      _ = M := by dsimp [M,B]; ring
  have hcenter : q ∈ U := Metric.mem_ball_self hr
  have hw := hCauchy (passageTail P N) q r M hr htail.1 hvalue q
    (Metric.mem_ball_self (div_pos hr (by positivity)))
  rw [htail.2 hcenter] at hw
  refine hw.trans ?_
  calc A * M / r ^ word.length = K₁ * Real.exp (-((N - ε / 2) * q.1.1.re)) := by dsimp [M,K₁]; ring
    _ ≤ K₁ * Real.exp (-((N - ε) * q.1.1.re)) := by
      apply mul_le_mul_of_nonneg_left _ hK₁
      apply Real.exp_le_exp.mpr
      have hre : 0 ≤ q.1.1.re := le_trans (by norm_num : (0 : ℝ) ≤ 1) (hL₀.trans hL)
      nlinarith

end Hilbert16.MixedLayers.MixedChargeExpansion
