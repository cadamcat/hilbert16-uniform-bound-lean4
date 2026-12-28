import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.BaseCoefficientAnalytic
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.BaseCoefficientMajorant
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ClusterAnalytic
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ClusterCoefficientBound
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.JetCoefficientBound
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.JetTermMajorant
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.MonomialBounds
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.NormalMajorant
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.Numbering
import Hilbert16.MixedLayers.Pending.MixedCoefficientBoxOpen
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.TerminalRecipe
/-! # Actual normal convergence of the comparable charge jets -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def coefficientDetuningRoom {S : MixedSpec} (G : MixedTreeCoefficients S) (c₀ Hb : ℝ) :
    Set (MixedCoefficientPoint S × ℂ × ℂ) :=
  {z | z.1 ∈ coefficientBox4 G ∧ ‖z.2.2 - (c₀ : ℂ) * z.2.1‖ < Hb}

theorem coefficientDetuningRoom_open {S : MixedSpec} (G : MixedTreeCoefficients S) (c₀ Hb : ℝ) :
    IsOpen (coefficientDetuningRoom G c₀ Hb) := by
  unfold coefficientDetuningRoom
  rw [Set.setOf_and]
  exact ((isOpen_mixedCoefficientBox S _ _ _).preimage continuous_fst).inter
    (isOpen_lt (by fun_prop) continuous_const)

/-- Cauchy bounds for the actual base coefficients give a summable majorant for
every differentiated charge series on the smaller coefficient ball. -/
theorem jet_normal_bound_of_ball {S : MixedSpec} {d : ℕ} {K : ScalarKernel d}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (ν Hb D ρ : ℝ) (hD : 0 ≤ D) (hρ : 0 < ρ)
    (hb : ∀ x ∈ coefficientBox4 G, ∀ H : ℂ, ‖H‖ < Hb → ∀ a q : ℕ,
      ‖mixedTreeClusterSum c₀ ν a q x H‖ ≤ D / ρ ^ q)
    (z0 : MixedCoefficientPoint S × ℂ × ℂ) (r : ℝ) (hr : 0 < r)
    (hball : Metric.ball z0 r ⊆ coefficientDetuningRoom G c₀ Hb)
    (Rb : ℝ) (hRb : 1 ≤ Rb) (word : List (Fin d)) :
    ∃ b : ℕ → ℝ, (∀ p, 0 ≤ b p) ∧ Summable b ∧
      ∀ z : (ℂ × ℂ) × MixedCoefficientPoint S,
        (z.2,z.1.1,z.1.2) ∈ Metric.ball z0 (r / 2 ^ word.length) →
        ‖z.1.1‖ ≤ Rb → ‖z.1.2‖ ≤ Rb → ‖z.1.1⁻¹‖ ≤ ρ / 4 → ∀ p,
        ‖chargeTerm (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν z p‖ ≤ b p := by
  classical
  let R0 := mixedComparableComplexRecipe S c₀
  let A := ⌊2 * ν / S.fastLower⌋₊
  let V := ‖(S.stateCenter : ℂ)‖ + 4 * (mixedTreeSize G).inputRadius
  let Bb := baseCoefficientBound (S := S) c₀ ν A D ρ V
  let Pc : ℕ → Prop := fun n => (R0.monomial n).rate 0 + c₀ * (R0.monomial n).rate 1 = ν
  let Λ : ℝ := ∑ j : Fin d, (|(C.layout (Pi.single j 1)).1| + |(C.layout (Pi.single j 1)).2.1| +
    ‖(mixedDirection (C.layout (Pi.single j 1))).2‖)
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg (fun _ _ => by positivity)
  have hΛ : ∀ j : Fin d, |(C.layout (Pi.single j 1)).1| + |(C.layout (Pi.single j 1)).2.1| +
      ‖(mixedDirection (C.layout (Pi.single j 1))).2‖ ≤ Λ :=
    by
      intro j
      dsimp [Λ]
      exact Finset.single_le_sum
        (f := fun i : Fin d => |(C.layout (Pi.single i 1)).1| + |(C.layout (Pi.single i 1)).2.1| +
          ‖(mixedDirection (C.layout (Pi.single i 1))).2‖)
        (fun i _ => by positivity) (Finset.mem_univ j)
  have hV : 0 ≤ V := by dsimp [V]; have := (mixedTreeSize G).input_positive; positivity
  obtain ⟨Kc,hKc,hjet⟩ := jet_coef_bound C R0 (coefficientDetuningRoom G c₀ Hb) {z0} r Λ hr hΛ0 hΛ
    (base_coefficient_slope c₀)
    (fun z hz => by rcases Set.mem_singleton_iff.mp hz with rfl; exact hball) Pc
    (fun n _ => (base_coefficient_analytic G c₀ hc₀ hrates hfast n).mono
      (fun z hz => ⟨hz.1,Set.mem_univ _⟩)) Bb
    (fun n hn z hz => base_coefficient_bound G hc₀.le hrates hfast ν Hb D ρ hb n hn z hz.1 hz.2)
    word.length
  obtain ⟨Wb,hWb,hWsum,hWi⟩ := exists_numbering_majorant (S := S) c₀ ν
    (jetIndexDecay ν A word.length) (jetIndexDecay_nonneg ν A word.length)
    (summable_jetIndexDecay ν A word.length) A
  let M := Kc * max D V * Real.exp ((|ν| + 1) * Rb) * Rb ^ A * max 1 (ρ / 4) ^ word.length
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨fun p => M * Wb (p / 11 ^ word.length), fun p => mul_nonneg hM (hWb _),
    (summable_nat_div Wb hWb hWsum _ (by positivity)).mul_left M, ?_⟩
  intro z hz hL hW hi p
  apply jet_term_bound_by_numbering C c₀ ν word A D ρ V Kc Rb hD hρ hV hKc hRb Wb hWb hWi p z hL hW hi
  intro hp
  exact (hjet word rfl p hp z0 (Set.mem_singleton _)).2 _ hz

theorem dist_clock_swap {S : MixedSpec} (z w : (ℂ × ℂ) × MixedCoefficientPoint S) :
    dist (z.2,z.1.1,z.1.2) (w.2,w.1.1,w.1.2) = dist z w := by
  simp only [Prod.dist_eq]
  exact max_comm _ _

/-- At fixed charge, every actual recipe jet has a summable uniform bound in a
neighborhood of each sufficiently large clock point. -/
theorem exists_jet_normal_bound {S : MixedSpec} {d : ℕ} {K : ScalarKernel d}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ word : List (Fin d), ∀ Hb : ℝ, 1 ≤ Hb →
      ∀ z0 : (ℂ × ℂ) × MixedCoefficientPoint S, z0.2 ∈ coefficientBox4 G →
        ‖z0.1.2 - (c₀ : ℂ) * z0.1.1‖ < Hb → 4 / (τ / Hb) < z0.1.1.re →
        ∃ r : ℝ, 0 < r ∧ ∃ b : ℕ → ℝ, (∀ p, 0 ≤ b p) ∧ Summable b ∧
          ∀ z ∈ Metric.ball z0 r, ∀ p,
            ‖chargeTerm (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν z p‖ ≤ b p := by
  obtain ⟨τ,hτ,hcoef⟩ := exists_cluster_coefficient_bound G hc₀ hrates hfast ν hν
  refine ⟨τ,hτ,fun word Hb hHb z0 hz0 hH hL => ?_⟩
  have hρ : 0 < τ / Hb := div_pos hτ (by linarith)
  obtain ⟨D,hD,hb⟩ := hcoef Hb hHb
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (coefficientDetuningRoom_open G c₀ Hb)
    (z0.2,z0.1.1,z0.1.2) ⟨hz0,hH⟩
  let Rb := ‖z0.1.1‖ + ‖z0.1.2‖ + 1
  have hRb : 1 ≤ Rb := by dsimp [Rb]; linarith [norm_nonneg z0.1.1, norm_nonneg z0.1.2]
  obtain ⟨b,hb0,hbs,hbound⟩ := jet_normal_bound_of_ball G C hc₀ hrates hfast ν Hb D (τ / Hb)
    hD hρ hb (z0.2,z0.1.1,z0.1.2) r hr hball Rb hRb word
  let V : Set ((ℂ × ℂ) × MixedCoefficientPoint S) :=
    {z | ‖z.1.1‖ < Rb ∧ ‖z.1.2‖ < Rb ∧ 4 / (τ / Hb) < z.1.1.re}
  have hVo : IsOpen V := by
    have h1 : IsOpen {z : (ℂ × ℂ) × MixedCoefficientPoint S | ‖z.1.1‖ < Rb} :=
      isOpen_lt (by fun_prop) continuous_const
    have h2 : IsOpen {z : (ℂ × ℂ) × MixedCoefficientPoint S | ‖z.1.2‖ < Rb} :=
      isOpen_lt (by fun_prop) continuous_const
    have h3 : IsOpen {z : (ℂ × ℂ) × MixedCoefficientPoint S | 4 / (τ / Hb) < z.1.1.re} :=
      isOpen_lt continuous_const (by fun_prop)
    exact h1.inter (h2.inter h3)
  have hzV : z0 ∈ V := ⟨by dsimp [Rb]; linarith [norm_nonneg z0.1.2],
    by dsimp [Rb]; linarith [norm_nonneg z0.1.1], hL⟩
  obtain ⟨s,hs,hVs⟩ := Metric.isOpen_iff.mp hVo z0 hzV
  refine ⟨min s (r / 2 ^ word.length), lt_min hs (div_pos hr (by positivity)), b, hb0, hbs, ?_⟩
  intro z hz p
  have hzV' := hVs (Metric.ball_subset_ball (min_le_left _ _) hz)
  have hswap : (z.2,z.1.1,z.1.2) ∈ Metric.ball (z0.2,z0.1.1,z0.1.2) (r / 2 ^ word.length) := by
    rw [Metric.mem_ball, dist_clock_swap]
    exact lt_of_lt_of_le hz (min_le_right _ _)
  apply hbound z hswap hzV'.1.le hzV'.2.1.le _ p
  have hre : 0 < z.1.1.re := (div_pos (by norm_num : (0 : ℝ) < 4) hρ).trans hzV'.2.2
  have hn : 0 < ‖z.1.1‖ := hre.trans_le (Complex.re_le_norm _)
  have h4 : 4 < z.1.1.re * (τ / Hb) := (div_lt_iff₀ hρ).mp hzV'.2.2
  rw [norm_inv, inv_eq_one_div, div_le_iff₀ hn]
  nlinarith [mul_le_mul_of_nonneg_left (Complex.re_le_norm z.1.1) hρ.le]

end Hilbert16.MixedLayers.MixedChargeExpansion
