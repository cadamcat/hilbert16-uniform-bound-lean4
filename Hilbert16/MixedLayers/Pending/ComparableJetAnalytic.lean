import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedExactCosts
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ClusterEstimate
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastAdmissibilityDefs
import Hilbert16.MixedLayers.Pending.ClusterEstimatePieces
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.MixedChartPieces
import Hilbert16.MixedLayers.Pending.RecipeJetCoefficientAnalytic
import Hilbert16.MixedLayers.Pending.RecipeOrdinaryComposition
import Hilbert16.MixedLayers.Pending.RegimeFacts
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Pending.TreeWeightScaleMixedTreeEventCountLeFastDegree
import Hilbert16.MixedLayers.Pending.TreeWeightScaleMixedTreeWeightScale
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.Pending.PrimaryFormalUnit
import Hilbert16.OneRateLayers.Pending.TsumAnalytic
/-!
# Analyticity of the comparable recipe jets
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/- Proof sketch. Mirror `mixedSeparated_recipe_analytic` (its complex step `sep_jet_analytic`): the comparable jet
coefficients are tree sums times cluster coefficients, holomorphic in the coefficient point on the box `4 · mixedTreeSize G`
(radii `G/(64 mixedContourBase)`); the cluster constant of `mixed_contour_cluster` is only existential, so the `G/32` box of
the separated proof does not absorb it: use the decay `G.majorant T / (64 mixedContourBase)^{eventCount}` of the weight bound
on the four-fraction box against the cluster bound, then compose with the bounded arguments at `b` (inside the box by `hC`),
as in the separated analyticity body. -/

/-! ## Coefficient boxes of the input room -/

private lemma cmpBox_open (S : MixedSpec) (rE rv rp : ℝ) :
    IsOpen (mixedCoefficientBox S rE rv rp) := by
  unfold mixedCoefficientBox
  have h1 : IsOpen {x : MixedCoefficientPoint S | ‖x.1‖ < rE} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have h2 : IsOpen {x : MixedCoefficientPoint S | ‖x.2.1‖ < rE} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const
  have h3 : IsOpen {x : MixedCoefficientPoint S | ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < rv} :=
    isOpen_lt (continuous_norm.comp
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub
        (continuous_const : Continuous fun _ : MixedCoefficientPoint S => (S.stateCenter : ℂ))))
      continuous_const
  have h4 : IsOpen {x : MixedCoefficientPoint S |
      ‖x.2.2.2 - complexify S.parameterCenter‖ < rp} :=
    isOpen_lt (continuous_norm.comp
      ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
        (continuous_const : Continuous fun _ : MixedCoefficientPoint S =>
          complexify S.parameterCenter)))
      continuous_const
  convert ((h1.inter h2).inter h3).inter h4 using 1
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
  tauto

private lemma cmpBox_mono {S : MixedSpec} {A I P A' I' P' : ℝ}
    (hA : A ≤ A') (hI : I ≤ I') (hP : P ≤ P') :
    mixedCoefficientBox S A I P ⊆ mixedCoefficientBox S A' I' P' := by
  intro x hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  exact ⟨lt_of_lt_of_le h1 hA, lt_of_lt_of_le h2 hA, lt_of_lt_of_le h3 hI, lt_of_lt_of_le h4 hP⟩

/-- The coefficient box of four input-room fractions of the tree room: the box on which the
tree weights pay their contour base once per event. -/
private def cmpBox4 {S : MixedSpec} (G : MixedTreeCoefficients S) : Set (MixedCoefficientPoint S) :=
  mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude) (4 * (mixedTreeSize G).inputRadius)
    (4 * (mixedTreeSize G).parameterRadius)

/-- The four-fraction box lies in the majorant box of four tree radii. -/
private lemma cmpBox4_subset {S : MixedSpec} (G : MixedTreeCoefficients S) :
    cmpBox4 G ⊆ mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius)
      (4 * G.parameterRadius) := by
  intro x hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hfr := mixedRoomFraction_le (mixedRoomData S)
  have ha := G.amplitude_positive
  have hi := G.input_positive
  have hp := G.parameter_positive
  have ea : (mixedTreeSize G).amplitude = mixedRoomFraction (mixedRoomData S) * G.amplitude := rfl
  have ei : (mixedTreeSize G).inputRadius = mixedRoomFraction (mixedRoomData S) * G.inputRadius := rfl
  have ep : (mixedTreeSize G).parameterRadius =
      mixedRoomFraction (mixedRoomData S) * G.parameterRadius := rfl
  have h4a : 4 * (mixedRoomFraction (mixedRoomData S) * G.amplitude) ≤ 4 * G.amplitude := by
    have h : mixedRoomFraction (mixedRoomData S) * G.amplitude ≤ (1 / 32) * G.amplitude :=
      mul_le_mul_of_nonneg_right hfr ha.le
    linarith
  have h4i : 4 * (mixedRoomFraction (mixedRoomData S) * G.inputRadius) ≤ 4 * G.inputRadius := by
    have h : mixedRoomFraction (mixedRoomData S) * G.inputRadius ≤ (1 / 32) * G.inputRadius :=
      mul_le_mul_of_nonneg_right hfr hi.le
    linarith
  have h4p : 4 * (mixedRoomFraction (mixedRoomData S) * G.parameterRadius) ≤
      4 * G.parameterRadius := by
    have h : mixedRoomFraction (mixedRoomData S) * G.parameterRadius ≤ (1 / 32) * G.parameterRadius :=
      mul_le_mul_of_nonneg_right hfr hp.le
    linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem cmp_norm_complexify {q : ℕ} (v : Space q) : ‖complexify v‖ = ‖v‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm v j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify v))).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm (complexify v) j

/-! ## The weight bound on the four-fraction box -/

/-- On the box of four input-room fractions the tree weight is at most its majorant divided by
`(64 K)` to the event count, with `K` the contour base of the room data: rescaling the fast
coordinates by `64 K` lands in the majorant box and the fast degree is at least the event count. -/
private theorem cmp_weight_bound {S : MixedSpec} (G : MixedTreeCoefficients S)
    (T : OrderedMixedTree S) (x : MixedCoefficientPoint S) (hx : x ∈ cmpBox4 G) :
    ‖T.weight x‖ ≤ G.majorant T / (64 * mixedContourBase (mixedRoomData S)) ^ T.eventCount := by
  have hK1 : 1 ≤ mixedContourBase (mixedRoomData S) := one_le_mixedContourBase _
  have hfr : mixedRoomFraction (mixedRoomData S) * (64 * mixedContourBase (mixedRoomData S)) = 1 := by
    unfold mixedRoomFraction
    have : (0 : ℝ) < mixedContourBase (mixedRoomData S) := by linarith
    field_simp
  set lam : ℝ := 64 * mixedContourBase (mixedRoomData S) with hlam
  have hlampos : 0 < lam := by rw [hlam]; linarith
  set y : MixedCoefficientPoint S := ((lam : ℂ) • x.1, (lam : ℂ) • x.2.1, x.2.2.1, x.2.2.2) with hy
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hybox : y ∈ mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius)
      (4 * G.parameterRadius) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ‖(lam : ℂ) • x.1‖ < 4 * G.amplitude
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlampos]
      have hA : lam * (4 * (mixedTreeSize G).amplitude) = 4 * G.amplitude := by
        show lam * (4 * (mixedRoomFraction (mixedRoomData S) * G.amplitude)) = 4 * G.amplitude
        linear_combination (4 * G.amplitude) * hfr
      have := mul_lt_mul_of_pos_left h1 hlampos
      linarith
    · show ‖(lam : ℂ) • x.2.1‖ < 4 * G.amplitude
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlampos]
      have hA : lam * (4 * (mixedTreeSize G).amplitude) = 4 * G.amplitude := by
        show lam * (4 * (mixedRoomFraction (mixedRoomData S) * G.amplitude)) = 4 * G.amplitude
        linear_combination (4 * G.amplitude) * hfr
      have := mul_lt_mul_of_pos_left h2 hlampos
      linarith
    · show ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < 4 * G.inputRadius
      have : (mixedTreeSize G).inputRadius = mixedRoomFraction (mixedRoomData S) * G.inputRadius := rfl
      have := G.input_positive
      nlinarith
    · show ‖x.2.2.2 - complexify S.parameterCenter‖ < 4 * G.parameterRadius
      have : (mixedTreeSize G).parameterRadius =
          mixedRoomFraction (mixedRoomData S) * G.parameterRadius := rfl
      have := G.parameter_positive
      nlinarith
  have hws : T.weight y = (lam : ℂ) ^ (∑ p, additiveFastDegree (T.index p)) * T.weight x :=
    mixedTree_weight_scale T (lam : ℂ) x
  have hrd : T.eventCount ≤ ∑ p, additiveFastDegree (T.index p) :=
    mixedTree_eventCount_le_fastDegree T
  have hmaj := G.majorizes T y hybox
  have hfac1 : 1 ≤ (1 + 4 / S.fastLower) ^ T.eventCount := one_le_pow₀ (by
    have := S.fastLower_positive
    have : 0 ≤ 4 / S.fastLower := by positivity
    linarith)
  have hwy : ‖T.weight y‖ ≤ G.majorant T := by
    have := mul_le_mul_of_nonneg_left hfac1 (norm_nonneg (T.weight y))
    linarith
  have hpow : lam ^ T.eventCount ≤ lam ^ (∑ p, additiveFastDegree (T.index p)) :=
    pow_le_pow_right₀ (by linarith) hrd
  have hxy : ‖T.weight y‖ = lam ^ (∑ p, additiveFastDegree (T.index p)) * ‖T.weight x‖ := by
    rw [hws, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlampos]
  rw [le_div_iff₀ (by positivity)]
  have := norm_nonneg (T.weight x)
  calc ‖T.weight x‖ * lam ^ T.eventCount
      ≤ ‖T.weight x‖ * lam ^ (∑ p, additiveFastDegree (T.index p)) :=
        mul_le_mul_of_nonneg_left hpow this
    _ = ‖T.weight y‖ := by rw [hxy]; ring
    _ ≤ G.majorant T := hwy

/-! ## Normally convergent series of holomorphic functions -/

/-- A series of holomorphic functions over a countable index, with a summable bound on an open set
of a finite-dimensional complex space, has a holomorphic sum. -/
private theorem cmp_tsum_analytic {ι E : Type*} [Countable ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U)
    {f : ι → E → ℂ} (hf : ∀ i, AnalyticOnNhd ℂ (f i) U) {b : ι → ℝ} (hbs : Summable b)
    (hb : ∀ i, ∀ z ∈ U, ‖f i z‖ ≤ b i) : AnalyticOnNhd ℂ (fun z => ∑' i, f i z) U := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let F : ℕ → E → ℂ := fun n z => if h : ∃ i, e i = n then f h.choose z else 0
  let u : ℕ → ℝ := fun n => if h : ∃ i, e i = n then b h.choose else 0
  have hF : ∀ i, F (e i) = f i := by
    intro i
    funext z
    have h : ∃ j, e j = e i := ⟨i, rfl⟩
    simp only [F, dif_pos h]
    rw [he h.choose_spec]
  have hu : ∀ i, u (e i) = b i := by
    intro i
    have h : ∃ j, e j = e i := ⟨i, rfl⟩
    simp only [u, dif_pos h]
    rw [he h.choose_spec]
  have hz : ∀ n, n ∉ Set.range e → u n = 0 := by
    intro n hn
    have h : ¬ ∃ i, e i = n := fun ⟨i, hi⟩ => hn ⟨i, hi⟩
    simp only [u, dif_neg h]
  have hsum : Summable u := by
    refine (he.summable_iff fun n hn => hz n hn).1 ?_
    simpa [Function.comp_def, hu] using hbs
  have hFan : ∀ n, AnalyticOnNhd ℂ (F n) U := by
    intro n
    by_cases h : ∃ i, e i = n
    · simp only [F, dif_pos h]
      exact hf _
    · simp only [F, dif_neg h]
      exact analyticOnNhd_const
  have hbnd : ∀ n, ∀ z ∈ U, ‖F n z‖ ≤ u n := by
    intro n z hzU
    by_cases h : ∃ i, e i = n
    · obtain ⟨i, rfl⟩ := h
      rw [hF i, hu i]
      exact hb i z hzU
    · simp [F, u, h]
  have han := analyticOnNhd_tsum_of_bound hU hFan hsum hbnd
  have heq : (fun z => ∑' n, F n z) = fun z => ∑' i, f i z := by
    funext z
    have hsupp : Function.support (fun n => F n z) ⊆ Set.range e := by
      intro n hn
      by_contra hcon
      apply hn
      have hnot : ¬ ∃ i, e i = n := fun ⟨i, hi⟩ => hcon ⟨i, hi⟩
      simp only [F, dif_neg hnot]
    have key := he.tsum_eq hsupp
    simp only [hF] at key
    exact key.symm
  rw [← heq]
  exact han

/-! ## The tree sums of the cluster coefficients -/

/-- The weight-times-cluster product of one tree is bounded by the tree majorant divided by the
event factorial, times a fixed factor. -/
private theorem cmp_clusterProduct {S : MixedSpec} (G : MixedTreeCoefficients S)
    (T : OrderedMixedTree S) {c₀ ν : ℝ} (q : ℕ) {K₁ ρ₀ : ℝ} (hK₁ : 0 ≤ K₁) (hρ₀ : 0 < ρ₀)
    (x : MixedCoefficientPoint S) (hx : x ∈ cmpBox4 G) (H : ℂ)
    (hH : ‖mixedClusterCoefficient T.cost c₀ ν q H‖ ≤
      K₁ * (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) /
        (T.eventCount.factorial : ℝ)) / ρ₀ ^ q) :
    ‖T.weight x * mixedClusterCoefficient T.cost c₀ ν q H‖ ≤
      K₁ * mixedContourBase (mixedRoomData S) / ρ₀ ^ q *
        (G.majorant T / (T.eventCount.factorial : ℝ)) := by
  have hw := cmp_weight_bound G T x hx
  have hK1 : 1 ≤ mixedContourBase (mixedRoomData S) := one_le_mixedContourBase _
  have hfac : (0 : ℝ) < T.eventCount.factorial := by exact_mod_cast Nat.factorial_pos _
  have hmaj := G.majorant_nonnegative T
  rw [norm_mul]
  set K := mixedContourBase (mixedRoomData S) with hK
  calc ‖T.weight x‖ * ‖mixedClusterCoefficient T.cost c₀ ν q H‖
      ≤ (G.majorant T / (64 * K) ^ T.eventCount) *
          (K₁ * (K ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) / ρ₀ ^ q) :=
        mul_le_mul hw hH (norm_nonneg _) (by positivity)
    _ = K₁ * K / ρ₀ ^ q * (G.majorant T / (T.eventCount.factorial : ℝ)) *
          (K / (64 * K)) ^ T.eventCount := by
        rw [div_pow]
        field_simp
        ring
    _ ≤ K₁ * K / ρ₀ ^ q * (G.majorant T / (T.eventCount.factorial : ℝ)) := by
        have hle : (K / (64 * K)) ^ T.eventCount ≤ 1 :=
          pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; linarith)
        have hnn : 0 ≤ K₁ * K / ρ₀ ^ q * (G.majorant T / (T.eventCount.factorial : ℝ)) := by
          positivity
        nlinarith

/-- Analyticity of the tree sum defining a comparable cluster coefficient, on the four-fraction
coefficient box and in every value of the complex detuning: for each point of the box the contour
base gives a detuning ball around zero containing that value, and the tree majorant sums there. -/
private theorem cmp_cluster_analytic {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (G : MixedTreeCoefficients S) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (ν : ℝ) (hν : 0 ≤ ν) (a q : ℕ) :
    AnalyticOnNhd ℂ (fun z : MixedCoefficientPoint S × ℂ =>
      mixedTreeClusterSum c₀ ν a q z.1 z.2) (cmpBox4 G ×ˢ univ) := by
  classical
  intro z₀ hz₀
  obtain ⟨hz₀box, -⟩ := hz₀
  set Hb : ℝ := ‖z₀.2‖ + 1 with hHb
  have hHbpos : 0 < Hb := by rw [hHb]; positivity
  have hz₀ball : z₀.2 ∈ Metric.ball (0 : ℂ) Hb := by
    rw [mem_ball_zero_iff, hHb]; linarith
  obtain ⟨-, hcl, -⟩ := mixedContourBase_spec (mixedRoomData S) S rfl c₀ hc₀ hrates hfast
  obtain ⟨ρ, K₁, hρ, hK₁, hT⟩ := hcl ν hν Hb hHbpos
  set K := mixedContourBase (mixedRoomData S) with hK
  have hK0 : (0 : ℝ) ≤ K := by rw [hK]; linarith [one_le_mixedContourBase (mixedRoomData S)]
  set U : Set (MixedCoefficientPoint S × ℂ) := cmpBox4 G ×ˢ Metric.ball (0 : ℂ) Hb with hUdef
  have hU : IsOpen U := (cmpBox_open S _ _ _).prod Metric.isOpen_ball
  have hz₀U : z₀ ∈ U := ⟨hz₀box, hz₀ball⟩
  have hmain : AnalyticOnNhd ℂ (fun z : MixedCoefficientPoint S × ℂ =>
      ∑' T : OrderedMixedTree S,
        (if ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a + 1 then
          T.weight z.1 * mixedClusterCoefficient T.cost c₀ ν q z.2 else 0)) U := by
    refine cmp_tsum_analytic (b := fun T : OrderedMixedTree S =>
      K₁ * K / ρ ^ q * (G.majorant T / (T.eventCount.factorial : ℝ))) hU ?_ ?_ ?_
    · intro T
      by_cases hc : ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a + 1
      · simp only [if_pos hc]
        have hw : AnalyticOnNhd ℂ (fun z : MixedCoefficientPoint S × ℂ => T.weight z.1) U :=
          (G.analytic T).comp analyticOnNhd_fst (fun z hz => cmpBox4_subset G hz.1)
        have hcf : AnalyticOnNhd ℂ
            (fun z : MixedCoefficientPoint S × ℂ => mixedClusterCoefficient T.cost c₀ ν q z.2) U :=
          (hT T hc.1 q).1.comp analyticOnNhd_snd (fun z hz => hz.2)
        exact hw.mul hcf
      · simp only [if_neg hc]
        exact analyticOnNhd_const
    · exact G.summable.mul_left _
    · intro T z hz
      by_cases hc : ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a + 1
      · simp only [if_pos hc]
        exact cmp_clusterProduct G T q hK₁ hρ z.1 hz.1 z.2 ((hT T hc.1 q).2 z.2 hz.2)
      · simp only [if_neg hc, norm_zero]
        exact mul_nonneg (div_nonneg (mul_nonneg hK₁ hK0) (pow_nonneg hρ.le q))
          (div_nonneg (G.majorant_nonnegative T) (by exact_mod_cast (Nat.factorial_pos _).le))
  have hfun : (fun z : MixedCoefficientPoint S × ℂ =>
      ∑' T : OrderedMixedTree S,
        (if ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a + 1 then
          T.weight z.1 * mixedClusterCoefficient T.cost c₀ ν q z.2 else 0)) =
      fun z : MixedCoefficientPoint S × ℂ => mixedTreeClusterSum c₀ ν a q z.1 z.2 := by
    funext z
    simp only [mixedTreeClusterSum]
  rw [hfun] at hmain
  exact hmain z₀ hz₀U

/-! ## The joint coefficient function of a recipe -/

/-- The state coordinate of a coefficient point. -/
private def cmpStateProj (S : MixedSpec) : MixedCoefficientPoint S →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
    ((ContinuousLinearMap.snd ℂ (ComplexSpace S.right.count)
        (ℂ × ComplexSpace S.ordinaryDimension)).comp
      (ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count)
        (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension))))

private lemma cmpStateProj_apply (S : MixedSpec) (x : MixedCoefficientPoint S) :
    cmpStateProj S x = x.2.2.1 := by
  rcases x with ⟨_e, _d, _z, _η⟩
  simp [cmpStateProj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']

/-- The state coordinate of a coefficient point and the two clock remainders. -/
private def cmpStateCLM (S : MixedSpec) : MixedCoefficientPoint S × ℂ × ℂ →L[ℂ] ℂ :=
  (cmpStateProj S).comp (ContinuousLinearMap.fst ℂ (MixedCoefficientPoint S) (ℂ × ℂ))

private lemma cmpStateCLM_apply (S : MixedSpec) (z : MixedCoefficientPoint S × ℂ × ℂ) :
    cmpStateCLM S z = z.1.2.2.1 := by
  rcases z with ⟨x, _oL, _oW⟩
  simp [cmpStateCLM, cmpStateProj_apply, ContinuousLinearMap.comp_apply]

/-- Complexification of a real coordinate space. -/
private def cmpComplexify (d : ℕ) : Space d →L[ℝ] ComplexSpace d :=
  ContinuousLinearMap.pi fun i =>
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj i)

/-- The coefficient point of a mixed layout argument, as a real-linear map. -/
private def cmpKernelPointMap (S : MixedSpec) :
    MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ]
      MixedCoefficientPoint S := by
  let E := Space S.left.count
  let H := Space S.right.count
  let P := Space S.ordinaryDimension
  let Tail := E × H × ℝ × P
  let TailH := H × ℝ × P
  let TailP := ℝ × P
  let tailClock : MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ]
      (ℝ × Tail) := ContinuousLinearMap.snd ℝ ℝ (ℝ × Tail)
  let tail : MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] Tail :=
    (ContinuousLinearMap.snd ℝ ℝ Tail).comp tailClock
  let left : _ →L[ℝ] E := (ContinuousLinearMap.fst ℝ E (H × ℝ × P)).comp tail
  let tailH : _ →L[ℝ] TailH := (ContinuousLinearMap.snd ℝ E TailH).comp tail
  let right : _ →L[ℝ] H := (ContinuousLinearMap.fst ℝ H TailP).comp tailH
  let tailP : _ →L[ℝ] TailP := (ContinuousLinearMap.snd ℝ H TailP).comp tailH
  let state : _ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ P).comp tailP
  let parameters : _ →L[ℝ] P := (ContinuousLinearMap.snd ℝ ℝ P).comp tailP
  exact ContinuousLinearMap.prod (cmpComplexify S.left.count |>.comp left)
    (ContinuousLinearMap.prod (cmpComplexify S.right.count |>.comp right)
      (ContinuousLinearMap.prod (Complex.ofRealCLM.comp state)
        (cmpComplexify S.ordinaryDimension |>.comp parameters)))

private theorem cmpKernelPointMap_apply {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) :
    cmpKernelPointMap S (C.layout x) = mixedKernelPoint C x := by
  rcases h : C.layout x with ⟨L, W, e, d, z, η⟩
  simp [cmpKernelPointMap, cmpComplexify, mixedKernelPoint,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, h]
  exact ⟨rfl, ⟨rfl, rfl⟩⟩

private def cmpKernelPointCLM {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) : Space a →L[ℝ] MixedCoefficientPoint S :=
  (cmpKernelPointMap S).comp C.layout.toContinuousLinearMap

private theorem cmpKernelPointCLM_apply {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) :
    cmpKernelPointCLM C x = mixedKernelPoint C x := by
  simp [cmpKernelPointCLM, cmpKernelPointMap_apply]

/-- The detuning `o_W - c₀ o_L` of a coefficient point and the two clock remainders. -/
private def cmpDetuneCLM (S : MixedSpec) (c₀ : ℝ) :
    MixedCoefficientPoint S × ℂ × ℂ →L[ℂ] MixedCoefficientPoint S × ℂ :=
  (ContinuousLinearMap.fst ℂ (MixedCoefficientPoint S) (ℂ × ℂ)).prod
    (((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
        (ContinuousLinearMap.snd ℂ (MixedCoefficientPoint S) (ℂ × ℂ))) -
      (c₀ : ℂ) • ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
        (ContinuousLinearMap.snd ℂ (MixedCoefficientPoint S) (ℂ × ℂ))))

private lemma cmpDetuneCLM_apply (S : MixedSpec) (c₀ : ℝ)
    (z : MixedCoefficientPoint S × ℂ × ℂ) :
    cmpDetuneCLM S c₀ z = (z.1, z.2.2 - (c₀ : ℂ) * z.2.1) := by
  rcases z with ⟨_x, _oL, _oW⟩
  simp [cmpDetuneCLM, ContinuousLinearMap.prod_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]

/-- The kernel point, the two clock remainders, as a real-linear map. -/
private def cmpJointPointCLM {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) : Space a × ℝ × ℝ →L[ℝ] MixedCoefficientPoint S × ℂ × ℂ :=
  ((cmpKernelPointCLM C).comp (ContinuousLinearMap.fst ℝ (Space a) (ℝ × ℝ))).prod
    ((Complex.ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ (Space a) (ℝ × ℝ)))).prod
      (Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ (Space a) (ℝ × ℝ)))))

private lemma cmpJointPointCLM_apply {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a × ℝ × ℝ) :
    cmpJointPointCLM C x = (mixedKernelPoint C x.1, (x.2.1 : ℂ), (x.2.2 : ℂ)) := by
  rcases x with ⟨xb, oL, oW⟩
  simp [cmpJointPointCLM, cmpKernelPointCLM_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply]

/-! ## Derivative slices of a holomorphic function of three variables -/

/-- The derivative of a holomorphic function in a fixed direction of the coefficient point is
holomorphic. -/
private theorem cmp_fderiv_dir_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {F : E → ℂ} (hF : AnalyticOnNhd ℂ F U) (d : E) :
    AnalyticOnNhd ℂ (fun u => fderiv ℂ F u d) U := by
  have hap : AnalyticOnNhd ℂ (ContinuousLinearMap.apply ℂ ℂ d) Set.univ :=
    (ContinuousLinearMap.apply ℂ ℂ d).analyticOnNhd _
  exact hap.comp hF.fderiv (fun _ _ => Set.mem_univ _)

/-- The coefficient-point derivative of the slice at fixed values of the two clock remainders. -/
private lemma cmp_fderiv_slice_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × ℂ × ℂ → ℂ} {z : E × ℂ × ℂ} (hF : DifferentiableAt ℂ F z) (e : E) :
    fderiv ℂ (fun y : E => F (y, z.2.1, z.2.2)) z.1 e = fderiv ℂ F z (e, 0, 0) := by
  have hι : HasFDerivAt (fun y : E => (y, z.2.1, z.2.2))
      (ContinuousLinearMap.inl ℂ E (ℂ × ℂ)) z.1 :=
    hasFDerivAt_prodMk_left z.1 (z.2.1, z.2.2)
  have hd : fderiv ℂ (fun y : E => F (y, z.2.1, z.2.2)) z.1 =
      (fderiv ℂ F z).comp (ContinuousLinearMap.inl ℂ E (ℂ × ℂ)) := by
    simpa only [Function.comp_def, hι.fderiv] using
      fderiv_comp (f := fun y : E => (y, z.2.1, z.2.2)) (x := z.1) (g := F)
        hF hι.differentiableAt
  rw [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  rfl

/-- The clock derivative of the slice at fixed coefficient point and second clock remainder. -/
private lemma cmp_deriv_slice_snd_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × ℂ × ℂ → ℂ} {z : E × ℂ × ℂ} (hF : DifferentiableAt ℂ F z) :
    deriv (fun s : ℂ => F (z.1, s, z.2.2)) z.2.1 = fderiv ℂ F z (0, 1, 0) := by
  have hι : HasFDerivAt (fun s : ℂ => ((z.1, (s, z.2.2)) : E × ℂ × ℂ))
      ((ContinuousLinearMap.inr ℂ E (ℂ × ℂ)).comp (ContinuousLinearMap.inl ℂ ℂ ℂ)) z.2.1 :=
    (hasFDerivAt_prodMk_right z.1 (z.2.1, z.2.2)).comp
      (f := fun s : ℂ => ((s, z.2.2) : ℂ × ℂ)) (x := z.2.1)
      (hasFDerivAt_prodMk_left z.2.1 z.2.2)
  have hd : fderiv ℂ (fun s : ℂ => F (z.1, s, z.2.2)) z.2.1 =
      (fderiv ℂ F z).comp
        ((ContinuousLinearMap.inr ℂ E (ℂ × ℂ)).comp (ContinuousLinearMap.inl ℂ ℂ ℂ)) := by
    simpa only [Function.comp_def, hι.fderiv] using
      fderiv_comp (f := fun s : ℂ => ((z.1, (s, z.2.2)) : E × ℂ × ℂ)) (x := z.2.1) (g := F)
        hF hι.differentiableAt
  rw [← fderiv_apply_one_eq_deriv, hd, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply]

/-- The second clock derivative of the slice at fixed coefficient point and first clock remainder. -/
private lemma cmp_deriv_slice_snd_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × ℂ × ℂ → ℂ} {z : E × ℂ × ℂ} (hF : DifferentiableAt ℂ F z) :
    deriv (fun s : ℂ => F (z.1, z.2.1, s)) z.2.2 = fderiv ℂ F z (0, 0, 1) := by
  have hι : HasFDerivAt (fun s : ℂ => ((z.1, (z.2.1, s)) : E × ℂ × ℂ))
      ((ContinuousLinearMap.inr ℂ E (ℂ × ℂ)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ)) z.2.2 :=
    (hasFDerivAt_prodMk_right z.1 (z.2.1, z.2.2)).comp
      (f := fun s : ℂ => ((z.2.1, s) : ℂ × ℂ)) (x := z.2.2)
      (hasFDerivAt_prodMk_right z.2.1 z.2.2)
  have hd : fderiv ℂ (fun s : ℂ => F (z.1, z.2.1, s)) z.2.2 =
      (fderiv ℂ F z).comp
        ((ContinuousLinearMap.inr ℂ E (ℂ × ℂ)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ)) := by
    simpa only [Function.comp_def, hι.fderiv] using
      fderiv_comp (f := fun s : ℂ => ((z.1, (z.2.1, s)) : E × ℂ × ℂ)) (x := z.2.2) (g := F)
        hF hι.differentiableAt
  rw [← fderiv_apply_one_eq_deriv, hd, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.inr_apply]

/-- One derivative step of a jet, written on the joint coefficient function. -/
private lemma cmp_deriv_coeff {S : MixedSpec} (d : (ℂ × ℂ) × MixedCoefficientPoint S)
    (vL vW : ℝ) (R : MixedComplexRecipe S) (p : ℕ) (x : MixedCoefficientPoint S) (oL oW : ℂ) :
    (MixedComplexRecipe.derivative d vL vW R).coefficient p x oL oW =
      if p % 11 = 0 then
        fderiv ℂ (fun y => R.coefficient (p / 11) y oL oW) x d.2 +
          d.1.1 * deriv (fun s => R.coefficient (p / 11) x s oW) oL +
          d.1.2 * deriv (fun s => R.coefficient (p / 11) x oL s) oW
      else
        mixedMonomialFactor (R.monomial (p / 11)) vL vW (p % 11) *
          R.coefficient (p / 11) x oL oW :=
  rfl

/-! ## Analyticity of the jet coefficients -/

/-- The coefficient functions of a complex recipe are analytic in the coefficient point and in both
clock remainders on the four-fraction box. -/
private theorem cmp_base_coefficient_analytic {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (G : MixedTreeCoefficients S) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) :
    ∀ p, AnalyticOnNhd ℂ
      (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
        (mixedComparableComplexRecipe S c₀).coefficient p z.1 z.2.1 z.2.2)
      (cmpBox4 G ×ˢ univ) := by
  classical
  intro p
  by_cases h : ∃ i, mixedComparableNumbering S c₀ i = p
  · match hidx : h.choose with
    | none =>
      have hfun : (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
          (mixedComparableComplexRecipe S c₀).coefficient p z.1 z.2.1 z.2.2) =
          fun z => z.1.2.2.1 := by
        funext z
        simp [mixedComparableComplexRecipe, dif_pos h, hidx]
      rw [hfun]
      have : AnalyticOnNhd ℂ (fun z : MixedCoefficientPoint S × ℂ × ℂ => z.1.2.2.1)
          (cmpBox4 G ×ˢ univ) := by
        refine (cmpStateCLM S).analyticOnNhd _ |>.congr (cmpBox_open S _ _ _ |>.prod isOpen_univ) ?_
        intro z _
        rw [cmpStateCLM_apply]
      exact this
    | some ⟨ν, a, q⟩ =>
      have hfun : (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
          (mixedComparableComplexRecipe S c₀).coefficient p z.1 z.2.1 z.2.2) =
          fun z => mixedTreeClusterSum c₀ (ν : ℝ) a q z.1 (z.2.2 - (c₀ : ℂ) * z.2.1) := by
        funext z
        simp [mixedComparableComplexRecipe, dif_pos h, hidx]
      rw [hfun]
      have hν0 : 0 ≤ (ν : ℝ) := by
        obtain ⟨T, hT⟩ := ν.property
        exact mixedMainCharge_nonneg hrates hc₀.le T hT
      have hcl := cmp_cluster_analytic G c₀ hc₀ hrates hfast (ν : ℝ) hν0 a q
      have hdet : AnalyticOnNhd ℂ
          (fun z : MixedCoefficientPoint S × ℂ × ℂ => (z.1, z.2.2 - (c₀ : ℂ) * z.2.1))
          (cmpBox4 G ×ˢ univ) := by
        refine (cmpDetuneCLM S c₀).analyticOnNhd _ |>.congr
          (cmpBox_open S _ _ _ |>.prod isOpen_univ) ?_
        intro z _
        rw [cmpDetuneCLM_apply]
      have hcomp := hcl.comp hdet (fun z hz => ⟨hz.1, Set.mem_univ _⟩)
      simpa only [Function.comp_def] using hcomp
  · have hfun : (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
        (mixedComparableComplexRecipe S c₀).coefficient p z.1 z.2.1 z.2.2) = fun _ => 0 := by
      funext z
      simp [mixedComparableComplexRecipe, h]
    rw [hfun]
    exact analyticOnNhd_const

/-- One derivative step preserves analyticity of the coefficient functions on the four-fraction
box: the three partial derivatives of a holomorphic function of the coefficient point and the two
clock remainders are holomorphic. -/
private theorem cmp_derivative_analytic {S : MixedSpec} (G : MixedTreeCoefficients S)
    (d : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ) (R : MixedComplexRecipe S)
    (hR : ∀ p, AnalyticOnNhd ℂ
      (fun z : MixedCoefficientPoint S × ℂ × ℂ => R.coefficient p z.1 z.2.1 z.2.2)
      (cmpBox4 G ×ˢ univ)) :
    ∀ p, AnalyticOnNhd ℂ
      (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
        (MixedComplexRecipe.derivative d vL vW R).coefficient p z.1 z.2.1 z.2.2)
      (cmpBox4 G ×ˢ univ) := by
  intro p
  set U : Set (MixedCoefficientPoint S × ℂ × ℂ) := cmpBox4 G ×ˢ univ with hUdef
  have hU : IsOpen U := (cmpBox_open S _ _ _).prod isOpen_univ
  by_cases hp : p % 11 = 0
  · have hcoef : AnalyticOnNhd ℂ
        (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
          fderiv ℂ (fun y => R.coefficient (p / 11) y z.2.1 z.2.2) z.1 d.2 +
            d.1.1 * deriv (fun s => R.coefficient (p / 11) z.1 s z.2.2) z.2.1 +
            d.1.2 * deriv (fun s => R.coefficient (p / 11) z.1 z.2.1 s) z.2.2) U := by
      have h1 : AnalyticOnNhd ℂ
          (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
            fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
              R.coefficient (p / 11) w.1 w.2.1 w.2.2) z (d.2, 0, 0)) U :=
        cmp_fderiv_dir_analytic (hR (p / 11)) (d.2, 0, 0)
      have h2 : AnalyticOnNhd ℂ
          (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
            fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
              R.coefficient (p / 11) w.1 w.2.1 w.2.2) z (0, 1, 0)) U :=
        cmp_fderiv_dir_analytic (hR (p / 11)) (0, 1, 0)
      have h3 : AnalyticOnNhd ℂ
          (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
            fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
              R.coefficient (p / 11) w.1 w.2.1 w.2.2) z (0, 0, 1)) U :=
        cmp_fderiv_dir_analytic (hR (p / 11)) (0, 0, 1)
      have hsum : AnalyticOnNhd ℂ
          (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
            fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
                R.coefficient (p / 11) w.1 w.2.1 w.2.2) z (d.2, 0, 0) +
              d.1.1 * fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
                R.coefficient (p / 11) w.1 w.2.1 w.2.2) z (0, 1, 0) +
              d.1.2 * fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
                R.coefficient (p / 11) w.1 w.2.1 w.2.2) z (0, 0, 1)) U :=
        (h1.add ((analyticOnNhd_const (v := d.1.1)).mul h2)).add
          ((analyticOnNhd_const (v := d.1.2)).mul h3)
      refine hsum.congr hU ?_
      intro z hz
      have hzG : DifferentiableAt ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
          R.coefficient (p / 11) w.1 w.2.1 w.2.2) z := (hR (p / 11) z hz).differentiableAt
      have e1 : fderiv ℂ (fun y : MixedCoefficientPoint S =>
            R.coefficient (p / 11) y z.2.1 z.2.2) z.1 d.2 =
          fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
            R.coefficient (p / 11) w.1 w.2.1 w.2.2) z (d.2, 0, 0) :=
        cmp_fderiv_slice_fst hzG d.2
      have e2 : deriv (fun s : ℂ => R.coefficient (p / 11) z.1 s z.2.2) z.2.1 =
          fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
            R.coefficient (p / 11) w.1 w.2.1 w.2.2) z (0, 1, 0) :=
        cmp_deriv_slice_snd_fst hzG
      have e3 : deriv (fun s : ℂ => R.coefficient (p / 11) z.1 z.2.1 s) z.2.2 =
          fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
            R.coefficient (p / 11) w.1 w.2.1 w.2.2) z (0, 0, 1) :=
        cmp_deriv_slice_snd_snd hzG
      simp only []
      rw [e1, e2, e3]
    refine hcoef.congr hU ?_
    intro z _
    simp only []
    rw [cmp_deriv_coeff, if_pos hp]
  · have hcoef : AnalyticOnNhd ℂ
        (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
          mixedMonomialFactor (R.monomial (p / 11)) vL vW (p % 11) *
            R.coefficient (p / 11) z.1 z.2.1 z.2.2) U :=
      (analyticOnNhd_const (v := mixedMonomialFactor (R.monomial (p / 11)) vL vW (p % 11))).mul
        (hR (p / 11))
    refine hcoef.congr hU ?_
    intro z _
    simp only []
    rw [cmp_deriv_coeff, if_neg hp]

/-- The coefficients of the comparable jet are analytic in the coefficient point and in both clock
remainders on the four-fraction box. -/
private theorem cmp_jet_coefficient_analytic {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (word : List (Fin a)) :
    ∀ p, AnalyticOnNhd ℂ
      (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
        (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient
          p z.1 z.2.1 z.2.2)
      (cmpBox4 G ×ˢ univ) := by
  induction word with
  | nil => exact cmp_base_coefficient_analytic G c₀ hc₀ hrates hfast
  | cons j rest ih =>
      exact cmp_derivative_analytic G _ _ _ _ ih

/-! ## The bounded arguments at the limiting ordinary point -/

/-- The input room places the limiting bounded arguments in the four-fraction coefficient box. -/
private theorem cmp_bounded_mem {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C)
    (A : PrimitiveFlagMap (.mixed S C) D) :
    mixedKernelPoint C (A.boundedArguments b) ∈ cmpBox4 G := by
  obtain ⟨h1, h2, h3⟩ := hC
  have ha4 : C.amplitude ≤ 4 * (mixedTreeSize G).amplitude := by
    have := (mixedTreeSize G).amplitude_positive; linarith
  have hi4 : C.inputRadius ≤ 4 * (mixedTreeSize G).inputRadius := by
    have := (mixedTreeSize G).input_positive; linarith
  have hp4 : C.parameterSlack ≤ 4 * (mixedTreeSize G).parameterRadius := by
    have := (mixedTreeSize G).parameter_positive; linarith
  let x : Space (n + k) := Fin.append b (fun j => D.reference 0 (Fin.natAdd n j))
  have hOrd : (fun j : Fin n => x (Fin.castAdd k j)) = b := by
    funext j
    simp [x]
  have hx : x ∈ D.domain := by
    refine ⟨?_, ?_⟩
    · rw [hOrd]
      exact D.ordinary_contains
    · change (fun j => Fin.append b (fun l => D.reference 0 (Fin.natAdd n l))
        (Fin.natAdd n j)) ∈ D.freeDomain
      simpa only [Fin.append_right] using D.reference_free 0
  have harg : A.arguments x ∈ K.domain := A.admitted x hx
  have hadm := (C.admitted (A.arguments x)).mp harg
  have hadm' : 0 < (C.layout (A.arguments x)).1 ∧ 0 < (C.layout (A.arguments x)).2.1 ∧
      (S.damped = false → (C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1 < C.maxSlope) ∧
      (∀ j, 0 < S.left.rate ((C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1) j) ∧
      (∀ j, 0 < S.right.rate ((C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1) j) ∧
      (∀ j ∈ S.left.fast, S.fastLower / 2 <
        S.left.rate ((C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1) j) ∧
      (∀ j ∈ S.right.fast, S.fastLower / 2 <
        S.right.rate ((C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1) j) ∧
      ‖(C.layout (A.arguments x)).2.2.1‖ < C.amplitude ∧
      ‖(C.layout (A.arguments x)).2.2.2.1‖ < C.amplitude ∧
      |(C.layout (A.arguments x)).2.2.2.2.1 - S.stateCenter| < C.inputRadius ∧
      ‖(C.layout (A.arguments x)).2.2.2.2.2 - S.parameterCenter‖ < C.parameterSlack := hadm
  rcases hlay : C.layout (A.arguments x) with ⟨L, W, e, d, z, η⟩
  rw [hlay] at hadm'
  simp only at hadm'
  obtain ⟨_, _, _, _, _, _, _, he, hd, hz, hη⟩ := hadm'
  have hid : PrimitiveCertificate.withoutClocks (.mixed S C) (A.arguments x) =
      A.boundedArguments b := by
    simpa only [hOrd] using A.bounded_identity x hx
  have hwithout (y : Space a) :
      C.layout (PrimitiveCertificate.withoutClocks (.mixed S C) y) =
        (0, 0, (C.layout y).2.2.1, (C.layout y).2.2.2.1,
          (C.layout y).2.2.2.2.1, (C.layout y).2.2.2.2.2) := by
    dsimp [PrimitiveCertificate.withoutClocks]
    exact C.layout.apply_symm_apply _
  have hbl : C.layout (A.boundedArguments b) = (0, 0, e, d, z, η) := by
    rw [← hid]
    simpa only [hlay] using hwithout (A.arguments x)
  have hpt : mixedKernelPoint C (A.boundedArguments b) =
      (complexify e, complexify d, (z : ℂ), complexify η) := by
    simp [mixedKernelPoint, hbl]
  change mixedKernelPoint C (A.boundedArguments b) ∈ cmpBox4 G
  rw [hpt]
  simp only [cmpBox4, mixedCoefficientBox, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      ‖complexify e‖ = ‖e‖ := cmp_norm_complexify e
      _ < C.amplitude := he
      _ ≤ 4 * (mixedTreeSize G).amplitude := ha4
  · calc
      ‖complexify d‖ = ‖d‖ := cmp_norm_complexify d
      _ < C.amplitude := hd
      _ ≤ 4 * (mixedTreeSize G).amplitude := ha4
  · calc
      ‖(z : ℂ) - (S.stateCenter : ℂ)‖ = |z - S.stateCenter| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      _ < C.inputRadius := hz
      _ ≤ 4 * (mixedTreeSize G).inputRadius := hi4
  · have hηsub : complexify η - complexify S.parameterCenter =
        complexify (η - S.parameterCenter) := by
      funext j
      simp [complexify]
    calc
      ‖complexify η - complexify S.parameterCenter‖ =
          ‖complexify (η - S.parameterCenter)‖ := by rw [hηsub]
      _ = ‖η - S.parameterCenter‖ := cmp_norm_complexify _
      _ < C.parameterSlack := hη
      _ ≤ 4 * (mixedTreeSize G).parameterRadius := hp4

/-! ## The main statement -/

/-- The restricted comparable jet has analytic term functions at the limiting ordinary point. Source:
`08-mixed.tex:209–517,1138–1225`. Remaining work: analyticity of the complex jet coefficients on an open domain
containing the cluster ball, from `mixed_contour_cluster`, and an analytic composition with the bounded arguments at `b`. -/
theorem comparable_jet_analytic {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (G : MixedTreeCoefficients S)
    (C : MixedCertificate K S) (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧ ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (sign : Bool) (p : ℕ) :
    AnalyticAt ℝ (mixedTermFunction ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).restrict C) A sign p) b := by
  have hjet := cmp_jet_coefficient_analytic G C c₀ hc₀ hrates hfast word
  let box : Set (MixedCoefficientPoint S) := cmpBox4 G
  let U : Set (Space a) := {xb | mixedKernelPoint C xb ∈ box}
  have hmem : A.boundedArguments b ∈ U := cmp_bounded_mem G C hC A
  have hR : ∀ sign q, AnalyticOnNhd ℝ
      (recipeCoefficientMap
        ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).restrict C) sign q)
      {x : Space a × ℝ × ℝ | x.1 ∈ U} := by
    intro sign q
    have hdata := hjet q
    suffices AnalyticOnNhd ℝ (fun x : Space a × ℝ × ℝ =>
        (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient q
          (mixedKernelPoint C x.1) (x.2.1 : ℂ) (x.2.2 : ℂ))
        {x : Space a × ℝ × ℝ | x.1 ∈ U} by
      unfold recipeCoefficientMap MixedComplexRecipe.restrict
      exact this
    have hslice : AnalyticOnNhd ℝ
        (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
          (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient
            q z.1 z.2.1 z.2.2) (box ×ˢ univ) :=
      hdata.restrictScalars (𝕜 := ℝ)
    have hpoint : AnalyticOnNhd ℝ (fun x : Space a × ℝ × ℝ => cmpJointPointCLM C x)
        {x : Space a × ℝ × ℝ | x.1 ∈ U} :=
      (cmpJointPointCLM C).analyticOnNhd _
    have hcomp := hslice.comp hpoint (fun x hx => by
      rw [cmpJointPointCLM_apply]
      exact ⟨hx, Set.mem_univ _⟩)
    have heqfun : (fun x : Space a × ℝ × ℝ =>
        (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient q
          (mixedKernelPoint C x.1) (x.2.1 : ℂ) (x.2.2 : ℂ)) =
        (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
          (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient
            q z.1 z.2.1 z.2.2) ∘ fun x : Space a × ℝ × ℝ => cmpJointPointCLM C x := by
      funext x
      rw [Function.comp_apply, cmpJointPointCLM_apply]
    rw [heqfun]
    exact hcomp
  exact recipeCoefficient_analytic_comp
    ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).restrict C)
    A U hR hmem sign p

end Hilbert16.MixedLayers
