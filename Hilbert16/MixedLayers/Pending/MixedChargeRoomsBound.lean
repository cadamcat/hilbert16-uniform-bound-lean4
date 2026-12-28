import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedExactCosts
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.HomogeneousCost
import Hilbert16.Blueprint.Elimination.MixedTrees.InputCount
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedEventCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparableFlag
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.TsumAnalytic
/-!
# Room data of the charge presentations from the sorted-cost estimates
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

private theorem fastMonomial_smul_local {n : ℕ} (lam : ℂ) (v : ComplexSpace n)
    (μ : Fin n → ℕ) :
    fastMonomial (lam • v) μ = lam ^ additiveFastDegree μ * fastMonomial v μ := by
  unfold fastMonomial additiveFastDegree
  calc
    _ = ∏ i : Fin n, (lam ^ μ i) * (v i ^ μ i) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    _ = (∏ i : Fin n, lam ^ μ i) * ∏ i : Fin n, v i ^ μ i := by
      rw [Finset.prod_mul_distrib]
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum]

/-- The tree weights are homogeneous in the fast coordinates of degree the total fast degree. -/
private theorem mixedTree_weight_scale_local {S : MixedSpec} (T : OrderedMixedTree S) (lam : ℂ)
    (x : MixedCoefficientPoint S) :
    T.weight (lam • x.1, lam • x.2.1, x.2.2.1, x.2.2.2) =
      lam ^ (∑ p, additiveFastDegree (T.index p)) * T.weight x := by
  classical
  change x.2.2.1 ^ T.inputCount *
      (∏ p : Fin T.eventCount,
        mixedEventCoefficient S (T.index p) (T.children p).length
            (lam • x.1, lam • x.2.1, x.2.2.1, x.2.2.2) *
          fastMonomial (Fin.append (lam • x.1) (lam • x.2.1)) (T.index p)) =
    lam ^ (∑ p : Fin T.eventCount, additiveFastDegree (T.index p)) *
      (x.2.2.1 ^ T.inputCount *
        (∏ p : Fin T.eventCount,
          mixedEventCoefficient S (T.index p) (T.children p).length x *
            fastMonomial (Fin.append x.1 x.2.1) (T.index p)) )
  have happend : Fin.append (lam • x.1) (lam • x.2.1) =
      lam • Fin.append x.1 x.2.1 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul]
    · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul]
  have hcoeff (p : Fin T.eventCount) :
      mixedEventCoefficient S (T.index p) (T.children p).length
          (lam • x.1, lam • x.2.1, x.2.2.1, x.2.2.2) =
        mixedEventCoefficient S (T.index p) (T.children p).length x := rfl
  have hprod :
      (∏ p : Fin T.eventCount,
        mixedEventCoefficient S (T.index p) (T.children p).length x *
          (lam ^ additiveFastDegree (T.index p) *
            fastMonomial (Fin.append x.1 x.2.1) (T.index p))) =
        lam ^ (∑ p : Fin T.eventCount, additiveFastDegree (T.index p)) *
          ∏ p : Fin T.eventCount,
            mixedEventCoefficient S (T.index p) (T.children p).length x *
              fastMonomial (Fin.append x.1 x.2.1) (T.index p) := by
    calc
      _ = ∏ p : Fin T.eventCount,
            (lam ^ additiveFastDegree (T.index p)) *
              (mixedEventCoefficient S (T.index p) (T.children p).length x *
                fastMonomial (Fin.append x.1 x.2.1) (T.index p)) := by
        apply Finset.prod_congr rfl
        intro p hp
        ring
      _ = (∏ p : Fin T.eventCount, lam ^ additiveFastDegree (T.index p)) *
            ∏ p : Fin T.eventCount,
              mixedEventCoefficient S (T.index p) (T.children p).length x *
                fastMonomial (Fin.append x.1 x.2.1) (T.index p) := by
        rw [Finset.prod_mul_distrib]
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum]
  calc
    _ = x.2.2.1 ^ T.inputCount *
          (∏ p : Fin T.eventCount,
            mixedEventCoefficient S (T.index p) (T.children p).length x *
              (lam ^ additiveFastDegree (T.index p) *
                fastMonomial (Fin.append x.1 x.2.1) (T.index p))) := by
      congr 1
      apply Finset.prod_congr rfl
      intro p hp
      rw [hcoeff p, happend, fastMonomial_smul_local]
    _ = x.2.2.1 ^ T.inputCount *
          (lam ^ (∑ p : Fin T.eventCount, additiveFastDegree (T.index p)) *
            ∏ p : Fin T.eventCount,
              mixedEventCoefficient S (T.index p) (T.children p).length x *
                fastMonomial (Fin.append x.1 x.2.1) (T.index p)) := by
      rw [hprod]
    _ = lam ^ (∑ p : Fin T.eventCount, additiveFastDegree (T.index p)) *
          (x.2.2.1 ^ T.inputCount *
            (∏ p : Fin T.eventCount,
              mixedEventCoefficient S (T.index p) (T.children p).length x *
                fastMonomial (Fin.append x.1 x.2.1) (T.index p))) := by
      ring

/-- Every event carries a fast factor, so the total fast degree is at least the event count. -/
private theorem mixedTree_eventCount_le_fastDegree_local {S : MixedSpec} (T : OrderedMixedTree S) :
    T.eventCount ≤ ∑ p, additiveFastDegree (T.index p) := by
  calc
    T.eventCount = ∑ _p : Fin T.eventCount, 1 := by simp
    _ ≤ ∑ p : Fin T.eventCount, additiveFastDegree (T.index p) := by
      apply Finset.sum_le_sum
      intro p hp
      rcases T.fast_event p with ⟨j, hj, hpos⟩ | ⟨j, hj, hpos⟩
      · have hle : T.index p (Fin.castAdd S.right.count j) ≤
            additiveFastDegree (T.index p) := by
          unfold additiveFastDegree
          exact Finset.single_le_sum (fun i hi => Nat.zero_le _) (Finset.mem_univ _)
        omega
      · have hle : T.index p (Fin.natAdd S.left.count j) ≤
            additiveFastDegree (T.index p) := by
          unfold additiveFastDegree
          exact Finset.single_le_sum (fun i hi => Nat.zero_le _) (Finset.mem_univ _)
        omega

/-- Weight bound on the box of radii `4 f` times the tree radii, `f = 1/(64 K)`: the weight is at most its
majorant divided by `(64 K)` to the event count. This absorbs the factorial-type growth `K^(r+1)` of the
contour bound. -/
private theorem mixedTree_weight_bound_local {S : MixedSpec} (G : MixedTreeCoefficients S)
    (T : OrderedMixedTree S) (x : MixedCoefficientPoint S)
    (hx : x ∈ mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude)
      (4 * (mixedTreeSize G).inputRadius) (4 * (mixedTreeSize G).parameterRadius)) :
    ‖T.weight x‖ ≤ G.majorant T / (64 * mixedContourBase (mixedRoomData S)) ^ T.eventCount := by
  have hK1 : 1 ≤ mixedContourBase (mixedRoomData S) := one_le_mixedContourBase _
  have hfr : mixedRoomFraction (mixedRoomData S) * (64 * mixedContourBase (mixedRoomData S)) = 1 := by
    unfold mixedRoomFraction
    have : (0 : ℝ) < mixedContourBase (mixedRoomData S) := by linarith
    field_simp
  have hfle := mixedRoomFraction_le (mixedRoomData S)
  have hfpos := mixedRoomFraction_pos (mixedRoomData S)
  set lam : ℝ := 64 * mixedContourBase (mixedRoomData S) with hlam
  have hlampos : 0 < lam := by rw [hlam]; linarith
  set y : MixedCoefficientPoint S := ((lam : ℂ) • x.1, (lam : ℂ) • x.2.1, x.2.2.1, x.2.2.2) with hy
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hybox : y ∈ mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius) (4 * G.parameterRadius) := by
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
      have : (mixedTreeSize G).parameterRadius = mixedRoomFraction (mixedRoomData S) * G.parameterRadius := rfl
      have := G.parameter_positive
      nlinarith
  have hws : T.weight y = (lam : ℂ) ^ (∑ p, additiveFastDegree (T.index p)) * T.weight x :=
    mixedTree_weight_scale_local T (lam : ℂ) x
  have hrd : T.eventCount ≤ ∑ p, additiveFastDegree (T.index p) :=
    mixedTree_eventCount_le_fastDegree_local T
  have hmaj := G.majorizes T y hybox
  have hf1 : 1 ≤ (1 + 4 / S.fastLower) ^ T.eventCount := one_le_pow₀ (by
    have := S.fastLower_positive
    have : 0 ≤ 4 / S.fastLower := by positivity
    linarith)
  have hwy : ‖T.weight y‖ ≤ G.majorant T := by
    have := norm_nonneg (T.weight y)
    nlinarith
  have hpow : lam ^ T.eventCount ≤ lam ^ (∑ p, additiveFastDegree (T.index p)) :=
    pow_le_pow_right₀ (by linarith) hrd
  have hxy : ‖T.weight y‖ = lam ^ (∑ p, additiveFastDegree (T.index p)) * ‖T.weight x‖ := by
    rw [hws, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlampos]
  rw [le_div_iff₀ (by positivity)]
  have := norm_nonneg (T.weight x)
  calc ‖T.weight x‖ * lam ^ T.eventCount ≤ ‖T.weight x‖ * lam ^ (∑ p, additiveFastDegree (T.index p)) :=
        mul_le_mul_of_nonneg_left hpow this
    _ = ‖T.weight y‖ := by rw [hxy]; ring
    _ ≤ G.majorant T := hwy

/-- The ordinary domain of chart data is open: it is a finite intersection of open domains. -/
private theorem isOpen_chartData_ordinaryDomain {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {E : FlagChartExtension D} {A : PrimitiveFlagMap (.mixed S C) D}
    (Y : MixedChartData A E) : IsOpen Y.ordinaryDomain :=
  ((E.domain_open.inter (Y.clock 0).domain_open).inter (Y.clock 1).domain_open).inter
    (isOpen_iInter_of_finite fun j => (Y.bounded j).domain_open)

/-- The coefficient box is open: four strict norm inequalities. -/
private theorem isOpen_coefBox_local (S : MixedSpec) (rE rv rp : ℝ) :
    IsOpen (mixedCoefficientBox S rE rv rp) := by
  unfold mixedCoefficientBox
  have h1 : IsOpen {x : MixedCoefficientPoint S | ‖x.1‖ < rE} :=
    isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {x : MixedCoefficientPoint S | ‖x.2.1‖ < rE} :=
    isOpen_lt (by fun_prop) continuous_const
  have h3 : IsOpen {x : MixedCoefficientPoint S | ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < rv} :=
    isOpen_lt (by fun_prop) continuous_const
  have h4 : IsOpen {x : MixedCoefficientPoint S | ‖x.2.2.2 - complexify S.parameterCenter‖ < rp} :=
    isOpen_lt (by fun_prop) continuous_const
  convert ((h1.inter h2).inter h3).inter h4 using 1
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
  tauto

/-- A room with explicit coefficient box, clock bound, detuning bound and holomorphy-domain
conditions is open. -/
private theorem isOpen_chartRoom {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {E : FlagChartExtension D} {A : PrimitiveFlagMap (.mixed S C) D}
    (Y : MixedChartData A E) (c₀ : ℝ) (P : ℕ) (rA rI rP ρ Hb θ : ℝ) :
    IsOpen {y : (Fin (P + m + 2) → ℂ) × ComplexSpace n | y.2 ∈ Y.ordinaryDomain ∧
      (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2 ∈ mixedCoefficientBox S rA rI rP ∧
      ‖mixedTheta Y P y‖ < θ ∧ ‖y.1 ⟨P + 1, by omega⟩‖ < ρ ∧ ‖mixedDetuning Y c₀ y.2‖ < Hb} := by
  have hO : IsOpen Y.ordinaryDomain := isOpen_chartData_ordinaryDomain Y
  have hOs : IsOpen {y : (Fin (P + m + 2) → ℂ) × ComplexSpace n | y.2 ∈ Y.ordinaryDomain} :=
    hO.preimage continuous_snd
  have hsubB : ∀ j : Fin a, Y.ordinaryDomain ⊆ (Y.bounded j).domain := fun j w hw => by
    unfold MixedChartData.ordinaryDomain at hw
    exact Set.mem_iInter.1 hw.2 j
  have hsub0 : Y.ordinaryDomain ⊆ (Y.clock 0).domain := fun w hw => by
    unfold MixedChartData.ordinaryDomain at hw
    exact hw.1.1.2
  have hsub1 : Y.ordinaryDomain ⊆ (Y.clock 1).domain := fun w hw => by
    unfold MixedChartData.ordinaryDomain at hw
    exact hw.1.2
  have hV : ∀ j : Fin a, ContinuousOn (fun w : ComplexSpace n => (Y.bounded j).value w) Y.ordinaryDomain :=
    fun j => ((Y.bounded j).analytic.continuousOn).mono (hsubB j)
  have hC0 : ContinuousOn (fun w : ComplexSpace n => (Y.clock 0).value w) Y.ordinaryDomain :=
    ((Y.clock 0).analytic.continuousOn).mono hsub0
  have hC1 : ContinuousOn (fun w : ComplexSpace n => (Y.clock 1).value w) Y.ordinaryDomain :=
    ((Y.clock 1).analytic.continuousOn).mono hsub1
  have hLay1 : ContinuousOn (fun w : ComplexSpace n =>
      mixedComplexLayout C (fun j => (Y.bounded j).value w)) Y.ordinaryDomain := by
    unfold mixedComplexLayout
    exact continuousOn_finsetSum _ fun j _ => (hV j).smul continuousOn_const
  have hLay : ContinuousOn (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n =>
      (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2) {y | y.2 ∈ Y.ordinaryDomain} :=
    (continuous_snd.comp_continuousOn hLay1).comp continuous_snd.continuousOn (fun y hy => hy)
  have hTh : ContinuousOn (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n => mixedTheta Y P y)
      {y | y.2 ∈ Y.ordinaryDomain} := by
    unfold mixedTheta
    have hc0 : ContinuousOn (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n => (Y.clock 0).value y.2)
        {y | y.2 ∈ Y.ordinaryDomain} :=
      hC0.comp continuous_snd.continuousOn (fun y hy => hy)
    refine ContinuousOn.add (continuousOn_finsetSum _ fun l _ => ?_) (hc0.mul ?_)
    · exact continuousOn_const.mul ((continuous_apply _).comp continuous_fst).continuousOn
    · exact ((continuous_apply _).comp continuous_fst).continuousOn
  have hDe : ContinuousOn (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n => mixedDetuning Y c₀ y.2)
      {y | y.2 ∈ Y.ordinaryDomain} := by
    unfold mixedDetuning
    exact (hC1.comp continuous_snd.continuousOn (fun y hy => hy)).sub
      (continuousOn_const.mul (hC0.comp continuous_snd.continuousOn (fun y hy => hy)))
  have hX1 : IsOpen {y : (Fin (P + m + 2) → ℂ) × ComplexSpace n | y.2 ∈ Y.ordinaryDomain ∧
      (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2 ∈ mixedCoefficientBox S rA rI rP} :=
    hLay.isOpen_inter_preimage hOs (isOpen_coefBox_local S rA rI rP)
  have hX2 : IsOpen {y : (Fin (P + m + 2) → ℂ) × ComplexSpace n | y.2 ∈ Y.ordinaryDomain ∧
      ‖mixedTheta Y P y‖ < θ} :=
    hTh.norm.isOpen_inter_preimage hOs isOpen_Iio
  have hX3 : IsOpen {y : (Fin (P + m + 2) → ℂ) × ComplexSpace n | y.2 ∈ Y.ordinaryDomain ∧
      ‖y.1 ⟨P + 1, by omega⟩‖ < ρ} :=
    hOs.inter (isOpen_lt (continuous_norm.comp ((continuous_apply _).comp continuous_fst))
      continuous_const)
  have hX4 : IsOpen {y : (Fin (P + m + 2) → ℂ) × ComplexSpace n | y.2 ∈ Y.ordinaryDomain ∧
      ‖mixedDetuning Y c₀ y.2‖ < Hb} :=
    hDe.norm.isOpen_inter_preimage hOs isOpen_Iio
  convert ((hX1.inter hX2).inter hX3).inter hX4 using 1
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
  tauto

/-- Coefficient boxes are monotone in their radii. -/
private theorem mixedCoefficientBox_mono_radii {S : MixedSpec} {A I P A' I' P' : ℝ}
    (hA : A ≤ A') (hI : I ≤ I') (hP : P ≤ P') :
    mixedCoefficientBox S A I P ⊆ mixedCoefficientBox S A' I' P' := by
  rintro x ⟨h1, h2, h3, h4⟩
  exact ⟨lt_of_lt_of_le h1 hA, lt_of_lt_of_le h2 hA, lt_of_lt_of_le h3 hI, lt_of_lt_of_le h4 hP⟩

/-- Room data of the charge-`ν` presentation: the room is open. -/
private theorem isOpen_mixedRoom_local {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {E : FlagChartExtension D} (G : MixedTreeCoefficients S)
    {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (c₀ : ℝ) (P : ℕ) (ρ Hb : ℝ) :
    IsOpen (mixedRoom G Y c₀ P ρ Hb) :=
  isOpen_chartRoom Y c₀ P _ _ _ ρ Hb (1 / 4)

/-- The wide room of the charge-`ν` presentation is open. -/
private theorem isOpen_mixedWideRoom_local {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {E : FlagChartExtension D} (G : MixedTreeCoefficients S)
    {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (c₀ : ℝ) (P : ℕ) (ρ Hb : ℝ) :
    IsOpen (mixedWideRoom G Y c₀ P ρ Hb) :=
  isOpen_chartRoom Y c₀ P _ _ _ (2 * ρ) (2 * Hb) (1 / 2)

/-- Cauchy estimate along a complex direction: a function holomorphic on the closed ball of radius `R`
about `z`, bounded by `M` on its sphere, has directional derivative at most `M ‖v‖ / R`. -/
private theorem norm_fderiv_le_of_sphere_bound_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → ℂ} {z v : E} {R M : ℝ} (hR : 0 < R) (hv : v ≠ 0)
    (hf : DifferentiableOn ℂ f (Metric.closedBall z R))
    (hM : ∀ w ∈ Metric.sphere z R, ‖f w‖ ≤ M) :
    ‖fderiv ℂ f z v‖ ≤ M * ‖v‖ / R := by
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set r : ℝ := R / ‖v‖ with hr
  have hrpos : 0 < r := div_pos hR hvpos
  let l : ℂ → E := fun t => z + t • v
  have hl : ∀ t : ℂ, ‖t‖ ≤ r → l t ∈ Metric.closedBall z R := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    calc ‖t‖ * ‖v‖ ≤ r * ‖v‖ := mul_le_mul_of_nonneg_right ht hvpos.le
      _ = R := by rw [hr]; field_simp
  have hlin : HasDerivAt l v 0 := by
    have h1 : HasDerivAt (fun t : ℂ => t • v) ((1 : ℂ) • v) 0 :=
      (hasDerivAt_id (0 : ℂ)).smul_const v
    simpa [l] using h1.const_add z
  have hfz : DifferentiableAt ℂ f z :=
    hf.differentiableAt (Metric.closedBall_mem_nhds z hR)
  have hfz' : HasFDerivAt f (fderiv ℂ f z) (l 0) := by
    simpa [l] using hfz.hasFDerivAt
  have hcomp : HasDerivAt (f ∘ l) (fderiv ℂ f z v) 0 := hfz'.comp_hasDerivAt (0 : ℂ) hlin
  have hgdiff : DifferentiableOn ℂ (f ∘ l) (Metric.ball (0 : ℂ) r) := by
    intro t ht
    have ht' : ‖t‖ ≤ r := by
      rw [Metric.mem_ball, dist_zero_right] at ht
      exact ht.le
    have hmem : l t ∈ Metric.closedBall z R := hl t ht'
    have hlt : DifferentiableAt ℂ l t := by
      simp only [l]
      fun_prop
    exact (hf (l t) hmem).comp t hlt.differentiableWithinAt
      (fun s hs => hl s (by
        rw [Metric.mem_ball, dist_zero_right] at hs
        exact hs.le))
  have hcont : ContinuousOn (f ∘ l) (Metric.closedBall (0 : ℂ) r) := by
    intro t ht
    have ht' : ‖t‖ ≤ r := by
      rw [Metric.mem_closedBall, dist_zero_right] at ht
      exact ht
    have hmem : l t ∈ Metric.closedBall z R := hl t ht'
    have hlt : ContinuousAt l t := by
      simp only [l]
      fun_prop
    exact ((hf (l t) hmem).continuousWithinAt).comp hlt.continuousWithinAt
      (fun s hs => hl s (by
        rw [Metric.mem_closedBall, dist_zero_right] at hs
        exact hs))
  have hd : DiffContOnCl ℂ (f ∘ l) (Metric.ball (0 : ℂ) r) :=
    ⟨hgdiff, by
      rw [closure_ball (0 : ℂ) hrpos.ne']
      exact hcont⟩
  have hC : ∀ t ∈ Metric.sphere (0 : ℂ) r, ‖(f ∘ l) t‖ ≤ M := by
    intro t ht
    have hnorm : ‖t‖ = r := by rwa [Metric.mem_sphere, dist_zero_right] at ht
    have hsph : l t ∈ Metric.sphere z R := by
      rw [Metric.mem_sphere, dist_eq_norm]
      simp only [l, add_sub_cancel_left, norm_smul]
      rw [hnorm, hr]
      field_simp
    exact hM (l t) hsph
  have key := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hrpos hd hC
  rw [hcomp.deriv] at key
  calc ‖fderiv ℂ f z v‖ ≤ M / r := key
    _ = M * ‖v‖ / R := by rw [hr]; field_simp

/-- Left rate sums of the mixed specification, in the real parameter `c₀`. -/
private theorem mixedLeftCost_rate_local {S : MixedSpec} (c₀ : ℝ) (μ : MixedFastIndex S) :
    ((mixedLeftCost S false μ : ℚ) : ℝ) + c₀ * ((mixedLeftCost S true μ : ℚ) : ℝ) =
      ∑ j : Fin S.left.count, S.left.rate c₀ j * (μ (Fin.castAdd S.right.count j) : ℝ) := by
  unfold mixedLeftCost MixedRateList.rate
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [if_true, if_false, Bool.false_eq_true]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Right rate sums of the mixed specification, in the real parameter `c₀`. -/
private theorem mixedRightCost_rate_local {S : MixedSpec} (c₀ : ℝ) (μ : MixedFastIndex S) :
    ((mixedRightCost S false μ : ℚ) : ℝ) + c₀ * ((mixedRightCost S true μ : ℚ) : ℝ) =
      ∑ j : Fin S.right.count, S.right.rate c₀ j * (μ (Fin.natAdd S.left.count j) : ℝ) := by
  unfold mixedRightCost MixedRateList.rate
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [if_true, if_false, Bool.false_eq_true]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Per-event decomposition of the main cost of a gap: an event at or after the gap contributes its
left rate sum, an event before it its right rate sum, and a damped tree adds `c₀` times the
homogeneous count. -/
private theorem mixedMainCost_decomp_local {S : MixedSpec} {c₀ : ℝ} (T : OrderedMixedTree S)
    (g : Fin (T.eventCount + 1)) :
    mixedMainCost T.cost c₀ g =
      (∑ p : Fin T.eventCount,
        if g.val ≤ p.val then
          ∑ j : Fin S.left.count, S.left.rate c₀ j * (T.index p (Fin.castAdd S.right.count j) : ℝ)
        else
          ∑ j : Fin S.right.count, S.right.rate c₀ j * (T.index p (Fin.natAdd S.left.count j) : ℝ)) +
      (if S.damped then c₀ * (T.homogeneousCost g : ℝ) else 0) := by
  classical
  unfold mixedMainCost OrderedMixedTree.cost
  have hpt : ∀ p : Fin T.eventCount,
      ((if g.val ≤ p.val then mixedLeftCost S false (T.index p) else mixedRightCost S false (T.index p) : ℚ) : ℝ) +
        c₀ * ((if g.val ≤ p.val then mixedLeftCost S true (T.index p) else mixedRightCost S true (T.index p) : ℚ) : ℝ) =
      if g.val ≤ p.val then
        ∑ j : Fin S.left.count, S.left.rate c₀ j * (T.index p (Fin.castAdd S.right.count j) : ℝ)
      else
        ∑ j : Fin S.right.count, S.right.rate c₀ j * (T.index p (Fin.natAdd S.left.count j) : ℝ) := by
    intro p
    split_ifs
    · exact mixedLeftCost_rate_local c₀ (T.index p)
    · exact mixedRightCost_rate_local c₀ (T.index p)
  push_cast
  rw [mul_add, Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun p _ => hpt p]
  congr 1
  split_ifs <;> simp

/-- Nonnegativity of the homogeneous count of a gap. -/
private theorem homogeneousCost_nonneg_local {S : MixedSpec} (T : OrderedMixedTree S)
    (h : Fin (T.eventCount + 1)) : 0 ≤ T.homogeneousCost h := by
  unfold OrderedMixedTree.homogeneousCost
  refine add_nonneg (by split_ifs <;> norm_num) (Finset.sum_nonneg fun parent _ => ?_)
  apply List.sum_nonneg
  intro x hx
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
  rcases c with _ | i <;> dsimp only <;> split_ifs <;> norm_num

/-- Combinatorial core of the gap-pair bound: an event between two gaps contributes at least the
rate `a` (its per-event sums add up to at least `a`), and there are `g' - g` such events. -/
private theorem sum_gap_pair_local {n : ℕ} (g g' : ℕ) (hgg : g ≤ g') (hg' : g' ≤ n)
    (ℓ ρ : Fin n → ℝ) (a : ℝ) (hℓ : ∀ p, 0 ≤ ℓ p) (hρ : ∀ p, 0 ≤ ρ p)
    (hfp : ∀ p, a ≤ ℓ p + ρ p) :
    a * ((g' : ℝ) - (g : ℝ)) ≤
      ∑ p : Fin n, ((if g ≤ p.val then ℓ p else ρ p) + (if g' ≤ p.val then ℓ p else ρ p)) := by
  have hterm : ∀ p : Fin n, (if g ≤ p.val ∧ p.val < g' then a else 0) ≤
      (if g ≤ p.val then ℓ p else ρ p) + (if g' ≤ p.val then ℓ p else ρ p) := by
    intro p
    have := hℓ p
    have := hρ p
    have := hfp p
    split_ifs <;> linarith
  have hr : ∑ p : Fin n, (if g ≤ p.val ∧ p.val < g' then a else 0) =
      ∑ m ∈ Finset.range n, (if g ≤ m ∧ m < g' then a else 0) :=
    Fin.sum_univ_eq_sum_range (fun m => if g ≤ m ∧ m < g' then a else 0) n
  have hcount : a * ((g' : ℝ) - (g : ℝ)) = ∑ p : Fin n, (if g ≤ p.val ∧ p.val < g' then a else 0) := by
    rw [hr, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (Finset.range n).filter (fun m => g ≤ m ∧ m < g') = Finset.Ico g g' := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨_, h⟩
        exact h
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h1, h2⟩
    rw [hfilt, Nat.card_Ico, Nat.cast_sub hgg]
    ring
  rw [hcount]
  exact Finset.sum_le_sum fun p _ => hterm p

/-- Pairwise lower bound of the main costs of two gaps by their distance: the fast lower rate
times the gap distance is at most the sum of the two main costs. -/
private theorem mixedMainCost_pair_lower_local {S : MixedSpec} {c₀ : ℝ}
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (hc₀ : 0 ≤ c₀) (T : OrderedMixedTree S) (g g' : Fin (T.eventCount + 1)) :
    S.fastLower * |(g : ℝ) - (g' : ℝ)| ≤ mixedMainCost T.cost c₀ g + mixedMainCost T.cost c₀ g' := by
  classical
  have hD : ∀ h : Fin (T.eventCount + 1),
      0 ≤ (if S.damped then c₀ * (T.homogeneousCost h : ℝ) else 0) := by
    intro h
    split_ifs
    · exact mul_nonneg hc₀ (Rat.cast_nonneg.2 (homogeneousCost_nonneg_local T h))
    · exact le_rfl
  have hℓ : ∀ p : Fin T.eventCount, 0 ≤ ∑ j : Fin S.left.count,
      S.left.rate c₀ j * (T.index p (Fin.castAdd S.right.count j) : ℝ) := fun p =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hrates.1 j).le (Nat.cast_nonneg _)
  have hρ : ∀ p : Fin T.eventCount, 0 ≤ ∑ j : Fin S.right.count,
      S.right.rate c₀ j * (T.index p (Fin.natAdd S.left.count j) : ℝ) := fun p =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hrates.2 j).le (Nat.cast_nonneg _)
  have hfp : ∀ p : Fin T.eventCount, S.fastLower ≤
      (∑ j : Fin S.left.count, S.left.rate c₀ j * (T.index p (Fin.castAdd S.right.count j) : ℝ)) +
      (∑ j : Fin S.right.count, S.right.rate c₀ j * (T.index p (Fin.natAdd S.left.count j) : ℝ)) := by
    intro p
    rcases T.fast_event p with ⟨j, hj, hpos⟩ | ⟨j, hj, hpos⟩
    · have hsingle : S.left.rate c₀ j * (T.index p (Fin.castAdd S.right.count j) : ℝ) ≤
          ∑ i : Fin S.left.count, S.left.rate c₀ i * (T.index p (Fin.castAdd S.right.count i) : ℝ) :=
        Finset.single_le_sum (f := fun i : Fin S.left.count =>
            S.left.rate c₀ i * (T.index p (Fin.castAdd S.right.count i) : ℝ))
          (fun i _ => mul_nonneg (hrates.1 i).le (Nat.cast_nonneg _)) (Finset.mem_univ j)
      have h1 : (1 : ℝ) ≤ (T.index p (Fin.castAdd S.right.count j) : ℝ) := Nat.one_le_cast.2 hpos
      have h2 : S.fastLower ≤ S.left.rate c₀ j * (T.index p (Fin.castAdd S.right.count j) : ℝ) := by
        calc S.fastLower ≤ S.left.rate c₀ j := hfast.1 j hj
          _ = S.left.rate c₀ j * 1 := (mul_one _).symm
          _ ≤ S.left.rate c₀ j * (T.index p (Fin.castAdd S.right.count j) : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (hrates.1 j).le
      have := hρ p
      linarith
    · have hsingle : S.right.rate c₀ j * (T.index p (Fin.natAdd S.left.count j) : ℝ) ≤
          ∑ i : Fin S.right.count, S.right.rate c₀ i * (T.index p (Fin.natAdd S.left.count i) : ℝ) :=
        Finset.single_le_sum (f := fun i : Fin S.right.count =>
            S.right.rate c₀ i * (T.index p (Fin.natAdd S.left.count i) : ℝ))
          (fun i _ => mul_nonneg (hrates.2 i).le (Nat.cast_nonneg _)) (Finset.mem_univ j)
      have h1 : (1 : ℝ) ≤ (T.index p (Fin.natAdd S.left.count j) : ℝ) := Nat.one_le_cast.2 hpos
      have h2 : S.fastLower ≤ S.right.rate c₀ j * (T.index p (Fin.natAdd S.left.count j) : ℝ) := by
        calc S.fastLower ≤ S.right.rate c₀ j := hfast.2 j hj
          _ = S.right.rate c₀ j * 1 := (mul_one _).symm
          _ ≤ S.right.rate c₀ j * (T.index p (Fin.natAdd S.left.count j) : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (hrates.2 j).le
      have := hℓ p
      linarith
  have key : ∀ h h' : Fin (T.eventCount + 1), h ≤ h' →
      S.fastLower * ((h' : ℝ) - (h : ℝ)) ≤ mixedMainCost T.cost c₀ h + mixedMainCost T.cost c₀ h' := by
    intro h h' hhh
    rw [mixedMainCost_decomp_local, mixedMainCost_decomp_local]
    have hs := sum_gap_pair_local h.val h'.val (Fin.le_iff_val_le_val.1 hhh)
      (Nat.lt_succ_iff.mp h'.isLt)
      (fun p => ∑ j : Fin S.left.count, S.left.rate c₀ j * (T.index p (Fin.castAdd S.right.count j) : ℝ))
      (fun p => ∑ j : Fin S.right.count, S.right.rate c₀ j * (T.index p (Fin.natAdd S.left.count j) : ℝ))
      S.fastLower hℓ hρ hfp
    rw [Finset.sum_add_distrib] at hs
    linarith [hD h, hD h']
  rcases le_total g g' with hgg | hgg
  · have hR : (g : ℝ) ≤ g' := by exact_mod_cast (Fin.le_iff_val_le_val.1 hgg)
    have habs : |(g : ℝ) - (g' : ℝ)| = (g' : ℝ) - (g : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [habs]
    exact key g g' hgg
  · have hR : (g' : ℝ) ≤ g := by exact_mod_cast (Fin.le_iff_val_le_val.1 hgg)
    have habs : |(g : ℝ) - (g' : ℝ)| = (g : ℝ) - (g' : ℝ) := abs_of_nonneg (by linarith)
    rw [habs]
    have := key g' g hgg
    linarith

/-- The collision cluster of a main charge `ν` has at most `⌈2ν / a⌉₊ + 1` gaps. -/
private theorem mixedCollisionCluster_card_le_local {S : MixedSpec} {c₀ : ℝ}
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (hc₀ : 0 ≤ c₀) (T : OrderedMixedTree S) (ν : ℝ) :
    (mixedCollisionCluster T.cost c₀ ν).card ≤ ⌈2 * ν / S.fastLower⌉₊ + 1 := by
  classical
  set s := mixedCollisionCluster T.cost c₀ ν with hs
  rcases s.eq_empty_or_nonempty with hempty | hne
  · rw [hempty, Finset.card_empty]
    omega
  set m := s.min' hne with hm
  set M := s.max' hne with hM
  have hmem : ∀ j ∈ s, mixedMainCost T.cost c₀ j = ν := by
    intro j hj
    rw [hs] at hj
    unfold mixedCollisionCluster at hj
    exact (Finset.mem_filter.1 hj).2
  have hmM : mixedMainCost T.cost c₀ m = ν := hmem m (Finset.min'_mem s hne)
  have hMM : mixedMainCost T.cost c₀ M = ν := hmem M (Finset.max'_mem s hne)
  have hpair := mixedMainCost_pair_lower_local hrates hfast hc₀ T m M
  rw [hmM, hMM] at hpair
  have ha : 0 < S.fastLower := S.fastLower_positive
  have hmM_le : ((m : ℕ) : ℝ) ≤ ((M : ℕ) : ℝ) := by
    exact_mod_cast Fin.le_iff_val_le_val.1 (Finset.min'_le_max' s hne)
  have hdist : ((M : ℕ) : ℝ) - ((m : ℕ) : ℝ) ≤ 2 * ν / S.fastLower := by
    have habs : |((m : ℕ) : ℝ) - ((M : ℕ) : ℝ)| = ((M : ℕ) : ℝ) - ((m : ℕ) : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [habs] at hpair
    rw [le_div_iff₀ ha, mul_comm]
    linarith
  have hsub : s ⊆ Finset.Icc m M := by
    intro j hj
    rw [Finset.mem_Icc]
    exact ⟨Finset.min'_le s j hj, Finset.le_max' s j hj⟩
  have hcardIcc : (Finset.Icc m M).card = (M : ℕ) + 1 - (m : ℕ) := by
    rw [Fin.card_Icc]
  have hdn : (M : ℕ) - (m : ℕ) ≤ ⌈2 * ν / S.fastLower⌉₊ := by
    have h1 : ((M : ℕ) - (m : ℕ) : ℕ) ≤ ⌈2 * ν / S.fastLower⌉₊ := by
      apply Nat.cast_le (α := ℝ) |>.1
      rw [Nat.cast_sub (Fin.le_iff_val_le_val.1 (Finset.min'_le_max' s hne))]
      exact (hdist.trans (Nat.le_ceil _))
    exact h1
  calc s.card ≤ (Finset.Icc m M).card := Finset.card_le_card hsub
    _ = (M : ℕ) + 1 - (m : ℕ) := hcardIcc
    _ ≤ ⌈2 * ν / S.fastLower⌉₊ + 1 := by omega

/-- The partial derivative in the first coordinate is the directional derivative along `(w, 0, 0)`. -/
private theorem fderiv_partial_first_local {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {G : X × (ℂ × ℂ) → ℂ} {x : X} {a b : ℂ} (hG : DifferentiableAt ℂ G (x, (a, b))) (w : X) :
    fderiv ℂ (fun y => G (y, (a, b))) x w = fderiv ℂ G (x, (a, b)) (w, (0, 0)) := by
  have hφ : HasFDerivAt (fun y : X => (y, (a, b))) (ContinuousLinearMap.inl ℂ X (ℂ × ℂ)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const (a, b) x)
  have key : fderiv ℂ (fun y => G (y, (a, b))) x =
      (fderiv ℂ G (x, (a, b))).comp (ContinuousLinearMap.inl ℂ X (ℂ × ℂ)) :=
    (hG.hasFDerivAt.comp x hφ).fderiv
  rw [key, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  rfl

/-- The derivative in the second coordinate is the directional derivative along `(0, 1, 0)`. -/
private theorem deriv_partial_second_local {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {G : X × (ℂ × ℂ) → ℂ} {x : X} {a b : ℂ} (hG : DifferentiableAt ℂ G (x, (a, b))) :
    deriv (fun s => G (x, (s, b))) a = fderiv ℂ G (x, (a, b)) (0, (1, 0)) := by
  have hφ : HasDerivAt (fun s : ℂ => (x, (s, b))) (0, (1, 0)) a :=
    (hasDerivAt_const a x).prodMk ((hasDerivAt_id a).prodMk (hasDerivAt_const a b))
  exact (hG.hasFDerivAt.comp_hasDerivAt a hφ).deriv

/-- The derivative in the third coordinate is the directional derivative along `(0, 0, 1)`. -/
private theorem deriv_partial_third_local {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {G : X × (ℂ × ℂ) → ℂ} {x : X} {a b : ℂ} (hG : DifferentiableAt ℂ G (x, (a, b))) :
    deriv (fun t => G (x, (a, t))) b = fderiv ℂ G (x, (a, b)) (0, (0, 1)) := by
  have hφ : HasDerivAt (fun t : ℂ => (x, (a, t))) (0, (0, 1)) b :=
    (hasDerivAt_const b x).prodMk ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))
  exact (hG.hasFDerivAt.comp_hasDerivAt b hφ).deriv

/-- One directional Cauchy step on a ball: a holomorphic function bounded by `M` on the ball of radius `R`
about `z` has directional derivatives at most `2 M ‖v‖ / R` on the ball of radius `R / 2`. -/
private theorem norm_fderiv_ball_le_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {z : E} {R M : ℝ} (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (Metric.ball z R))
    (hM : ∀ u ∈ Metric.ball z R, ‖f u‖ ≤ M) {w : E} (hw : w ∈ Metric.ball z (R / 2)) (v : E) :
    ‖fderiv ℂ f w v‖ ≤ 2 * M * ‖v‖ / R := by
  have hw' : dist w z < R / 2 := hw
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM z (Metric.mem_ball_self hR))
  by_cases hv : v = 0
  · simp [hv]
  · have hdiff : DifferentiableOn ℂ f (Metric.closedBall w (R / 2)) := by
      intro u hu
      have hu' : u ∈ Metric.ball z R := by
        rw [Metric.mem_closedBall] at hu
        rw [Metric.mem_ball]
        have := dist_triangle u w z
        linarith
      exact ((hf u hu').differentiableAt).differentiableWithinAt
    have hsph : ∀ u ∈ Metric.sphere w (R / 2), ‖f u‖ ≤ M := by
      intro u hu
      apply hM u
      rw [Metric.mem_sphere] at hu
      rw [Metric.mem_ball]
      have := dist_triangle u w z
      linarith
    have key := norm_fderiv_le_of_sphere_bound_local (by positivity : (0 : ℝ) < R / 2) hv hdiff hsph
    calc ‖fderiv ℂ f w v‖ ≤ M * ‖v‖ / (R / 2) := key
      _ = 2 * M * ‖v‖ / R := by field_simp

/-- Iterated directional derivatives of a holomorphic function, along a list of directions, are bounded
on the ball of radius `R / 2 ^ n` by a constant depending only on `n` times the bound and the directions,
divided by `R ^ n`. -/
private theorem iterated_fderiv_bound_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (vs : List E), vs.length = n → ∀ (f : E → ℂ) (z : E) (R M : ℝ),
      0 < R → AnalyticOnNhd ℂ f (Metric.ball z R) → (∀ u ∈ Metric.ball z R, ‖f u‖ ≤ M) →
      ∀ w ∈ Metric.ball z (R / 2 ^ n),
        ‖vs.foldl (fun g v => fun u => fderiv ℂ g u v) f w‖ ≤ C * M * (vs.map (‖·‖)).prod / R ^ n := by
  induction n with
  | zero =>
    refine ⟨1, zero_le_one, fun vs hvs f z R M hR hf hM w hw => ?_⟩
    have hvs0 : vs = [] := List.eq_nil_of_length_eq_zero hvs
    subst hvs0
    have hwR : w ∈ Metric.ball z R := by
      simpa using hw
    simpa using hM w hwR
  | succ n ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    refine ⟨C * 2 ^ (n + 1), by positivity, fun vs hvs f z R M hR hf hM w hw => ?_⟩
    cases vs with
    | nil => simp at hvs
    | cons v rest =>
      have hrest : rest.length = n := by simpa using hvs
      have hball : Metric.ball z (R / 2) ⊆ Metric.ball z R := Metric.ball_subset_ball (by linarith)
      have hg : AnalyticOnNhd ℂ (fun u => fderiv ℂ f u v) (Metric.ball z (R / 2)) := by
        have hfd : AnalyticOnNhd ℂ (fun u => fderiv ℂ f u) (Metric.ball z R) := hf.fderiv
        have hap : AnalyticOnNhd ℂ (ContinuousLinearMap.apply ℂ ℂ v) Set.univ :=
          (ContinuousLinearMap.apply ℂ ℂ v).analyticOnNhd _
        exact (hap.comp hfd (fun _ _ => Set.mem_univ _)).mono hball
      have hgb : ∀ u ∈ Metric.ball z (R / 2), ‖fderiv ℂ f u v‖ ≤ 2 * M * ‖v‖ / R := fun u hu =>
        norm_fderiv_ball_le_local hR hf hM hu v
      have hw' : w ∈ Metric.ball z ((R / 2) / 2 ^ n) := by
        rw [div_div, ← pow_succ']
        simpa [pow_succ] using hw
      have key := hC rest hrest (fun u => fderiv ℂ f u v) z (R / 2) (2 * M * ‖v‖ / R)
        (by positivity) hg hgb w hw'
      have hpow : (R / 2) ^ n = R ^ n / 2 ^ n := div_pow R 2 n
      rw [hpow] at key
      have hR0 : R ≠ 0 := hR.ne'
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      refine le_trans key (le_of_eq ?_)
      field_simp
      ring

/-- A size of a monomial: the sum of the absolute values of its rates and of its natural exponents, plus one. -/
private def monoWeight (μ : MixedMonomial) : ℝ :=
  1 + |μ.rate 0| + |μ.rate 1| + |μ.slope| + (μ.clockPower 0 : ℝ) + (μ.clockPower 1 : ℝ) +
    (μ.inversePower 0 : ℝ) + (μ.inversePower 1 : ℝ) + (μ.detuningPower : ℝ) +
    (μ.inverseDetuningPower : ℝ)

/-- A jet shift raises the size of a monomial by at most one. -/
private theorem monoWeight_shift_le_local (μ : MixedMonomial) (k : ℕ) :
    monoWeight (mixedMonomialShift μ k) ≤ monoWeight μ + 1 := by
  have hsub : ∀ c : ℕ, ((c - 1 : ℕ) : ℝ) ≤ (c : ℝ) := fun c => by exact_mod_cast Nat.sub_le c 1
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp only [mixedMonomialShift, monoWeight, Function.update_apply] <;> simp <;>
    first
    | linarith
    | (have := hsub (μ.clockPower 0); linarith)
    | (have := hsub (μ.clockPower 1); linarith)
    | (have := hsub (μ.detuningPower); linarith)

/-- The factor multiplying a jet term is bounded by the size of the monomial times the direction
(for monomials without slope, as all monomials of the comparable recipe are). -/
private theorem norm_mixedMonomialFactor_le_local (μ : MixedMonomial) (hs : μ.slope = 0)
    (vL vW : ℝ) (k : ℕ) :
    ‖mixedMonomialFactor μ vL vW k‖ ≤ monoWeight μ * (|vL| + |vW|) := by
  have hr0 : |μ.rate 0| ≤ monoWeight μ := by
    unfold monoWeight
    have := abs_nonneg (μ.rate 1)
    have := abs_nonneg (μ.slope)
    have := (Nat.cast_nonneg (μ.clockPower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.clockPower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.detuningPower) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inverseDetuningPower) : (0 : ℝ) ≤ _)
    linarith
  have hr1 : |μ.rate 1| ≤ monoWeight μ := by
    unfold monoWeight
    have := abs_nonneg (μ.rate 0)
    have := abs_nonneg (μ.slope)
    have := (Nat.cast_nonneg (μ.clockPower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.clockPower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.detuningPower) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inverseDetuningPower) : (0 : ℝ) ≤ _)
    linarith
  have hc0 : ((μ.clockPower 0 : ℕ) : ℝ) ≤ monoWeight μ := by
    unfold monoWeight
    have := abs_nonneg (μ.rate 0)
    have := abs_nonneg (μ.rate 1)
    have := abs_nonneg (μ.slope)
    have := (Nat.cast_nonneg (μ.clockPower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.detuningPower) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inverseDetuningPower) : (0 : ℝ) ≤ _)
    linarith
  have hc1 : ((μ.clockPower 1 : ℕ) : ℝ) ≤ monoWeight μ := by
    unfold monoWeight
    have := abs_nonneg (μ.rate 0)
    have := abs_nonneg (μ.rate 1)
    have := abs_nonneg (μ.slope)
    have := (Nat.cast_nonneg (μ.clockPower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.detuningPower) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inverseDetuningPower) : (0 : ℝ) ≤ _)
    linarith
  have hi0 : ((μ.inversePower 0 : ℕ) : ℝ) ≤ monoWeight μ := by
    unfold monoWeight
    have := abs_nonneg (μ.rate 0)
    have := abs_nonneg (μ.rate 1)
    have := abs_nonneg (μ.slope)
    have := (Nat.cast_nonneg (μ.clockPower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.clockPower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.detuningPower) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inverseDetuningPower) : (0 : ℝ) ≤ _)
    linarith
  have hi1 : ((μ.inversePower 1 : ℕ) : ℝ) ≤ monoWeight μ := by
    unfold monoWeight
    have := abs_nonneg (μ.rate 0)
    have := abs_nonneg (μ.rate 1)
    have := abs_nonneg (μ.slope)
    have := (Nat.cast_nonneg (μ.clockPower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.clockPower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.detuningPower) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inverseDetuningPower) : (0 : ℝ) ≤ _)
    linarith
  have hd : ((μ.detuningPower : ℕ) : ℝ) ≤ monoWeight μ := by
    unfold monoWeight
    have := abs_nonneg (μ.rate 0)
    have := abs_nonneg (μ.rate 1)
    have := abs_nonneg (μ.slope)
    have := (Nat.cast_nonneg (μ.clockPower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.clockPower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inverseDetuningPower) : (0 : ℝ) ≤ _)
    linarith
  have hid : ((μ.inverseDetuningPower : ℕ) : ℝ) ≤ monoWeight μ := by
    unfold monoWeight
    have := abs_nonneg (μ.rate 0)
    have := abs_nonneg (μ.rate 1)
    have := abs_nonneg (μ.slope)
    have := (Nat.cast_nonneg (μ.clockPower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.clockPower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.detuningPower) : (0 : ℝ) ≤ _)
    linarith
  have hM : 0 ≤ monoWeight μ := by
    unfold monoWeight
    have := abs_nonneg (μ.rate 0)
    have := abs_nonneg (μ.rate 1)
    have := abs_nonneg (μ.slope)
    have := (Nat.cast_nonneg (μ.clockPower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.clockPower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.detuningPower) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inverseDetuningPower) : (0 : ℝ) ≤ _)
    linarith
  have hv0 := abs_nonneg vL
  have hv1 := abs_nonneg vW
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp only [mixedMonomialFactor, hs, Complex.ofReal_zero, zero_mul, mul_zero, neg_zero,
      norm_zero, norm_mul, norm_neg, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs] <;>
    linarith [mul_le_mul_of_nonneg_right hr0 hv0, mul_le_mul_of_nonneg_right hr0 hv1,
      mul_le_mul_of_nonneg_right hr1 hv0, mul_le_mul_of_nonneg_right hr1 hv1,
      mul_le_mul_of_nonneg_right hc0 hv0, mul_le_mul_of_nonneg_right hc0 hv1,
      mul_le_mul_of_nonneg_right hc1 hv0, mul_le_mul_of_nonneg_right hc1 hv1,
      mul_le_mul_of_nonneg_right hi0 hv0, mul_le_mul_of_nonneg_right hi0 hv1,
      mul_le_mul_of_nonneg_right hi1 hv0, mul_le_mul_of_nonneg_right hi1 hv1,
      mul_le_mul_of_nonneg_right hd hv0, mul_le_mul_of_nonneg_right hd hv1,
      mul_le_mul_of_nonneg_right hid hv0, mul_le_mul_of_nonneg_right hid hv1,
      mul_nonneg hM hv0, mul_nonneg hM hv1]

/-- Jet shifts keep the slope of a monomial. -/
private theorem mixedMonomialShift_slope_local (μ : MixedMonomial) (k : ℕ) :
    (mixedMonomialShift μ k).slope = μ.slope := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp [mixedMonomialShift]

/-- Along a jet word of length `L`, the monomial of the coefficient at `p` has size at most that of the
base monomial at `p / 11 ^ L` plus `L`, and the same slope. -/
private theorem jet_monomial_weight_local {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (C : MixedCertificate K S) (R0 : MixedComplexRecipe S) (word : List (Fin a)) :
    ∀ p : ℕ, monoWeight ((MixedComplexRecipe.jet C word R0).monomial p) ≤
        monoWeight (R0.monomial (p / 11 ^ word.length)) + word.length ∧
      ((MixedComplexRecipe.jet C word R0).monomial p).slope = (R0.monomial (p / 11 ^ word.length)).slope := by
  induction word with
  | nil =>
    intro p
    simp [MixedComplexRecipe.jet]
  | cons j rest ih =>
    intro p
    have hmono : (MixedComplexRecipe.jet C (j :: rest) R0).monomial p =
        mixedMonomialShift ((MixedComplexRecipe.jet C rest R0).monomial (p / 11)) (p % 11) := rfl
    have hdiv : p / 11 / 11 ^ rest.length = p / 11 ^ (rest.length + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    obtain ⟨h1, h2⟩ := ih (p / 11)
    rw [hdiv] at h1 h2
    rw [List.length_cons, hmono]
    refine ⟨?_, ?_⟩
    · have := monoWeight_shift_le_local ((MixedComplexRecipe.jet C rest R0).monomial (p / 11)) (p % 11)
      push_cast
      linarith
    · rw [mixedMonomialShift_slope_local, h2]

/-- The factor of the derivative of a monomial: the monomial's slope is zero for all base monomials. -/
private theorem jet_monomial_slope_zero_local {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (C : MixedCertificate K S) (R0 : MixedComplexRecipe S) (hs0 : ∀ n, (R0.monomial n).slope = 0)
    (word : List (Fin a)) (p : ℕ) :
    ((MixedComplexRecipe.jet C word R0).monomial p).slope = 0 := by
  rw [(jet_monomial_weight_local C R0 word p).2]
  exact hs0 _

/-- A global summand of directions: the direction `(w, 0, 0)` has norm at most `‖w‖`. -/
private theorem norm_dir_x_le_local {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (w : X) :
    ‖(w, ((0 : ℂ), (0 : ℂ)))‖ ≤ ‖w‖ := by
  rw [Prod.norm_def]
  simp

/-- The direction `(0, 1, 0)` has norm at most one. -/
private theorem norm_dir_L_le_local {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] :
    ‖((0 : X), ((1 : ℂ), (0 : ℂ)))‖ ≤ 1 := by
  rw [Prod.norm_def]
  simp

/-- The direction `(0, 0, 1)` has norm at most one. -/
private theorem norm_dir_W_le_local {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] :
    ‖((0 : X), ((0 : ℂ), (1 : ℂ)))‖ ≤ 1 := by
  rw [Prod.norm_def]
  simp

/-- The coefficient of a derivative recipe at a point is a combination of directional derivatives of the
previous coefficient on the product space (when `p` is a multiple of `11`), or a factor times it. -/
private theorem derivative_coefficient_local {S : MixedSpec} (v : (ℂ × ℂ) × MixedCoefficientPoint S)
    (vL vW : ℝ) (R' : MixedComplexRecipe S) (p : ℕ) (z : MixedCoefficientPoint S × ℂ × ℂ)
    (hdiff : DifferentiableAt ℂ
      (fun w : MixedCoefficientPoint S × ℂ × ℂ => R'.coefficient (p / 11) w.1 w.2.1 w.2.2) z) :
    (MixedComplexRecipe.derivative v vL vW R').coefficient p z.1 z.2.1 z.2.2 =
      if p % 11 = 0 then
        fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ => R'.coefficient (p / 11) w.1 w.2.1 w.2.2) z
            (v.2, ((0 : ℂ), (0 : ℂ))) +
          v.1.1 * fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ => R'.coefficient (p / 11) w.1 w.2.1 w.2.2) z
            ((0 : MixedCoefficientPoint S), ((1 : ℂ), (0 : ℂ))) +
          v.1.2 * fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ => R'.coefficient (p / 11) w.1 w.2.1 w.2.2) z
            ((0 : MixedCoefficientPoint S), ((0 : ℂ), (1 : ℂ)))
      else mixedMonomialFactor (R'.monomial (p / 11)) vL vW (p % 11) *
        R'.coefficient (p / 11) z.1 z.2.1 z.2.2 := by
  obtain ⟨x, a, b⟩ := z
  have h1 : fderiv ℂ (fun y => R'.coefficient (p / 11) y a b) x v.2 =
      fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ => R'.coefficient (p / 11) w.1 w.2.1 w.2.2) (x, a, b)
        (v.2, ((0 : ℂ), (0 : ℂ))) :=
    fderiv_partial_first_local hdiff v.2
  have h2 : deriv (fun s => R'.coefficient (p / 11) x s b) a =
      fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ => R'.coefficient (p / 11) w.1 w.2.1 w.2.2) (x, a, b)
        ((0 : MixedCoefficientPoint S), ((1 : ℂ), (0 : ℂ))) :=
    deriv_partial_second_local hdiff
  have h3 : deriv (fun t => R'.coefficient (p / 11) x a t) b =
      fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ => R'.coefficient (p / 11) w.1 w.2.1 w.2.2) (x, a, b)
        ((0 : MixedCoefficientPoint S), ((0 : ℂ), (1 : ℂ))) :=
    deriv_partial_third_local hdiff
  simp only [MixedComplexRecipe.derivative]
  split_ifs with hk
  · rw [h1, h2, h3]
  · rfl

/-- Bound of the clock part of a monomial on a set where the clock slots are bounded by `M`, the
inverse clock by `σ` and the lead coefficient by `A0`: the exponent `d - c` of the inverse clock
(`d` the inverse power, `c` the clock power) gives the decay `(2σ)^(d - c)`, and the finitely many
clock slots up to `P` give the constant `max 1 (3A0/2) ^ P`. -/
private theorem norm_mixedClockPart_le_local {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {E : FlagChartExtension D} {A : PrimitiveFlagMap (.mixed S C) D}
    (Y : MixedChartData A E) (ν : ℝ) (P : ℕ) (μ : MixedMonomial)
    (y : (Fin (P + m + 2) → ℂ) × ComplexSpace n) {M σ A0 : ℝ} (hM1 : 1 ≤ M) (hσ0 : 0 ≤ σ)
    (hA0 : ‖(mixedLeadCoeff A : ℂ)‖ ≤ A0) (hΘ : ‖mixedTheta Y P y‖ ≤ 1 / 2)
    (hσ : ‖y.1 ⟨P + 1, by omega⟩‖ ≤ σ)
    (hM : ∀ t : Fin (P + m + 2), t.val ≤ P → ‖y.1 t‖ ≤ M) :
    ‖mixedClockPart Y ν P μ y‖ ≤
      M * ((max 1 (3 * A0 / 2)) ^ P + (2 * σ) ^ (μ.inversePower 0 - μ.clockPower 0)) := by
  have hA00 : 0 ≤ A0 := le_trans (norm_nonneg _) hA0
  have hmax1 : 1 ≤ max 1 (3 * A0 / 2) := le_max_left _ _
  have hQ0 : 0 ≤ (max 1 (3 * A0 / 2)) ^ P := pow_nonneg (by linarith) _
  have hE0 : 0 ≤ (2 * σ) ^ (μ.inversePower 0 - μ.clockPower 0) := pow_nonneg (by linarith) _
  have hRHS0 : 0 ≤ M * ((max 1 (3 * A0 / 2)) ^ P + (2 * σ) ^ (μ.inversePower 0 - μ.clockPower 0)) :=
    mul_nonneg (by linarith) (add_nonneg hQ0 hE0)
  have hθ' : 1 / 2 ≤ ‖1 + mixedTheta Y P y‖ := by
    have h1 := norm_sub_le (1 + mixedTheta Y P y) (mixedTheta Y P y)
    rw [add_sub_cancel_right, norm_one] at h1
    linarith
  have hinv : ‖(1 + mixedTheta Y P y)⁻¹‖ ≤ 2 := by
    rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    exact hθ'
  have hup : ‖1 + mixedTheta Y P y‖ ≤ 3 / 2 := by
    have := norm_add_le (1 : ℂ) (mixedTheta Y P y)
    rw [norm_one] at this
    linarith
  unfold mixedClockPart
  split_ifs with h0 h1 h2
  · -- ν = 0, clock power at most inverse power: the decay `(2σ)^(d - c)`
    rw [norm_pow, norm_mul]
    have hy : ‖y.1 ⟨P + 1, by omega⟩‖ ≤ σ := hσ
    have hpow : (‖y.1 ⟨P + 1, by omega⟩‖ * ‖(1 + mixedTheta Y P y)⁻¹‖) ^
        (μ.inversePower 0 - μ.clockPower 0) ≤ (2 * σ) ^ (μ.inversePower 0 - μ.clockPower 0) := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [norm_nonneg (y.1 ⟨P + 1, by omega⟩), norm_nonneg ((1 + mixedTheta Y P y)⁻¹)]
    have hM' : (2 * σ) ^ (μ.inversePower 0 - μ.clockPower 0) ≤
        M * (2 * σ) ^ (μ.inversePower 0 - μ.clockPower 0) := by
      nlinarith [hE0]
    nlinarith [hpow, hM', hQ0, hE0, hM1]
  · simp
    exact hRHS0
  · -- ν ≠ 0, inverse power at most clock power, with `c - d ≤ P`
    rw [norm_mul, norm_pow]
    have hk : μ.clockPower 0 - μ.inversePower 0 ≤ P := by assumption
    have hL : ‖((mixedLeadCoeff A : ℂ) * (1 + mixedTheta Y P y))‖ ≤ 3 * A0 / 2 := by
      rw [norm_mul]
      have := mul_le_mul hA0 hup (norm_nonneg _) hA00
      linarith
    have hpow : ‖((mixedLeadCoeff A : ℂ) * (1 + mixedTheta Y P y))‖ ^
        (μ.clockPower 0 - μ.inversePower 0) ≤ (max 1 (3 * A0 / 2)) ^ P := by
      calc _ ≤ (max 1 (3 * A0 / 2)) ^ (μ.clockPower 0 - μ.inversePower 0) :=
            pow_le_pow_left₀ (norm_nonneg _) (hL.trans (le_max_right _ _)) _
        _ ≤ (max 1 (3 * A0 / 2)) ^ P := pow_le_pow_right₀ hmax1 hk
    have hyt : ‖y.1 ⟨μ.clockPower 0 - μ.inversePower 0, by omega⟩‖ ≤ M :=
      hM _ (by simpa using hk)
    have hyt0 : 0 ≤ ‖y.1 ⟨μ.clockPower 0 - μ.inversePower 0, by omega⟩‖ := norm_nonneg _
    nlinarith [mul_le_mul hpow hyt hyt0 hQ0, hE0]
  · simp
    exact hRHS0
  · -- ν ≠ 0, clock power below inverse power: `y.1 0` times the decay
    rw [norm_mul, norm_pow, norm_mul]
    have hy0 : ‖y.1 ⟨0, by omega⟩‖ ≤ M := hM _ (Nat.zero_le _)
    have hpow : (‖y.1 ⟨P + 1, by omega⟩‖ * ‖(1 + mixedTheta Y P y)⁻¹‖) ^
        (μ.inversePower 0 - μ.clockPower 0) ≤ (2 * σ) ^ (μ.inversePower 0 - μ.clockPower 0) := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [norm_nonneg (y.1 ⟨P + 1, by omega⟩), norm_nonneg ((1 + mixedTheta Y P y)⁻¹)]
    have hM' : (2 * σ) ^ (μ.inversePower 0 - μ.clockPower 0) ≤
        M * (2 * σ) ^ (μ.inversePower 0 - μ.clockPower 0) := by
      nlinarith [hE0]
    have hyy0 : 0 ≤ ‖y.1 ⟨0, by omega⟩‖ := norm_nonneg _
    nlinarith [mul_le_mul hy0 hpow (by positivity) (by linarith), hM', hQ0, hE0, hM1]

/-- Clock part with the inverse power above the clock power: no constant term is needed. -/
private theorem norm_mixedClockPart_le_lt_local {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {E : FlagChartExtension D} {A : PrimitiveFlagMap (.mixed S C) D}
    (Y : MixedChartData A E) (ν : ℝ) (P : ℕ) (μ : MixedMonomial)
    (y : (Fin (P + m + 2) → ℂ) × ComplexSpace n) {M σ : ℝ} (hM1 : 1 ≤ M) (hσ0 : 0 ≤ σ)
    (hΘ : ‖mixedTheta Y P y‖ ≤ 1 / 2)
    (hσ : ‖y.1 ⟨P + 1, by omega⟩‖ ≤ σ)
    (hM : ∀ t : Fin (P + m + 2), t.val ≤ P → ‖y.1 t‖ ≤ M)
    (hlt : μ.clockPower 0 < μ.inversePower 0) :
    ‖mixedClockPart Y ν P μ y‖ ≤ M * (2 * σ) ^ (μ.inversePower 0 - μ.clockPower 0) := by
  have hE0 : 0 ≤ (2 * σ) ^ (μ.inversePower 0 - μ.clockPower 0) := pow_nonneg (by linarith) _
  have hθ' : 1 / 2 ≤ ‖1 + mixedTheta Y P y‖ := by
    have h1 := norm_sub_le (1 + mixedTheta Y P y) (mixedTheta Y P y)
    rw [add_sub_cancel_right, norm_one] at h1
    linarith
  have hinv : ‖(1 + mixedTheta Y P y)⁻¹‖ ≤ 2 := by
    rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    exact hθ'
  unfold mixedClockPart
  split_ifs with h0 h1 h2
  · rw [norm_pow, norm_mul]
    have hpow : (‖y.1 ⟨P + 1, by omega⟩‖ * ‖(1 + mixedTheta Y P y)⁻¹‖) ^
        (μ.inversePower 0 - μ.clockPower 0) ≤ (2 * σ) ^ (μ.inversePower 0 - μ.clockPower 0) := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [norm_nonneg (y.1 ⟨P + 1, by omega⟩), norm_nonneg ((1 + mixedTheta Y P y)⁻¹)]
    have hM' : (2 * σ) ^ (μ.inversePower 0 - μ.clockPower 0) ≤
        M * (2 * σ) ^ (μ.inversePower 0 - μ.clockPower 0) := by
      nlinarith [hE0]
    nlinarith [hpow, hM', hE0, hM1]
  · omega
  · omega
  · omega
  · rw [norm_mul, norm_pow, norm_mul]
    have hy0 : ‖y.1 ⟨0, by omega⟩‖ ≤ M := hM _ (Nat.zero_le _)
    have hpow : (‖y.1 ⟨P + 1, by omega⟩‖ * ‖(1 + mixedTheta Y P y)⁻¹‖) ^
        (μ.inversePower 0 - μ.clockPower 0) ≤ (2 * σ) ^ (μ.inversePower 0 - μ.clockPower 0) := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [norm_nonneg (y.1 ⟨P + 1, by omega⟩), norm_nonneg ((1 + mixedTheta Y P y)⁻¹)]
    have hM' : (2 * σ) ^ (μ.inversePower 0 - μ.clockPower 0) ≤
        M * (2 * σ) ^ (μ.inversePower 0 - μ.clockPower 0) := by
      nlinarith [hE0]
    have hyy0 : 0 ≤ ‖y.1 ⟨0, by omega⟩‖ := norm_nonneg _
    nlinarith [mul_le_mul hy0 hpow (by positivity) (by linarith), hM', hE0, hM1]

/-- Along a jet word of length `L`, the clock power of the coefficient at `p` is at most that of the base
monomial at `p / 11 ^ L`, and its inverse power lies between the base inverse power and that plus `L`. -/
private theorem jet_monomial_clock_inverse_local {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (C : MixedCertificate K S) (R0 : MixedComplexRecipe S) (word : List (Fin a)) :
    ∀ p : ℕ, ((MixedComplexRecipe.jet C word R0).monomial p).clockPower 0 ≤
        (R0.monomial (p / 11 ^ word.length)).clockPower 0 ∧
      (R0.monomial (p / 11 ^ word.length)).inversePower 0 ≤
        ((MixedComplexRecipe.jet C word R0).monomial p).inversePower 0 ∧
      ((MixedComplexRecipe.jet C word R0).monomial p).inversePower 0 ≤
        (R0.monomial (p / 11 ^ word.length)).inversePower 0 + word.length := by
  induction word with
  | nil =>
    intro p
    simp [MixedComplexRecipe.jet]
  | cons j rest ih =>
    intro p
    have hmono : (MixedComplexRecipe.jet C (j :: rest) R0).monomial p =
        mixedMonomialShift ((MixedComplexRecipe.jet C rest R0).monomial (p / 11)) (p % 11) := rfl
    have hdiv : p / 11 / 11 ^ rest.length = p / 11 ^ (rest.length + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    obtain ⟨h1, h2, h3⟩ := ih (p / 11)
    rw [hdiv] at h1 h2 h3
    rw [List.length_cons, hmono]
    have hcl : ∀ (μ : MixedMonomial) (k : ℕ),
        (mixedMonomialShift μ k).clockPower 0 ≤ μ.clockPower 0 := by
      intro μ k
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
        simp [mixedMonomialShift, Function.update_apply] <;> omega
    have hiv : ∀ (μ : MixedMonomial) (k : ℕ),
        μ.inversePower 0 ≤ (mixedMonomialShift μ k).inversePower 0 ∧
          (mixedMonomialShift μ k).inversePower 0 ≤ μ.inversePower 0 + 1 := by
      intro μ k
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
        simp [mixedMonomialShift, Function.update_apply] <;> omega
    refine ⟨le_trans (hcl _ _) h1, ?_, ?_⟩
    · exact le_trans h2 (hiv _ _).1
    · have := (hiv ((MixedComplexRecipe.jet C rest R0).monomial (p / 11)) (p % 11)).2
      push_cast
      linarith

/-- The rates of a jet monomial are those of the base monomial, and the slope too. -/
private theorem jet_monomial_rate_local {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (C : MixedCertificate K S) (R0 : MixedComplexRecipe S) (word : List (Fin a)) :
    ∀ p : ℕ, ((MixedComplexRecipe.jet C word R0).monomial p).rate =
      (R0.monomial (p / 11 ^ word.length)).rate := by
  induction word with
  | nil =>
    intro p
    simp [MixedComplexRecipe.jet]
  | cons j rest ih =>
    intro p
    have hmono : (MixedComplexRecipe.jet C (j :: rest) R0).monomial p =
        mixedMonomialShift ((MixedComplexRecipe.jet C rest R0).monomial (p / 11)) (p % 11) := rfl
    have hdiv : p / 11 / 11 ^ rest.length = p / 11 ^ (rest.length + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [List.length_cons, hmono]
    have hrate : ∀ (μ : MixedMonomial) (k : ℕ), (mixedMonomialShift μ k).rate = μ.rate := by
      intro μ k
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [mixedMonomialShift]
    rw [hrate, ih (p / 11), hdiv]

/-- The cutoff pair sequence `(a, q) ↦ [a ≤ A] φ q` is summable when `φ` is. -/
private theorem summable_cut_pair_local (φ : ℕ → ℝ) (hφ0 : ∀ q, 0 ≤ φ q) (hφ : Summable φ) (A : ℕ) :
    Summable (fun p : ℕ × ℕ => if p.1 ≤ A then φ p.2 else 0) := by
  have hf0 : (0 : ℕ × ℕ → ℝ) ≤ fun p => if p.1 ≤ A then φ p.2 else 0 := fun p => by
    dsimp only
    split_ifs
    · exact hφ0 _
    · exact le_refl _
  rw [summable_prod_of_nonneg hf0]
  constructor
  · intro x
    by_cases hx : x ≤ A
    · simpa [hx] using hφ
    · simp [hx]
  · refine summable_of_ne_finset_zero (s := Finset.range (A + 1)) (fun x hx => ?_)
    have hxA : ¬ x ≤ A := by
      rw [Finset.mem_range] at hx
      omega
    simp [hxA]

/-- The numbering of the comparable terms is injective. -/
private theorem mixedComparableNumbering_injective_local {S : MixedSpec}
    [Countable (OrderedMixedTree S)] (c₀ : ℝ) :
    Function.Injective (mixedComparableNumbering S c₀) := by
  unfold mixedComparableNumbering
  haveI := (mixedTreeChargeSet_countable S c₀).to_subtype
  exact (Countable.exists_injective_nat (MixedComparableIndex S c₀)).choose_spec

/-- Polynomial times geometric decay over the natural numbers is summable. -/
private theorem summable_shift_poly_local (L : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    Summable (fun q : ℕ => (C + (q : ℝ)) ^ L * (1 / 4 : ℝ) ^ q) := by
  have hf := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) L (r := (1 / 4 : ℝ))
    (by norm_num)
  have h1 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ L * (1 / 4 : ℝ) ^ n) := by
    have h2 := ((summable_nat_add_iff 1).mpr hf).mul_left 4
    refine h2.congr (fun n => ?_)
    push_cast
    field_simp
    ring
  refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) (h1.mul_left ((C + 1) ^ L))
  · have : (0 : ℝ) ≤ C + (q : ℝ) := by positivity
    positivity
  · have hle : C + (q : ℝ) ≤ (C + 1) * ((q : ℝ) + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) q]
    calc (C + (q : ℝ)) ^ L * (1 / 4 : ℝ) ^ q
        ≤ ((C + 1) * ((q : ℝ) + 1)) ^ L * (1 / 4 : ℝ) ^ q :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle L) (by positivity)
      _ = (C + 1) ^ L * (((q : ℝ) + 1) ^ L * (1 / 4 : ℝ) ^ q) := by
          rw [mul_pow]
          ring

/-- The clock decay of the jet terms: with `r = ρ₀ / 4`, the power `r ^ (d - c)` is at most `C₀ r ^ q`
when `q ≤ d ≤ q + L`, `c ≤ A` and `c < d`. -/
private theorem decay_pow_key_local (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀) (A L q c d : ℕ) (hc : c ≤ A)
    (hqd : q ≤ d) (hdq : d ≤ q + L) (hcd : c ≤ d) :
    (ρ₀ / 4) ^ (d - c) ≤ (max 1 (4 / ρ₀)) ^ A * (max 1 (ρ₀ / 4)) ^ L * (ρ₀ / 4) ^ q := by
  set r := ρ₀ / 4 with hr
  have hr0 : 0 < r := by positivity
  have hC1 : (1 : ℝ) ≤ (max 1 (4 / ρ₀)) ^ A := one_le_pow₀ (le_max_left _ _)
  have hC2 : (1 : ℝ) ≤ (max 1 r) ^ L := one_le_pow₀ (le_max_left _ _)
  have hC0 : 0 ≤ (max 1 (4 / ρ₀)) ^ A * (max 1 r) ^ L := by positivity
  rw [pow_sub₀ r hr0.ne' hcd]
  rcases le_total r 1 with hr1 | hr1
  · -- r ≤ 1: r^d ≤ r^q and (r^c)⁻¹ = (1/r)^c ≤ (max 1 (4/ρ₀))^A
    have hq : r ^ d ≤ r ^ q := pow_le_pow_of_le_one hr0.le hr1 hqd
    have hinv : (r ^ c)⁻¹ ≤ (max 1 (4 / ρ₀)) ^ A := by
      have h1 : (r ^ c)⁻¹ = (4 / ρ₀) ^ c := by
        rw [← inv_pow, hr]
        congr 1
        field_simp
      rw [h1]
      have hb : (4 / ρ₀) ≤ max 1 (4 / ρ₀) := le_max_right _ _
      have hb1 : (1 : ℝ) ≤ max 1 (4 / ρ₀) := le_max_left _ _
      calc (4 / ρ₀) ^ c ≤ (max 1 (4 / ρ₀)) ^ c := pow_le_pow_left₀ (by positivity) hb c
        _ ≤ (max 1 (4 / ρ₀)) ^ A := pow_le_pow_right₀ hb1 hc
    have hrd : 0 ≤ r ^ q := by positivity
    calc r ^ d / r ^ c = r ^ d * (r ^ c)⁻¹ := div_eq_mul_inv _ _
      _ ≤ r ^ q * (max 1 (4 / ρ₀)) ^ A := by
          apply mul_le_mul hq hinv (by positivity) hrd
      _ ≤ (max 1 (4 / ρ₀)) ^ A * (max 1 r) ^ L * r ^ q := by
          have hXY : 0 ≤ (max 1 (4 / ρ₀)) ^ A * r ^ q := by positivity
          have := mul_le_mul_of_nonneg_left hC2 hXY
          nlinarith [this]
  · -- 1 ≤ r: r^(d) / r^c ≤ r^d ≤ r^(q+L) = r^q r^L
    have hc1 : (1 : ℝ) ≤ r ^ c := one_le_pow₀ hr1
    have hdle : r ^ d ≤ r ^ (q + L) := pow_le_pow_right₀ hr1 hdq
    have hrL : r ^ L ≤ (max 1 r) ^ L := pow_le_pow_left₀ hr0.le (le_max_right _ _) L
    have hpq : r ^ (q + L) = r ^ q * r ^ L := pow_add r q L
    calc r ^ d / r ^ c ≤ r ^ d := div_le_self (by positivity) hc1
      _ ≤ r ^ q * r ^ L := by rw [← hpq]; exact hdle
      _ ≤ r ^ q * (max 1 r) ^ L := mul_le_mul_of_nonneg_left hrL (by positivity)
      _ ≤ (max 1 (4 / ρ₀)) ^ A * (max 1 r) ^ L * r ^ q := by
          have : (max 1 r) ^ L * r ^ q ≤ (max 1 (4 / ρ₀)) ^ A * (max 1 r) ^ L * r ^ q := by
            have hm : 0 ≤ (max 1 r) ^ L * r ^ q := by positivity
            nlinarith [hm, hC1]
          nlinarith [this]

/-- Passing from the decay of the powers of `ρ₀ / 4` to the decay of the factor `(1 / ρ₀)^q`. -/
private theorem inv_pow_decay_local (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀) (q : ℕ) :
    (1 / ρ₀) ^ q * (ρ₀ / 4) ^ q = (1 / 4 : ℝ) ^ q := by
  rw [← mul_pow]
  congr 1
  field_simp

/-- Balls of radius `r = min (2 amp, 2 I, 2 P', 2 H_b / (1 + c₀))` about centres of the two-fold region lie in the
four-fold base region. -/
private theorem ball_center_subset_local {S : MixedSpec} (c₀ amp I P' Hb : ℝ) (hc₀ : 0 ≤ c₀) :
    ∀ z0 ∈ {w : MixedCoefficientPoint S × ℂ × ℂ |
        w.1 ∈ mixedCoefficientBox S (2 * amp) (2 * I) (2 * P') ∧ ‖w.2.2 - (c₀ : ℂ) * w.2.1‖ < 2 * Hb},
      Metric.ball z0 (min (min (2 * amp) (2 * I)) (min (2 * P') (2 * Hb / (1 + c₀)))) ⊆
        {w : MixedCoefficientPoint S × ℂ × ℂ |
          w.1 ∈ mixedCoefficientBox S (4 * amp) (4 * I) (4 * P') ∧ ‖w.2.2 - (c₀ : ℂ) * w.2.1‖ < 4 * Hb} := by
  intro z0 hz0 w hw
  set r := min (min (2 * amp) (2 * I)) (min (2 * P') (2 * Hb / (1 + c₀))) with hr
  have hr1 : r ≤ 2 * amp := (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : r ≤ 2 * I := (min_le_left _ _).trans (min_le_right _ _)
  have hr3 : r ≤ 2 * P' := (min_le_right _ _).trans (min_le_left _ _)
  have hr4 : r ≤ 2 * Hb / (1 + c₀) := (min_le_right _ _).trans (min_le_right _ _)
  have hpos : 0 < 1 + c₀ := by linarith
  have hrH : r * (1 + c₀) ≤ 2 * Hb := by
    have := mul_le_mul_of_nonneg_right hr4 hpos.le
    rwa [div_mul_cancel₀ _ hpos.ne'] at this
  have hd : ‖w - z0‖ < r := by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    exact hw
  have key : ∀ x : MixedCoefficientPoint S × ℂ × ℂ, ‖x‖ < r →
      ‖x.1.1‖ < r ∧ ‖x.1.2.1‖ < r ∧ ‖x.1.2.2.1‖ < r ∧ ‖x.1.2.2.2‖ < r ∧ ‖x.2.1‖ < r ∧ ‖x.2.2‖ < r := by
    intro x hx
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_of_le_of_lt ((norm_fst_le x.1).trans (norm_fst_le x)) hx
    · exact lt_of_le_of_lt ((norm_fst_le x.1.2).trans ((norm_snd_le x.1).trans (norm_fst_le x))) hx
    · exact lt_of_le_of_lt ((norm_fst_le x.1.2.2).trans ((norm_snd_le x.1.2).trans
        ((norm_snd_le x.1).trans (norm_fst_le x)))) hx
    · exact lt_of_le_of_lt ((norm_snd_le x.1.2.2).trans ((norm_snd_le x.1.2).trans
        ((norm_snd_le x.1).trans (norm_fst_le x)))) hx
    · exact lt_of_le_of_lt ((norm_fst_le x.2).trans (norm_snd_le x)) hx
    · exact lt_of_le_of_lt ((norm_snd_le x.2).trans (norm_snd_le x)) hx
  obtain ⟨c11, c12, c13, c14, c21, c22⟩ := key (w - z0) hd
  simp only [Prod.fst_sub, Prod.snd_sub] at c11 c12 c13 c14 c21 c22
  obtain ⟨z1, z2, z3, z4⟩ := hz0.1
  have z5 : ‖z0.2.2 - (c₀ : ℂ) * z0.2.1‖ < 2 * Hb := hz0.2
  -- triangle estimates
  have t1 : ‖w.1.1‖ < 4 * amp := by
    have := norm_add_le (w.1.1 - z0.1.1) z0.1.1
    simp only [sub_add_cancel] at this
    linarith
  have t2 : ‖w.1.2.1‖ < 4 * amp := by
    have := norm_add_le (w.1.2.1 - z0.1.2.1) z0.1.2.1
    simp only [sub_add_cancel] at this
    linarith
  have t3 : ‖w.1.2.2.1 - (S.stateCenter : ℂ)‖ < 4 * I := by
    have := norm_add_le (w.1.2.2.1 - z0.1.2.2.1) (z0.1.2.2.1 - (S.stateCenter : ℂ))
    have e : w.1.2.2.1 - z0.1.2.2.1 + (z0.1.2.2.1 - (S.stateCenter : ℂ)) = w.1.2.2.1 - (S.stateCenter : ℂ) := by
      ring
    rw [e] at this
    linarith
  have t4 : ‖w.1.2.2.2 - complexify S.parameterCenter‖ < 4 * P' := by
    have := norm_add_le (w.1.2.2.2 - z0.1.2.2.2) (z0.1.2.2.2 - complexify S.parameterCenter)
    have e : w.1.2.2.2 - z0.1.2.2.2 + (z0.1.2.2.2 - complexify S.parameterCenter) =
        w.1.2.2.2 - complexify S.parameterCenter := by ring
    rw [e] at this
    linarith
  have t5 : ‖w.2.2 - (c₀ : ℂ) * w.2.1‖ < 4 * Hb := by
    have hdiff : w.2.2 - (c₀ : ℂ) * w.2.1 = (z0.2.2 - (c₀ : ℂ) * z0.2.1) +
        ((w.2.2 - z0.2.2) - (c₀ : ℂ) * (w.2.1 - z0.2.1)) := by ring
    have h1 := norm_add_le (z0.2.2 - (c₀ : ℂ) * z0.2.1) ((w.2.2 - z0.2.2) - (c₀ : ℂ) * (w.2.1 - z0.2.1))
    have h2 := norm_sub_le (w.2.2 - z0.2.2) ((c₀ : ℂ) * (w.2.1 - z0.2.1))
    have h3 : ‖(c₀ : ℂ) * (w.2.1 - z0.2.1)‖ = c₀ * ‖w.2.1 - z0.2.1‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc₀]
    rw [← hdiff] at h1
    have hc : c₀ * ‖w.2.1 - z0.2.1‖ ≤ c₀ * r := mul_le_mul_of_nonneg_left c21.le hc₀
    nlinarith
  exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, t5⟩

/-- The exponential factor `exp (-r H)` with `|r| ≤ 1` and `‖H‖ ≤ 2 H_b` is at most `exp (2 H_b)`. -/
private theorem norm_exp_rate_le_local (r : ℝ) (hr : |r| ≤ 1) (H : ℂ) (Hb : ℝ) (hH : ‖H‖ ≤ Hb) :
    ‖Complex.exp (-(r : ℂ) * H)‖ ≤ Real.exp Hb := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have h1 : (-(r : ℂ) * H).re = -(r * H.re) := by
    simp [Complex.mul_re]
  rw [h1]
  have hre : |H.re| ≤ ‖H‖ := Complex.abs_re_le_norm H
  have hre' : |r * H.re| ≤ Hb := by
    rw [abs_mul]
    have := mul_le_mul hr hre (abs_nonneg _) zero_le_one
    linarith
  have := neg_abs_le (r * H.re)
  have := le_abs_self (r * H.re)
  linarith [abs_le.1 hre']

/-- The size of a comparable base monomial with charge `ν` and cut-off clock power is bounded. -/
private theorem monoWeight_comparable_base_local {S : MixedSpec} (c₀ ν : ℝ) (Ac : ℕ)
    [Countable (OrderedMixedTree S)] (i : MixedComparableIndex S c₀)
    (hcl : (mixedComparableMonomial c₀ i).rate 0 + c₀ * (mixedComparableMonomial c₀ i).rate 1 = ν)
    (hAc : (mixedComparableMonomial c₀ i).clockPower 0 ≤ Ac) :
    monoWeight (mixedComparableMonomial c₀ i) ≤
      3 + |ν| + (Ac : ℝ) + ((mixedComparableMonomial c₀ i).inversePower 0 : ℝ) := by
  rcases i with _ | ⟨⟨ν', hν'⟩, a', q'⟩
  · simp only [mixedComparableMonomial, monoWeight, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply] at hcl hAc ⊢
    have h1 : |(if S.damped then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
    have h2 : (0 : ℝ) ≤ (Ac : ℝ) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ |ν| := abs_nonneg _
    simp only [Nat.cast_zero, abs_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    simp
    linarith
  · simp only [mixedComparableMonomial, monoWeight, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply] at hcl hAc ⊢
    have h2 : (0 : ℝ) ≤ (Ac : ℝ) := Nat.cast_nonneg _
    have hν'0 : (0 : ℝ) ≤ |ν| := abs_nonneg _
    have hcl' : ν' = ν := by simpa using hcl
    rw [hcl']
    simp
    have hAc' : (a' : ℝ) ≤ Ac := by exact_mod_cast hAc
    linarith

/-- The majorant of the cutoff: `φ 0` at the free term and `[P t ∧ a ≤ A] φ q` at the tree terms. -/
private def optMajorant {T : Type*} (P : T → Prop) [DecidablePred P] (φ : ℕ → ℝ) (A : ℕ) :
    Option (T × ℕ × ℕ) → ℝ
  | none => φ 0
  | some (t, a, q) => if P t ∧ a ≤ A then φ q else 0

/-- A majorant over the indices of a countable family of terms, which is supported on the terms whose
charge predicate holds (a predicate with at most one solution), is summable. -/
private theorem summable_option_majorant_local {T : Type*} (P : T → Prop) [DecidablePred P]
    (hP : ∀ t t', P t → P t' → t = t') (φ : ℕ → ℝ) (hφ0 : ∀ q, 0 ≤ φ q) (hφ : Summable φ) (A : ℕ) :
    Summable (optMajorant P φ A) := by
  classical
  have hsplit : optMajorant P φ A =
      fun i => (if i = none then φ 0 else 0) +
        (match i with
          | none => 0
          | some (t, a, q) => if P t ∧ a ≤ A then φ q else 0) := by
    funext i
    cases i with
    | none => simp [optMajorant]
    | some x => simp [optMajorant]
  rw [hsplit]
  refine Summable.add ?_ ?_
  · exact summable_of_ne_finset_zero (s := {none}) (fun i hi => by
      have : i ≠ none := fun h => hi (by simp [h])
      simp [this])
  · by_cases hT : ∃ t0, P t0
    · obtain ⟨t0, ht0⟩ := hT
      let ψ : ℕ × ℕ → Option (T × ℕ × ℕ) := fun p => some (t0, p.1, p.2)
      have hψ : Function.Injective ψ := by
        intro p q h
        simp only [ψ, Option.some.injEq, Prod.mk.injEq] at h
        exact Prod.ext h.2.1 h.2.2
      have hzero : ∀ x ∉ Set.range ψ,
          (match x with
            | none => (0 : ℝ)
            | some (t, a, q) => if P t ∧ a ≤ A then φ q else 0) = 0 := by
        intro x hx
        cases x with
        | none => rfl
        | some y =>
          obtain ⟨t, a, q⟩ := y
          by_cases hc : P t ∧ a ≤ A
          · exfalso
            apply hx
            refine ⟨(a, q), ?_⟩
            have : t = t0 := hP t t0 hc.1 ht0
            simp [ψ, this]
          · simp [hc]
      refine (hψ.summable_iff hzero).1 ?_
      have hcomp : (fun p : ℕ × ℕ => (match ψ p with
            | none => (0 : ℝ)
            | some (t, a, q) => if P t ∧ a ≤ A then φ q else 0)) =
          fun p : ℕ × ℕ => if p.1 ≤ A then φ p.2 else 0 := by
        funext p
        simp [ψ, ht0]
      rw [Function.comp_def, hcomp]
      exact summable_cut_pair_local φ hφ0 hφ A
    · refine (summable_zero : Summable (fun _ : Option (T × ℕ × ℕ) => (0 : ℝ))).congr (fun i => ?_)
      cases i with
      | none => rfl
      | some y =>
        obtain ⟨t, a, q⟩ := y
        have : ¬ P t := fun h => hT ⟨t, h⟩
        simp [this]

/-- The cutoff majorant is nonnegative. -/
private theorem optMajorant_nonneg_local {T : Type*} (P : T → Prop) [DecidablePred P] (φ : ℕ → ℝ)
    (hφ0 : ∀ q, 0 ≤ φ q) (A : ℕ) (i : Option (T × ℕ × ℕ)) : 0 ≤ optMajorant P φ A i := by
  cases i with
  | none => exact hφ0 0
  | some x =>
    obtain ⟨t, a, q⟩ := x
    simp only [optMajorant]
    split_ifs
    · exact hφ0 _
    · exact le_refl _

/-- The cutoff majorant transported to the natural numbers of the comparable numbering. -/
theorem exists_numbering_majorant_local {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (c₀ ν : ℝ) (φ : ℕ → ℝ) (hφ0 : ∀ q, 0 ≤ φ q) (hφ : Summable φ) (A : ℕ) :
    ∃ W : ℕ → ℝ, (∀ n, 0 ≤ W n) ∧ Summable W ∧
      ∀ i : MixedComparableIndex S c₀,
        W (mixedComparableNumbering S c₀ i) =
          optMajorant (fun t : mixedTreeChargeSet S c₀ => (t : ℝ) = ν) φ A i := by
  classical
  let P : mixedTreeChargeSet S c₀ → Prop := fun t => (t : ℝ) = ν
  have hP : ∀ t t', P t → P t' → t = t' := fun t t' h h' => Subtype.ext (h.trans h'.symm)
  have hm := summable_option_majorant_local P hP φ hφ0 hφ A
  let m : MixedComparableIndex S c₀ → ℝ := optMajorant P φ A
  let W : ℕ → ℝ := fun n => if h : ∃ i, mixedComparableNumbering S c₀ i = n then m h.choose else 0
  have hinj := mixedComparableNumbering_injective_local (S := S) c₀
  have hW : ∀ i, W (mixedComparableNumbering S c₀ i) = m i := by
    intro i
    have hex : ∃ j, mixedComparableNumbering S c₀ j = mixedComparableNumbering S c₀ i := ⟨i, rfl⟩
    have hch : hex.choose = i := hinj hex.choose_spec
    simp only [W, dif_pos hex]
    rw [hch]
  have hzero : ∀ x ∉ Set.range (mixedComparableNumbering S c₀), W x = 0 := by
    intro x hx
    have hnot : ¬ ∃ i, mixedComparableNumbering S c₀ i = x := fun ⟨i, hi⟩ => hx ⟨i, hi⟩
    simp only [W, dif_neg hnot]
  refine ⟨W, fun n => ?_, ?_, fun i => hW i⟩
  · by_cases h : ∃ i, mixedComparableNumbering S c₀ i = n
    · simp only [W, dif_pos h]
      exact optMajorant_nonneg_local P φ hφ0 A _
    · simp only [W, dif_neg h, le_refl]
  · refine (hinj.summable_iff hzero).1 ?_
    have hfun : W ∘ mixedComparableNumbering S c₀ = m := funext hW
    rw [hfun]
    exact hm

/-- A nonnegative summable sequence composed with the quotient by `M ≥ 1` stays summable: every value is
taken at most `M` times. -/
private theorem summable_nat_div_local (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n) (hf : Summable f) (M : ℕ)
    (hM : 0 < M) : Summable (fun p : ℕ => f (p / M)) := by
  refine summable_of_sum_range_le (fun p => hf0 _) (c := M * ∑' n, f n) ?_
  intro N
  have hmaps : ∀ p ∈ Finset.range N, p / M ∈ (Finset.range N).image (fun p => p / M) := fun p hp =>
    Finset.mem_image_of_mem _ hp
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ y ∈ (Finset.range N).image (fun p => p / M),
      ∑ p ∈ (Finset.range N).filter (fun p => p / M = y), f (p / M) ≤ M * f y := by
    intro y _
    have hcard : ((Finset.range N).filter (fun p => p / M = y)).card ≤ M := by
      have hsub : (Finset.range N).filter (fun p => p / M = y) ⊆ Finset.Ico (y * M) (y * M + M) := by
        intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_Ico]
        have h1 := Nat.div_add_mod p M
        have h2 := Nat.mod_lt p hM
        rw [hp.2] at h1
        constructor <;> linarith [Nat.zero_le (p % M), mul_comm M y]
      have := Finset.card_le_card hsub
      rw [Nat.card_Ico] at this
      omega
    have hconst : ∑ p ∈ (Finset.range N).filter (fun p => p / M = y), f (p / M) =
        ((Finset.range N).filter (fun p => p / M = y)).card * f y := by
      rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.1 hp).2])]
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hf0 y)
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ (fun n _ => hf0 n)) (by positivity)

/-- Monomial sizes and nonnegativity: the size of a monomial is nonnegative. -/
private theorem monoWeight_nonneg_local (μ : MixedMonomial) : 0 ≤ monoWeight μ := by
  unfold monoWeight
  positivity

/-- Numerical inequality of the derivative step (the factor `2 / (R / 2 ^ L)` of the Cauchy bound). -/
private theorem jet_hk_numeric_local (Kp Λ R Bn Mw : ℝ) (L : ℕ) (hKp : 0 ≤ Kp) (hΛ : 0 ≤ Λ)
    (hR : 0 < R) (hBn : 0 ≤ Bn) (hMw : 0 ≤ Mw) :
    2 * (Kp * (Mw + (L : ℝ)) ^ L * Bn) / (R / 2 ^ L) * Λ ≤
      Kp * (2 ^ (L + 1) * Λ / R + Λ) * (Mw + ((L + 1 : ℕ) : ℝ)) ^ (L + 1) * Bn := by
  have hY0 : 0 ≤ Mw + (L : ℝ) := by positivity
  have hY : (Mw + (L : ℝ)) ^ L ≤ (Mw + ((L + 1 : ℕ) : ℝ)) ^ (L + 1) := by
    have hle : Mw + (L : ℝ) ≤ Mw + ((L + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h1 : (Mw + (L : ℝ)) ^ L ≤ (Mw + ((L + 1 : ℕ) : ℝ)) ^ L := pow_le_pow_left₀ hY0 hle L
    have hge : 1 ≤ Mw + ((L + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le L)
      linarith
    have h2 : (Mw + ((L + 1 : ℕ) : ℝ)) ^ L ≤ (Mw + ((L + 1 : ℕ) : ℝ)) ^ (L + 1) :=
      pow_le_pow_right₀ hge (Nat.le_succ L)
    exact h1.trans h2
  have hlhs : 2 * (Kp * (Mw + (L : ℝ)) ^ L * Bn) / (R / 2 ^ L) * Λ =
      (2 ^ (L + 1) * Λ / R) * Kp * (Mw + (L : ℝ)) ^ L * Bn := by
    field_simp
    ring
  rw [hlhs]
  have hc : 0 ≤ (2 ^ (L + 1) * Λ / R) * Kp * Bn := by positivity
  have hd : 0 ≤ Λ * Kp * Bn := by positivity
  have hZ : 0 ≤ (Mw + ((L + 1 : ℕ) : ℝ)) ^ (L + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hY hc, mul_nonneg hd hZ]

/-- Numerical inequality of the factor step. -/
private theorem jet_factor_numeric_local (Kp Λ R Bn Mw : ℝ) (L : ℕ) (hKp : 0 ≤ Kp) (hΛ : 0 ≤ Λ)
    (hR : 0 < R) (hBn : 0 ≤ Bn) (hMw : 0 ≤ Mw) :
    (Mw + (L : ℝ)) * Λ * (Kp * (Mw + (L : ℝ)) ^ L * Bn) ≤
      Kp * (2 ^ (L + 1) * Λ / R + Λ) * (Mw + ((L + 1 : ℕ) : ℝ)) ^ (L + 1) * Bn := by
  have hY0 : 0 ≤ Mw + (L : ℝ) := by positivity
  have hle : Mw + (L : ℝ) ≤ Mw + ((L + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hpow : (Mw + (L : ℝ)) ^ (L + 1) ≤ (Mw + ((L + 1 : ℕ) : ℝ)) ^ (L + 1) :=
    pow_le_pow_left₀ hY0 hle (L + 1)
  have hlhs : (Mw + (L : ℝ)) * Λ * (Kp * (Mw + (L : ℝ)) ^ L * Bn) =
      Λ * Kp * Bn * (Mw + (L : ℝ)) ^ (L + 1) := by
    ring
  rw [hlhs]
  have hd : 0 ≤ Λ * Kp * Bn := by positivity
  have hfac : 0 ≤ Kp * (2 ^ (L + 1) * Λ / R) * Bn := by positivity
  have hZ : 0 ≤ (Mw + ((L + 1 : ℕ) : ℝ)) ^ (L + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hpow hd, mul_nonneg hfac hZ]

/-- Analyticity transfers along pointwise equality on an open set. -/
private theorem analyticOnNhd_congr_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) {f g : E → ℂ} (hf : AnalyticOnNhd ℂ f U) (h : ∀ u ∈ U, f u = g u) :
    AnalyticOnNhd ℂ g U := by
  intro w hw
  exact (hf w hw).congr (Filter.eventually_of_mem (hU.mem_nhds hw) fun u hu => h u hu)

/-- The directional derivative of a holomorphic function is holomorphic, in every fixed direction. -/
private theorem analyticOnNhd_fderiv_dir_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {G : E → ℂ} (hG : AnalyticOnNhd ℂ G U) (d : E) :
    AnalyticOnNhd ℂ (fun u => fderiv ℂ G u d) U := by
  have hap : AnalyticOnNhd ℂ (ContinuousLinearMap.apply ℂ ℂ d) Set.univ :=
    (ContinuousLinearMap.apply ℂ ℂ d).analyticOnNhd _
  exact hap.comp hG.fderiv (fun _ _ => Set.mem_univ _)

/-- A combination of three directional derivatives, as produced by one derivative step of a jet, is
holomorphic on the ball and bounded by `2 M Λ / r` on the ball of half radius. -/
private theorem jet_deriv_step_local {S : MixedSpec} (G : MixedCoefficientPoint S × ℂ × ℂ → ℂ)
    (z0 : MixedCoefficientPoint S × ℂ × ℂ) (r M Λ : ℝ) (hr : 0 < r) (hM0 : 0 ≤ M)
    (hG : AnalyticOnNhd ℂ G (Metric.ball z0 r)) (hbd : ∀ u ∈ Metric.ball z0 r, ‖G u‖ ≤ M)
    (X : MixedCoefficientPoint S) (c₁ c₂ : ℂ) (hΛX : ‖X‖ + ‖c₁‖ + ‖c₂‖ ≤ Λ) :
    AnalyticOnNhd ℂ
      (fun u => fderiv ℂ G u (X, ((0 : ℂ), (0 : ℂ))) +
        c₁ * fderiv ℂ G u ((0 : MixedCoefficientPoint S), ((1 : ℂ), (0 : ℂ))) +
        c₂ * fderiv ℂ G u ((0 : MixedCoefficientPoint S), ((0 : ℂ), (1 : ℂ))))
      (Metric.ball z0 r) ∧
    ∀ w ∈ Metric.ball z0 (r / 2),
      ‖fderiv ℂ G w (X, ((0 : ℂ), (0 : ℂ))) +
        c₁ * fderiv ℂ G w ((0 : MixedCoefficientPoint S), ((1 : ℂ), (0 : ℂ))) +
        c₂ * fderiv ℂ G w ((0 : MixedCoefficientPoint S), ((0 : ℂ), (1 : ℂ)))‖ ≤ 2 * M * Λ / r := by
  have hM2 : 0 ≤ 2 * M := by linarith
  refine ⟨?_, ?_⟩
  · exact ((analyticOnNhd_fderiv_dir_local hG _).add
      ((analyticOnNhd_const (v := c₁)).mul (analyticOnNhd_fderiv_dir_local hG _))).add
      ((analyticOnNhd_const (v := c₂)).mul (analyticOnNhd_fderiv_dir_local hG _))
  · intro w hw
    have hA := norm_fderiv_ball_le_local hr hG hbd hw (X, ((0 : ℂ), (0 : ℂ)))
    have hB := norm_fderiv_ball_le_local hr hG hbd hw ((0 : MixedCoefficientPoint S), ((1 : ℂ), (0 : ℂ)))
    have hC := norm_fderiv_ball_le_local hr hG hbd hw ((0 : MixedCoefficientPoint S), ((0 : ℂ), (1 : ℂ)))
    have hA' : ‖fderiv ℂ G w (X, ((0 : ℂ), (0 : ℂ)))‖ ≤ 2 * M * ‖X‖ / r :=
      hA.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_dir_x_le_local X) hM2) hr.le)
    have hB' : ‖fderiv ℂ G w ((0 : MixedCoefficientPoint S), ((1 : ℂ), (0 : ℂ)))‖ ≤ 2 * M / r :=
      hB.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right hM2 norm_dir_L_le_local) hr.le)
    have hC' : ‖fderiv ℂ G w ((0 : MixedCoefficientPoint S), ((0 : ℂ), (1 : ℂ)))‖ ≤ 2 * M / r :=
      hC.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right hM2 norm_dir_W_le_local) hr.le)
    have hs1 := norm_add_le
      (fderiv ℂ G w (X, ((0 : ℂ), (0 : ℂ))) +
        c₁ * fderiv ℂ G w ((0 : MixedCoefficientPoint S), ((1 : ℂ), (0 : ℂ))))
      (c₂ * fderiv ℂ G w ((0 : MixedCoefficientPoint S), ((0 : ℂ), (1 : ℂ))))
    have hs2 := norm_add_le (fderiv ℂ G w (X, ((0 : ℂ), (0 : ℂ))))
      (c₁ * fderiv ℂ G w ((0 : MixedCoefficientPoint S), ((1 : ℂ), (0 : ℂ))))
    simp only [norm_mul] at hs1 hs2
    have hc1 : ‖c₁‖ * ‖fderiv ℂ G w ((0 : MixedCoefficientPoint S), ((1 : ℂ), (0 : ℂ)))‖ ≤
        ‖c₁‖ * (2 * M / r) := mul_le_mul_of_nonneg_left hB' (norm_nonneg _)
    have hc2 : ‖c₂‖ * ‖fderiv ℂ G w ((0 : MixedCoefficientPoint S), ((0 : ℂ), (1 : ℂ)))‖ ≤
        ‖c₂‖ * (2 * M / r) := mul_le_mul_of_nonneg_left hC' (norm_nonneg _)
    have hsplit : 2 * M * ‖X‖ / r + ‖c₁‖ * (2 * M / r) + ‖c₂‖ * (2 * M / r) =
        2 * M * (‖X‖ + ‖c₁‖ + ‖c₂‖) / r := by
      field_simp
    have hfin : 2 * M * (‖X‖ + ‖c₁‖ + ‖c₂‖) / r ≤ 2 * M * Λ / r :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΛX hM2) hr.le
    linarith

/-- Coefficient bound of the jet recipe, by induction on the word length with radii `R / 2 ^ L`. -/
private theorem jet_coef_bound_local {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (C : MixedCertificate K S) (R0 : MixedComplexRecipe S)
    (Ω Center : Set (MixedCoefficientPoint S × ℂ × ℂ)) (R Λ : ℝ) (hR : 0 < R) (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ j : Fin a, |(C.layout (Pi.single j 1)).1| + |(C.layout (Pi.single j 1)).2.1| +
      ‖(mixedDirection (C.layout (Pi.single j 1))).2‖ ≤ Λ)
    (hs0 : ∀ n, (R0.monomial n).slope = 0)
    (hball : ∀ z0 ∈ Center, Metric.ball z0 R ⊆ Ω)
    (Pc : ℕ → Prop)
    (hbase_an : ∀ n, Pc n → AnalyticOnNhd ℂ
      (fun w : MixedCoefficientPoint S × ℂ × ℂ => R0.coefficient n w.1 w.2.1 w.2.2) Ω)
    (Bb : ℕ → ℝ) (hbb : ∀ n, Pc n → ∀ w ∈ Ω, ‖R0.coefficient n w.1 w.2.1 w.2.2‖ ≤ Bb n) :
    ∀ L : ℕ, ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ word : List (Fin a), word.length = L → ∀ p : ℕ, Pc (p / 11 ^ L) →
      ∀ z0 ∈ Center,
      AnalyticOnNhd ℂ
        (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
          (MixedComplexRecipe.jet C word R0).coefficient p w.1 w.2.1 w.2.2)
        (Metric.ball z0 (R / 2 ^ L)) ∧
      ∀ w ∈ Metric.ball z0 (R / 2 ^ L),
        ‖(MixedComplexRecipe.jet C word R0).coefficient p w.1 w.2.1 w.2.2‖ ≤
          Kc * (monoWeight (R0.monomial (p / 11 ^ L)) + (L : ℝ)) ^ L * Bb (p / 11 ^ L) := by
  intro L
  induction L with
  | zero =>
    refine ⟨1, zero_le_one, fun word hword p hp z0 hz0 => ?_⟩
    have hw : word = [] := List.eq_nil_of_length_eq_zero hword
    subst hw
    have hsub := hball z0 hz0
    simp only [MixedComplexRecipe.jet, pow_zero, div_one, Nat.div_one, Nat.cast_zero, add_zero,
      one_mul]
    have hp' : Pc p := by simpa using hp
    exact ⟨(hbase_an p hp').mono hsub, fun w hw => hbb p hp' w (hsub hw)⟩
  | succ L ih =>
    obtain ⟨Kp, hKp0, hKp⟩ := ih
    refine ⟨Kp * (2 ^ (L + 1) * Λ / R + Λ),
      mul_nonneg hKp0 (add_nonneg (div_nonneg (mul_nonneg (by positivity) hΛ0) hR.le) hΛ0), ?_⟩
    intro word hword p hp z0 hz0
    cases word with
    | nil => simp at hword
    | cons j rest =>
      have hrest : rest.length = L := by simpa using hword
      have hJ : MixedComplexRecipe.jet C (j :: rest) R0 = MixedComplexRecipe.derivative
          (mixedDirection (C.layout (Pi.single j 1))) (C.layout (Pi.single j 1)).1
          (C.layout (Pi.single j 1)).2.1 (MixedComplexRecipe.jet C rest R0) := rfl
      rw [hJ]
      have hdiv : p / 11 / 11 ^ L = p / 11 ^ (L + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ']
      obtain ⟨hanI, hbdI⟩ := hKp rest hrest (p / 11) (by rw [hdiv]; exact hp) z0 hz0
      rw [hdiv] at hbdI
      have hr : 0 < R / 2 ^ L := div_pos hR (by positivity)
      have hrad : R / 2 ^ (L + 1) = R / 2 ^ L / 2 := by rw [pow_succ, div_div]
      have hBn0 : 0 ≤ Bb (p / 11 ^ (L + 1)) :=
        le_trans (norm_nonneg _) (hbb _ hp z0 (hball z0 hz0 (Metric.mem_ball_self hR)))
      have hMw0 : 0 ≤ monoWeight (R0.monomial (p / 11 ^ (L + 1))) := monoWeight_nonneg_local _
      have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      have hbase0 : 0 ≤ monoWeight (R0.monomial (p / 11 ^ (L + 1))) + (L : ℝ) := by linarith
      have hM0 : 0 ≤ Kp * (monoWeight (R0.monomial (p / 11 ^ (L + 1))) + (L : ℝ)) ^ L *
          Bb (p / 11 ^ (L + 1)) :=
        mul_nonneg (mul_nonneg hKp0 (pow_nonneg hbase0 _)) hBn0
      have hcoef : ∀ u ∈ Metric.ball z0 (R / 2 ^ L),
          (MixedComplexRecipe.derivative (mixedDirection (C.layout (Pi.single j 1)))
            (C.layout (Pi.single j 1)).1 (C.layout (Pi.single j 1)).2.1
            (MixedComplexRecipe.jet C rest R0)).coefficient p u.1 u.2.1 u.2.2 =
          if p % 11 = 0 then
            fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
                (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) w.1 w.2.1 w.2.2) u
              ((mixedDirection (C.layout (Pi.single j 1))).2, ((0 : ℂ), (0 : ℂ))) +
            (mixedDirection (C.layout (Pi.single j 1))).1.1 *
              fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
                (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) w.1 w.2.1 w.2.2) u
                ((0 : MixedCoefficientPoint S), ((1 : ℂ), (0 : ℂ))) +
            (mixedDirection (C.layout (Pi.single j 1))).1.2 *
              fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
                (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) w.1 w.2.1 w.2.2) u
                ((0 : MixedCoefficientPoint S), ((0 : ℂ), (1 : ℂ)))
          else mixedMonomialFactor ((MixedComplexRecipe.jet C rest R0).monomial (p / 11))
              (C.layout (Pi.single j 1)).1 (C.layout (Pi.single j 1)).2.1 (p % 11) *
              (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) u.1 u.2.1 u.2.2 := fun u hu =>
        derivative_coefficient_local (mixedDirection (C.layout (Pi.single j 1)))
          (C.layout (Pi.single j 1)).1 (C.layout (Pi.single j 1)).2.1
          (MixedComplexRecipe.jet C rest R0) p u ((hanI u hu).differentiableAt)
      have hV11 : ‖(mixedDirection (C.layout (Pi.single j 1))).1.1‖ =
          |(C.layout (Pi.single j 1)).1| := by
        show ‖(((C.layout (Pi.single j 1)).1 : ℝ) : ℂ)‖ = _
        rw [Complex.norm_real, Real.norm_eq_abs]
      have hV12 : ‖(mixedDirection (C.layout (Pi.single j 1))).1.2‖ =
          |(C.layout (Pi.single j 1)).2.1| := by
        show ‖(((C.layout (Pi.single j 1)).2.1 : ℝ) : ℂ)‖ = _
        rw [Complex.norm_real, Real.norm_eq_abs]
      have hΛj := hΛ j
      have hΛX : ‖(mixedDirection (C.layout (Pi.single j 1))).2‖ +
          ‖(mixedDirection (C.layout (Pi.single j 1))).1.1‖ +
          ‖(mixedDirection (C.layout (Pi.single j 1))).1.2‖ ≤ Λ := by
        rw [hV11, hV12]
        linarith
      by_cases hk : p % 11 = 0
      · have hG := jet_deriv_step_local
          (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
            (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) w.1 w.2.1 w.2.2)
          z0 (R / 2 ^ L) _ Λ hr hM0 hanI hbdI
          (mixedDirection (C.layout (Pi.single j 1))).2
          (mixedDirection (C.layout (Pi.single j 1))).1.1
          (mixedDirection (C.layout (Pi.single j 1))).1.2 hΛX
        refine ⟨?_, ?_⟩
        · refine (analyticOnNhd_congr_local Metric.isOpen_ball hG.1 fun u hu => ?_).mono
            (Metric.ball_subset_ball (by rw [hrad]; linarith))
          rw [hcoef u hu, if_pos hk]
        · intro w hw
          rw [hrad] at hw
          have hwr : w ∈ Metric.ball z0 (R / 2 ^ L) := Metric.ball_subset_ball (by linarith) hw
          rw [hcoef w hwr, if_pos hk]
          refine (hG.2 w hw).trans ?_
          exact le_trans (le_of_eq (by ring))
            (jet_hk_numeric_local Kp Λ R (Bb (p / 11 ^ (L + 1)))
              (monoWeight (R0.monomial (p / 11 ^ (L + 1)))) L hKp0 hΛ0 hR hBn0 hMw0)
      · refine ⟨?_, ?_⟩
        · refine (analyticOnNhd_congr_local Metric.isOpen_ball
            ((analyticOnNhd_const (v := mixedMonomialFactor
              ((MixedComplexRecipe.jet C rest R0).monomial (p / 11))
              (C.layout (Pi.single j 1)).1 (C.layout (Pi.single j 1)).2.1 (p % 11))).mul hanI)
            fun u hu => ?_).mono (Metric.ball_subset_ball (by rw [hrad]; linarith))
          rw [hcoef u hu, if_neg hk]
        · intro w hw
          rw [hrad] at hw
          have hwr : w ∈ Metric.ball z0 (R / 2 ^ L) := Metric.ball_subset_ball (by linarith) hw
          rw [hcoef w hwr, if_neg hk]
          have hs := jet_monomial_slope_zero_local C R0 hs0 rest (p / 11)
          have hfac := norm_mixedMonomialFactor_le_local
            ((MixedComplexRecipe.jet C rest R0).monomial (p / 11)) hs
            (C.layout (Pi.single j 1)).1 (C.layout (Pi.single j 1)).2.1 (p % 11)
          have hμ := (jet_monomial_weight_local C R0 rest (p / 11)).1
          rw [hrest, hdiv] at hμ
          have hvLW : |(C.layout (Pi.single j 1)).1| + |(C.layout (Pi.single j 1)).2.1| ≤ Λ := by
            have := norm_nonneg ((mixedDirection (C.layout (Pi.single j 1))).2)
            linarith
          have hfl := le_trans hfac (mul_le_mul hμ hvLW (add_nonneg (abs_nonneg _) (abs_nonneg _)) hbase0)
          have hGw := hbdI w hwr
          rw [norm_mul]
          refine le_trans (mul_le_mul hfl hGw (norm_nonneg _) (mul_nonneg hbase0 hΛ0)) ?_
          exact jet_factor_numeric_local Kp Λ R (Bb (p / 11 ^ (L + 1)))
            (monoWeight (R0.monomial (p / 11 ^ (L + 1)))) L hKp0 hΛ0 hR hBn0 hMw0

/-- A series of holomorphic functions over a countable index, with a summable bound on an open set of a
finite-dimensional complex space, has a holomorphic sum (reindexing by `ℕ`). -/
theorem analyticOnNhd_tsum_countable_local {ι E : Type*} [Countable ι]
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

/-- The weight-times-cluster product of one tree, bounded on the four-fraction box and the detuning ball. -/
private theorem mixedTree_clusterProduct_bound_local {S : MixedSpec} (G : MixedTreeCoefficients S)
    (T : OrderedMixedTree S) {c₀ ν : ℝ} (q : ℕ) {K₁ ρ₀ : ℝ} (hK₁ : 0 ≤ K₁) (hρ₀ : 0 < ρ₀)
    (x : MixedCoefficientPoint S)
    (hx : x ∈ mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude)
      (4 * (mixedTreeSize G).inputRadius) (4 * (mixedTreeSize G).parameterRadius))
    (H : ℂ) (hH : ‖mixedClusterCoefficient T.cost c₀ ν q H‖ ≤
      K₁ * (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) /
        (T.eventCount.factorial : ℝ)) / ρ₀ ^ q) :
    ‖T.weight x * mixedClusterCoefficient T.cost c₀ ν q H‖ ≤
      K₁ * mixedContourBase (mixedRoomData S) / ρ₀ ^ q *
        (G.majorant T / (T.eventCount.factorial : ℝ)) := by
  have hw := mixedTree_weight_bound_local G T x hx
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

/-- Analyticity of the tree sum defining a cluster coefficient, on the product of the four-fraction
coefficient box and the detuning ball. -/
private theorem mixedTreeClusterSum_analyticOn_local {S : MixedSpec}
    [Countable (OrderedMixedTree S)] (G : MixedTreeCoefficients S) {c₀ ν : ℝ} (a q : ℕ)
    {K₁ ρ₀ Hb : ℝ} (hK₁ : 0 ≤ K₁) (hρ₀ : 0 < ρ₀)
    (hA : ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ →
      AnalyticOnNhd ℂ (mixedClusterCoefficient T.cost c₀ ν q) (Metric.ball 0 (4 * Hb)))
    (hB : ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ → ∀ H ∈ Metric.ball (0 : ℂ) (4 * Hb),
      ‖mixedClusterCoefficient T.cost c₀ ν q H‖ ≤
        K₁ * (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) /
          (T.eventCount.factorial : ℝ)) / ρ₀ ^ q) :
    AnalyticOnNhd ℂ (fun z : MixedCoefficientPoint S × ℂ => ∑' T : OrderedMixedTree S,
        (if ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a + 1 then
          T.weight z.1 * mixedClusterCoefficient T.cost c₀ ν q z.2 else 0))
      (mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude) (4 * (mixedTreeSize G).inputRadius)
        (4 * (mixedTreeSize G).parameterRadius) ×ˢ Metric.ball (0 : ℂ) (4 * Hb)) := by
  classical
  have hfA4 : 4 * (mixedTreeSize G).amplitude ≤ 4 * G.amplitude := by
    have e1 : (mixedTreeSize G).amplitude = mixedRoomFraction (mixedRoomData S) * G.amplitude := rfl
    have := mixedRoomFraction_le (mixedRoomData S)
    have := G.amplitude_positive
    nlinarith
  have hfI : 4 * (mixedTreeSize G).inputRadius ≤ 4 * G.inputRadius := by
    have e1 : (mixedTreeSize G).inputRadius = mixedRoomFraction (mixedRoomData S) * G.inputRadius := rfl
    have := mixedRoomFraction_le (mixedRoomData S)
    have := G.input_positive
    nlinarith
  have hfP : 4 * (mixedTreeSize G).parameterRadius ≤ 4 * G.parameterRadius := by
    have e1 : (mixedTreeSize G).parameterRadius = mixedRoomFraction (mixedRoomData S) * G.parameterRadius := rfl
    have := mixedRoomFraction_le (mixedRoomData S)
    have := G.parameter_positive
    nlinarith
  have hK0 : 0 ≤ mixedContourBase (mixedRoomData S) := by
    have := one_le_mixedContourBase (mixedRoomData S)
    linarith
  have hU : IsOpen (mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude) (4 * (mixedTreeSize G).inputRadius)
      (4 * (mixedTreeSize G).parameterRadius) ×ˢ Metric.ball (0 : ℂ) (4 * Hb)) :=
    (isOpen_coefBox_local S _ _ _).prod Metric.isOpen_ball
  have hsumm : Summable (fun T : OrderedMixedTree S =>
      K₁ * mixedContourBase (mixedRoomData S) / ρ₀ ^ q * (G.majorant T / (T.eventCount.factorial : ℝ))) :=
    G.summable.mul_left _
  refine analyticOnNhd_tsum_countable_local hU ?_ hsumm ?_
  · intro T
    by_cases hc : ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a + 1
    · simp only [if_pos hc]
      have hfst : AnalyticOnNhd ℂ (fun z : MixedCoefficientPoint S × ℂ => z.1)
          ((mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude) (4 * (mixedTreeSize G).inputRadius)
            (4 * (mixedTreeSize G).parameterRadius) ×ˢ Metric.ball (0 : ℂ) (4 * Hb))) :=
        analyticOnNhd_fst
      have hw : AnalyticOnNhd ℂ (fun z : MixedCoefficientPoint S × ℂ => T.weight z.1)
          ((mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude) (4 * (mixedTreeSize G).inputRadius)
            (4 * (mixedTreeSize G).parameterRadius) ×ˢ Metric.ball (0 : ℂ) (4 * Hb))) :=
        (G.analytic T).comp hfst fun z hz =>
          mixedCoefficientBox_mono_radii hfA4 hfI hfP hz.1
      have hsnd : AnalyticOnNhd ℂ (fun z : MixedCoefficientPoint S × ℂ => z.2)
          ((mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude) (4 * (mixedTreeSize G).inputRadius)
            (4 * (mixedTreeSize G).parameterRadius) ×ˢ Metric.ball (0 : ℂ) (4 * Hb))) :=
        analyticOnNhd_snd
      have hc' : AnalyticOnNhd ℂ (fun z : MixedCoefficientPoint S × ℂ =>
          mixedClusterCoefficient T.cost c₀ ν q z.2)
          ((mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude) (4 * (mixedTreeSize G).inputRadius)
            (4 * (mixedTreeSize G).parameterRadius) ×ˢ Metric.ball (0 : ℂ) (4 * Hb))) :=
        (hA T hc.1).comp hsnd fun z hz => hz.2
      exact hw.mul hc'
    · simp only [if_neg hc]
      exact analyticOnNhd_const
  · intro T z hz
    by_cases hc : ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a + 1
    · simp only [if_pos hc]
      exact mixedTree_clusterProduct_bound_local G T q hK₁ hρ₀ z.1 hz.1 z.2 (hB T hc.1 z.2 hz.2)
    · simp only [if_neg hc, norm_zero]
      exact mul_nonneg (div_nonneg (mul_nonneg hK₁ hK0) (pow_nonneg hρ₀.le q))
        (div_nonneg (G.majorant_nonnegative T) (by exact_mod_cast (Nat.factorial_pos _).le))


/-- The coefficient of the comparable recipe at the number of a term. -/
private theorem mixedComparableRecipe_coefficient_numbering_local {S : MixedSpec}
    [Countable (OrderedMixedTree S)] (c₀ : ℝ) (i : MixedComparableIndex S c₀) :
    (mixedComparableComplexRecipe S c₀).coefficient (mixedComparableNumbering S c₀ i) =
      (match i with
        | none => fun x _ _ => x.2.2.1
        | some ⟨ν, a, q⟩ => fun x oL oW => mixedTreeClusterSum c₀ (ν : ℝ) a q x (oW - (c₀ : ℂ) * oL)) := by
  have hex : ∃ j, mixedComparableNumbering S c₀ j = mixedComparableNumbering S c₀ i := ⟨i, rfl⟩
  have hch : hex.choose = i := mixedComparableNumbering_injective_local c₀ hex.choose_spec
  unfold mixedComparableComplexRecipe
  simp only [dif_pos hex]
  simp only [hch]
  cases i <;> rfl

/-- The monomial of the comparable recipe at the number of a term. -/
private theorem mixedComparableRecipe_monomial_numbering_local {S : MixedSpec}
    [Countable (OrderedMixedTree S)] (c₀ : ℝ) (i : MixedComparableIndex S c₀) :
    (mixedComparableComplexRecipe S c₀).monomial (mixedComparableNumbering S c₀ i) =
      mixedComparableMonomial c₀ i := by
  have hex : ∃ j, mixedComparableNumbering S c₀ j = mixedComparableNumbering S c₀ i := ⟨i, rfl⟩
  have hch : hex.choose = i := mixedComparableNumbering_injective_local c₀ hex.choose_spec
  unfold mixedComparableComplexRecipe
  simp only [dif_pos hex]
  rw [hch]

/-- Numbers outside the comparable terms carry the zero coefficient. -/
private theorem mixedComparableRecipe_coefficient_not_range_local {S : MixedSpec}
    [Countable (OrderedMixedTree S)] (c₀ : ℝ) (n : ℕ)
    (hn : ¬ ∃ i, mixedComparableNumbering S c₀ i = n) :
    (mixedComparableComplexRecipe S c₀).coefficient n = fun _ _ _ => 0 := by
  unfold mixedComparableComplexRecipe
  simp only [dif_neg hn]

/-- The monomial of a number outside the comparable terms is the free term. -/
private theorem mixedComparableRecipe_monomial_not_range_local {S : MixedSpec}
    [Countable (OrderedMixedTree S)] (c₀ : ℝ) (n : ℕ)
    (hn : ¬ ∃ i, mixedComparableNumbering S c₀ i = n) :
    (mixedComparableComplexRecipe S c₀).monomial n = mixedComparableMonomial (S := S) c₀ none := by
  unfold mixedComparableComplexRecipe
  simp only [dif_neg hn]

/-- Analyticity of the free coordinate `x.2.2.1` of the coefficient point. -/
private theorem analyticOnNhd_free_coordinate_local {S : MixedSpec} (U : Set (MixedCoefficientPoint S × ℂ × ℂ)) :
    AnalyticOnNhd ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ => w.1.2.2.1) U := by
  let L : (MixedCoefficientPoint S × ℂ × ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ _ _).comp
      ((ContinuousLinearMap.snd _ _ _).comp
        ((ContinuousLinearMap.snd _ _ _).comp (ContinuousLinearMap.fst ℂ _ (ℂ × ℂ))))
  convert L.analyticOnNhd U using 1
  rfl

/-- Coordinates of the first component are analytic. -/
private theorem analyticAt_coord_local {P m n : ℕ} (t : Fin (P + m + 2))
    (y0 : (Fin (P + m + 2) → ℂ) × ComplexSpace n) :
    AnalyticAt ℂ (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n => y.1 t) y0 :=
  ((ContinuousLinearMap.proj t : (Fin (P + m + 2) → ℂ) →L[ℂ] ℂ).analyticAt y0.1).comp analyticAt_fst

/-- A holomorphic function of the ordinary variables composed with the second component. -/
private theorem analyticAt_value_local {P m n : ℕ} {f : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hf : AnalyticOnNhd ℂ f U) (y0 : (Fin (P + m + 2) → ℂ) × ComplexSpace n) (hy0 : y0.2 ∈ U) :
    AnalyticAt ℂ (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n => f y.2) y0 :=
  (hf y0.2 hy0).comp analyticAt_snd

/-- The layout of the complex ordinary values is analytic on the ordinary domain. -/
private theorem analyticAt_layout_local {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (C : MixedCertificate K S) {P m n : ℕ} {f : Fin a → ComplexSpace n → ℂ}
    (y0 : (Fin (P + m + 2) → ℂ) × ComplexSpace n) (hf : ∀ j, AnalyticAt ℂ (f j) y0.2) :
    AnalyticAt ℂ (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n =>
      (mixedComplexLayout C (fun j => f j y.2)).2) y0 := by
  have hterm : ∀ j : Fin a, AnalyticAt ℂ (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n =>
      f j y.2 • (mixedDirection (C.layout (Pi.single j 1))).2) y0 := fun j =>
    ((hf j).comp analyticAt_snd).smul analyticAt_const
  have hsum := Finset.analyticAt_fun_sum (Finset.univ : Finset (Fin a)) (fun j _ => hterm j)
  have heq : (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n => (mixedComplexLayout C (fun j => f j y.2)).2) =
      fun y => ∑ j : Fin a, f j y.2 • (mixedDirection (C.layout (Pi.single j 1))).2 := by
    funext y
    simp only [mixedComplexLayout, Prod.snd_sum, Prod.smul_snd]
  rw [heq]
  exact hsum

/-- The clock-part slot combination `Θ` is analytic on the ordinary domain. -/
private theorem analyticAt_theta_local {S : MixedSpec} [Countable (OrderedMixedTree S)] {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {E : FlagChartExtension D} {A : PrimitiveFlagMap (.mixed S C) D}
    (Y : MixedChartData A E) (P : ℕ) (y0 : (Fin (P + m + 2) → ℂ) × ComplexSpace n)
    (hy0 : y0.2 ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n => mixedTheta Y P y) y0 := by
  have hm0 : y0.2 ∈ (Y.clock 0).domain := hy0.1.1.2
  unfold mixedTheta
  apply AnalyticAt.add
  · apply Finset.analyticAt_fun_sum
    intro l _
    exact analyticAt_const.mul (analyticAt_coord_local _ y0)
  · exact (analyticAt_value_local (Y.clock 0).analytic y0 hm0).mul (analyticAt_coord_local _ y0)

/-- The clock part is analytic at a point where `1 + Θ` does not vanish. -/
private theorem analyticAt_clockPart_local {S : MixedSpec} [Countable (OrderedMixedTree S)] {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {E : FlagChartExtension D} {A : PrimitiveFlagMap (.mixed S C) D}
    (Y : MixedChartData A E) (ν : ℝ) (P : ℕ) (μ : MixedMonomial)
    (y0 : (Fin (P + m + 2) → ℂ) × ComplexSpace n) (hθ : 1 + mixedTheta Y P y0 ≠ 0)
    (hθA : AnalyticAt ℂ (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n => mixedTheta Y P y) y0) :
    AnalyticAt ℂ (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n => mixedClockPart Y ν P μ y) y0 := by
  have hinv : AnalyticAt ℂ (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n => (1 + mixedTheta Y P y)⁻¹) y0 :=
    (analyticAt_const.add hθA).inv hθ
  have hlin : AnalyticAt ℂ (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n =>
      y.1 ⟨P + 1, by omega⟩ * (1 + mixedTheta Y P y)⁻¹) y0 :=
    (analyticAt_coord_local _ y0).mul hinv
  have hpowA : AnalyticAt ℂ (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n =>
      (y.1 ⟨P + 1, by omega⟩ * (1 + mixedTheta Y P y)⁻¹) ^ (μ.inversePower 0 - μ.clockPower 0)) y0 :=
    hlin.pow _
  unfold mixedClockPart
  by_cases h0 : ν = 0
  · simp only [h0, if_true]
    by_cases hcd : μ.clockPower 0 ≤ μ.inversePower 0
    · simp only [hcd, if_true]
      exact hpowA
    · simp only [hcd, if_false]
      exact analyticAt_const
  · simp only [h0, if_false]
    by_cases hdc : μ.inversePower 0 ≤ μ.clockPower 0
    · simp only [hdc, if_true]
      by_cases hP : μ.clockPower 0 - μ.inversePower 0 ≤ P
      · simp only [dif_pos hP]
        have hlead : AnalyticAt ℂ (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n =>
            (mixedLeadCoeff A : ℂ) * (1 + mixedTheta Y P y)) y0 :=
          analyticAt_const.mul (analyticAt_const.add hθA)
        exact (hlead.pow _).mul (analyticAt_coord_local _ y0)
      · simp only [dif_neg hP]
        exact analyticAt_const
    · simp only [hdc, if_false]
      exact (analyticAt_coord_local _ y0).mul hpowA

/-- The `p`-th summand of the charge value of a complex recipe. -/
def mixedChargeSummand {S : MixedSpec} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
    {E : FlagChartExtension D} {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (R : MixedComplexRecipe S) (c₀ ν : ℝ) (P : ℕ) (p : ℕ)
    (y : (Fin (P + m + 2) → ℂ) × ComplexSpace n) : ℂ := by
  classical
  exact if (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν ∧ (R.monomial p).clockPower 1 = 0 ∧
      (R.monomial p).inversePower 1 = 0 ∧ (R.monomial p).detuningPower = 0 ∧
      (R.monomial p).inverseDetuningPower = 0 then
    R.coefficient p (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2
        ((Y.clock 0).value y.2) ((Y.clock 1).value y.2) *
      Complex.exp (-((R.monomial p).rate 1 : ℂ) * mixedDetuning Y c₀ y.2) * mixedClockPart Y ν P (R.monomial p) y
    else 0

/-- The charge value is the sum of its summands. -/
private theorem mixedRecipeChargeValue_eq_tsum_local {S : MixedSpec} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {D : RealFlagCoordinates F n b} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
    {E : FlagChartExtension D} {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (R : MixedComplexRecipe S) (c₀ ν : ℝ) (P : ℕ) (y : (Fin (P + m + 2) → ℂ) × ComplexSpace n) :
    mixedRecipeChargeValue Y R c₀ ν P y = ∑' p : ℕ, mixedChargeSummand Y R c₀ ν P p y := by
  unfold mixedRecipeChargeValue mixedChargeSummand
  rfl

/-- The charge condition of a jet monomial is inherited by its base index. -/
private theorem jet_class_base_local {S : MixedSpec} [Countable (OrderedMixedTree S)] {a : ℕ}
    {K : ScalarKernel a} (C : MixedCertificate K S) (c₀ ν : ℝ) (word : List (Fin a)) (p : ℕ)
    (h : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 0 +
        c₀ * ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1 = ν) :
    ((mixedComparableComplexRecipe S c₀).monomial (p / 11 ^ word.length)).rate 0 +
        c₀ * ((mixedComparableComplexRecipe S c₀).monomial (p / 11 ^ word.length)).rate 1 = ν := by
  have hR := jet_monomial_rate_local C (mixedComparableComplexRecipe S c₀) word p
  have h0 := congrFun hR 0
  have h1 := congrFun hR 1
  rw [h0, h1] at h
  exact h

/-- The clock-bounded open sets: the slots of index at most `P` have modulus below `M`. -/
private theorem isOpen_clockBound_local {m n : ℕ} (P : ℕ) (M : ℝ) :
    IsOpen {y : (Fin (P + m + 2) → ℂ) × ComplexSpace n | ∀ t : Fin (P + m + 2), t.val ≤ P → ‖y.1 t‖ < M} := by
  have hset : {y : (Fin (P + m + 2) → ℂ) × ComplexSpace n | ∀ t : Fin (P + m + 2), t.val ≤ P → ‖y.1 t‖ < M} =
      ⋂ t : Fin (P + m + 2), {y : (Fin (P + m + 2) → ℂ) × ComplexSpace n | t.val ≤ P → ‖y.1 t‖ < M} := by
    ext y
    simp
  rw [hset]
  apply isOpen_iInter_of_finite
  intro t
  by_cases ht : t.val ≤ P
  · simp only [ht, true_implies]
    exact isOpen_lt (continuous_norm.comp ((continuous_apply t).comp continuous_fst)) continuous_const
  · simp only [ht, false_implies, Set.setOf_true]
    exact isOpen_univ

/-- Every point has clock slots bounded by some `M ≥ 1`. -/
private theorem exists_clockBound_local {m n : ℕ} (P : ℕ) (y0 : (Fin (P + m + 2) → ℂ) × ComplexSpace n) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t : Fin (P + m + 2), t.val ≤ P → ‖y0.1 t‖ < M := by
  refine ⟨1 + ∑ s : Fin (P + m + 2), ‖y0.1 s‖, ?_, fun t _ => ?_⟩
  · have := Finset.sum_nonneg (fun s (_ : s ∈ (Finset.univ : Finset (Fin (P + m + 2)))) => norm_nonneg (y0.1 s))
    linarith
  · have := Finset.single_le_sum (f := fun s => ‖y0.1 s‖) (fun s _ => norm_nonneg (y0.1 s))
      (Finset.mem_univ t)
    linarith

/-- The summand of the charge value is analytic at each point of the wide room where its charge condition
holds, given the analyticity of the jet coefficient at the layout point. -/
private theorem analyticAt_chargeSummand_local {S : MixedSpec} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {D : RealFlagCoordinates F n b} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
    {E : FlagChartExtension D} {A : PrimitiveFlagMap (.mixed S C) D} (G : MixedTreeCoefficients S)
    (Y : MixedChartData A E) (word : List (Fin a)) (c₀ ν ρ₀ Hb : ℝ) (hρ₀ : 0 < ρ₀)
    (P p : ℕ) (y0 : (Fin (P + m + 2) → ℂ) × ComplexSpace n)
    (hy0 : y0 ∈ mixedWideRoom G Y c₀ P (ρ₀ / 16) Hb)
    (hJa : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 0 +
        c₀ * ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1 = ν →
      ∀ w : MixedCoefficientPoint S × ℂ × ℂ,
        w.1 ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
          (2 * (mixedTreeSize G).parameterRadius) → ‖w.2.2 - (c₀ : ℂ) * w.2.1‖ < 2 * Hb →
        AnalyticAt ℂ (fun w' : MixedCoefficientPoint S × ℂ × ℂ =>
          (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p w'.1 w'.2.1 w'.2.2) w) :
    AnalyticAt ℂ (fun y => mixedChargeSummand Y (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀))
      c₀ ν P p y) y0 := by
  obtain ⟨hmem, hbox, hΘ, hσ, hH⟩ := hy0
  have hm0 : y0.2 ∈ (Y.clock 0).domain := hmem.1.1.2
  have hm1 : y0.2 ∈ (Y.clock 1).domain := hmem.1.2
  have hcl0 : AnalyticAt ℂ (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n => (Y.clock 0).value y.2) y0 :=
    analyticAt_value_local (Y.clock 0).analytic y0 hm0
  have hcl1 : AnalyticAt ℂ (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n => (Y.clock 1).value y.2) y0 :=
    analyticAt_value_local (Y.clock 1).analytic y0 hm1
  have hθ : 1 + mixedTheta Y P y0 ≠ 0 := by
    intro h
    have h1 : mixedTheta Y P y0 = -1 := by linear_combination h
    have := hΘ
    rw [h1] at this
    norm_num at this
  have hθA := analyticAt_theta_local Y P y0 hmem
  unfold mixedChargeSummand
  by_cases hc : (((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 0 +
      c₀ * ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1 = ν) ∧
      (((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).clockPower 1 = 0) ∧
      (((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inversePower 1 = 0) ∧
      (((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).detuningPower = 0) ∧
      (((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inverseDetuningPower = 0)
  · simp only [if_pos hc]
    have hz : AnalyticAt ℂ (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n =>
        ((mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2, (Y.clock 0).value y.2,
          (Y.clock 1).value y.2)) y0 :=
      (analyticAt_layout_local C y0 (fun j => (Y.bounded j).analytic y0.2 (Set.mem_iInter.1 hmem.2 j))).prod
        (hcl0.prod hcl1)
    have hH0 : ‖(Y.clock 1).value y0.2 - (c₀ : ℂ) * (Y.clock 0).value y0.2‖ < 2 * Hb := hH
    have hcoef : AnalyticAt ℂ (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n =>
        (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p
          (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2
          ((Y.clock 0).value y.2) ((Y.clock 1).value y.2)) y0 :=
      AnalyticAt.comp (g := fun w : MixedCoefficientPoint S × ℂ × ℂ =>
          (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p w.1 w.2.1 w.2.2)
        (f := fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n =>
          ((mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2, (Y.clock 0).value y.2,
            (Y.clock 1).value y.2))
        (hJa hc.1 ((mixedComplexLayout C (fun j => (Y.bounded j).value y0.2)).2,
          (Y.clock 0).value y0.2, (Y.clock 1).value y0.2) hbox hH0) hz
    have hHA : AnalyticAt ℂ (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n => mixedDetuning Y c₀ y.2) y0 := by
      unfold mixedDetuning
      exact hcl1.sub (analyticAt_const.mul hcl0)
    have hexp : AnalyticAt ℂ (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n =>
        Complex.exp (-(((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1 : ℂ) *
          mixedDetuning Y c₀ y.2)) y0 :=
      (analyticAt_const.mul hHA).cexp'
    have hclock := analyticAt_clockPart_local Y ν P
      ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p) y0 hθ hθA
    exact (hcoef.mul hexp).mul hclock
  · simp only [if_neg hc]
    exact analyticAt_const

/-- Numerical core of the per-term majorant: the coefficient, exponential and clock factors combine to the
majorant `K' (C₃ + q)^L (1/4)^q` of the base index with inverse power `q`. -/
private theorem term_numeric_core_local (ρ₀ M A0 E Kc B0 mw C3 coefn expn clkn : ℝ) (Ac L P q a cl d : ℕ)
    (hρ₀ : 0 < ρ₀) (hM1 : 1 ≤ M) (hA0 : 0 ≤ A0) (hE : 0 ≤ E) (hKc : 0 ≤ Kc) (hB0 : 0 ≤ B0)
    (hmw0 : 0 ≤ mw) (hmw : mw + (L : ℝ) ≤ C3 + (q : ℝ)) (hC3 : 0 ≤ C3)
    (hcl : cl ≤ a) (ha : a ≤ Ac) (hq1 : q ≤ d) (hq2 : d ≤ q + L)
    (hcoef0 : 0 ≤ coefn) (hcoef : coefn ≤ Kc * (mw + (L : ℝ)) ^ L * (B0 * (1 / ρ₀) ^ q))
    (hexp0 : 0 ≤ expn) (hexp : expn ≤ E)
    (hclk0 : 0 ≤ clkn)
    (hclk : clkn ≤ M * ((max 1 (3 * A0 / 2)) ^ P + (ρ₀ / 4) ^ (d - cl)))
    (hclk_lt : cl < d → clkn ≤ M * (ρ₀ / 4) ^ (d - cl)) :
    coefn * expn * clkn ≤
      Kc * B0 * E * M * ((max 1 (4 / ρ₀)) ^ Ac * (max 1 (ρ₀ / 4)) ^ L +
          ((max 1 (3 * A0 / 2)) ^ P + 1) * (max 1 (4 / ρ₀)) ^ Ac) *
        ((C3 + (q : ℝ)) ^ L * (1 / 4 : ℝ) ^ q) := by
  set Z := (1 / ρ₀) ^ q with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hX : (mw + (L : ℝ)) ^ L ≤ (C3 + (q : ℝ)) ^ L := pow_le_pow_left₀ (by positivity) hmw L
  have hc1 : coefn ≤ Kc * (C3 + (q : ℝ)) ^ L * B0 * Z := by
    have := mul_le_mul_of_nonneg_left hX (mul_nonneg hKc hB0 : 0 ≤ Kc * B0)
    have h2 : Kc * (mw + (L : ℝ)) ^ L * (B0 * Z) ≤ Kc * (C3 + (q : ℝ)) ^ L * (B0 * Z) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hX hKc
    nlinarith [h2, hcoef]
  have hmain : coefn * expn * clkn ≤ (Kc * (C3 + (q : ℝ)) ^ L * B0 * Z) * E * clkn := by
    apply mul_le_mul_of_nonneg_right _ hclk0
    exact mul_le_mul hc1 hexp hexp0 (by positivity)
  have hPre : 0 ≤ Kc * (C3 + (q : ℝ)) ^ L * B0 := by positivity
  set Cs := (max 1 (4 / ρ₀)) ^ Ac * (max 1 (ρ₀ / 4)) ^ L with hCs
  set Q := (max 1 (3 * A0 / 2)) ^ P with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ (le_max_left _ _)
  have hM0 : 0 ≤ M := by linarith
  have hCs0 : 0 ≤ Cs := by positivity
  have hcase : Z * clkn ≤ M * Cs * (1 / 4 : ℝ) ^ q + M * (Q + 1) * (max 1 (4 / ρ₀)) ^ Ac * (1 / 4 : ℝ) ^ q := by
    by_cases hlt : cl < d
    · have hk := hclk_lt hlt
      have hdec := decay_pow_key_local ρ₀ hρ₀ Ac L q cl d (le_trans hcl ha) hq1 hq2 hlt.le
      have hsec : 0 ≤ M * (Q + 1) * (max 1 (4 / ρ₀)) ^ Ac * (1 / 4 : ℝ) ^ q := by positivity
      have hstep : Z * clkn ≤ M * Cs * (1 / 4 : ℝ) ^ q := by
        calc Z * clkn ≤ Z * (M * (ρ₀ / 4) ^ (d - cl)) := mul_le_mul_of_nonneg_left hk hZ0
          _ ≤ Z * (M * (Cs * (ρ₀ / 4) ^ q)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdec hM0) hZ0
          _ = M * Cs * ((1 / ρ₀) ^ q * (ρ₀ / 4) ^ q) := by rw [hZ]; ring
          _ = M * Cs * (1 / 4 : ℝ) ^ q := by rw [inv_pow_decay_local ρ₀ hρ₀ q]
      linarith
    · have hd0 : d - cl = 0 := by omega
      rw [hd0, pow_zero] at hclk
      have hqA : q ≤ Ac := by omega
      have hZle : Z ≤ (max 1 (4 / ρ₀)) ^ Ac * (1 / 4 : ℝ) ^ q := by
        have h1 : Z = (4 / ρ₀) ^ q * (1 / 4 : ℝ) ^ q := by
          rw [hZ, ← mul_pow]
          congr 1
          field_simp
        rw [h1]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc (4 / ρ₀) ^ q ≤ (max 1 (4 / ρ₀)) ^ q := pow_le_pow_left₀ (by positivity) (le_max_right _ _) q
          _ ≤ (max 1 (4 / ρ₀)) ^ Ac := pow_le_pow_right₀ (le_max_left _ _) hqA
      have hfirst : 0 ≤ M * Cs * (1 / 4 : ℝ) ^ q := by positivity
      calc Z * clkn ≤ ((max 1 (4 / ρ₀)) ^ Ac * (1 / 4 : ℝ) ^ q) * clkn :=
            mul_le_mul_of_nonneg_right hZle hclk0
        _ ≤ ((max 1 (4 / ρ₀)) ^ Ac * (1 / 4 : ℝ) ^ q) * (M * ((Q + 1))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            simpa [hQ] using hclk
        _ = M * (Q + 1) * (max 1 (4 / ρ₀)) ^ Ac * (1 / 4 : ℝ) ^ q := by ring
        _ ≤ M * Cs * (1 / 4 : ℝ) ^ q + M * (Q + 1) * (max 1 (4 / ρ₀)) ^ Ac * (1 / 4 : ℝ) ^ q := by
            linarith
  have hfin : (Kc * (C3 + (q : ℝ)) ^ L * B0 * Z) * E * clkn ≤
      Kc * B0 * E * M * (Cs + (Q + 1) * (max 1 (4 / ρ₀)) ^ Ac) * ((C3 + (q : ℝ)) ^ L * (1 / 4 : ℝ) ^ q) := by
    have h1 : (Kc * (C3 + (q : ℝ)) ^ L * B0 * Z) * E * clkn =
        (Kc * (C3 + (q : ℝ)) ^ L * B0 * E) * (Z * clkn) := by ring
    rw [h1]
    calc (Kc * (C3 + (q : ℝ)) ^ L * B0 * E) * (Z * clkn)
        ≤ (Kc * (C3 + (q : ℝ)) ^ L * B0 * E) *
          (M * Cs * (1 / 4 : ℝ) ^ q + M * (Q + 1) * (max 1 (4 / ρ₀)) ^ Ac * (1 / 4 : ℝ) ^ q) :=
          mul_le_mul_of_nonneg_left hcase (by positivity)
      _ = Kc * B0 * E * M * (Cs + (Q + 1) * (max 1 (4 / ρ₀)) ^ Ac) * ((C3 + (q : ℝ)) ^ L * (1 / 4 : ℝ) ^ q) := by
          ring
  exact le_trans hmain hfin

/-- The rate in the second clock of a comparable monomial has modulus at most one. -/
private theorem comparable_rate1_abs_le_local {S : MixedSpec} [Countable (OrderedMixedTree S)] (c₀ : ℝ)
    (n : ℕ) : |((mixedComparableComplexRecipe S c₀).monomial n).rate 1| ≤ 1 := by
  by_cases h : ∃ i, mixedComparableNumbering S c₀ i = n
  · obtain ⟨i, rfl⟩ := h
    rw [mixedComparableRecipe_monomial_numbering_local]
    rcases i with _ | ⟨⟨ν', hν'⟩, a', q'⟩
    · simp only [mixedComparableMonomial, Pi.zero_apply]
      split_ifs <;> simp
    · simp [mixedComparableMonomial]
  · rw [mixedComparableRecipe_monomial_not_range_local c₀ n h]
    simp only [mixedComparableMonomial, Pi.zero_apply]
    split_ifs <;> simp

/-- The cut-off majorant at a comparable index of the charge: it is the weight `φ` of the inverse power. -/
private theorem optMajorant_comparable_eq_local {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (c₀ ν : ℝ) (Ac L : ℕ) (i : MixedComparableIndex S c₀)
    (hcl : (mixedComparableMonomial c₀ i).rate 0 + c₀ * (mixedComparableMonomial c₀ i).rate 1 = ν)
    (ha : (mixedComparableMonomial c₀ i).clockPower 0 ≤ Ac) :
    optMajorant (fun t : mixedTreeChargeSet S c₀ => (t : ℝ) = ν)
        (fun q : ℕ => ((3 + |ν| + (Ac : ℝ) + (L : ℝ)) + (q : ℝ)) ^ L * (1 / 4 : ℝ) ^ q) Ac i =
      ((3 + |ν| + (Ac : ℝ) + (L : ℝ)) + ((mixedComparableMonomial c₀ i).inversePower 0 : ℝ)) ^ L *
        (1 / 4 : ℝ) ^ ((mixedComparableMonomial c₀ i).inversePower 0) := by
  rcases i with _ | ⟨⟨ν', hν'⟩, a', q'⟩
  · simp [optMajorant, mixedComparableMonomial]
  · have hν : ν' = ν := by simpa [mixedComparableMonomial] using hcl
    have ha' : a' ≤ Ac := by simpa [mixedComparableMonomial] using ha
    simp only [optMajorant, mixedComparableMonomial, Matrix.cons_val_zero]
    rw [if_pos ⟨hν, ha'⟩]

/-- Per-term majorant of the charge value: a term of the jet recipe at a point of the charge set is bounded
by a constant times the majorant of its base index, uniformly on the region where the clock slots are bounded
by `M`. -/
private theorem term_majorant_local {S : MixedSpec} [Countable (OrderedMixedTree S)] {m n' k : ℕ}
    {F : FlagSignature m k} {b : Space n'} {D : RealFlagCoordinates F n' b} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {E : FlagChartExtension D} {A : PrimitiveFlagMap (.mixed S C) D}
    (G : MixedTreeCoefficients S) (Y : MixedChartData A E) (word : List (Fin a)) (P Ac : ℕ)
    {c₀ ν ρ₀ Hb M A0 B0 Kc : ℝ} (hρ₀ : 0 < ρ₀) (hHb : 0 < Hb) (hM1 : 1 ≤ M)
    (hA0 : ‖(mixedLeadCoeff A : ℂ)‖ ≤ A0) (hB0 : 0 ≤ B0) (hKc : 0 ≤ Kc)
    (Bbfun : ℕ → ℝ)
    (hBbfun : ∀ n, Bbfun n = (Set.range (mixedComparableNumbering S c₀)).indicator
        (fun n => if ((mixedComparableComplexRecipe S c₀).monomial n).clockPower 0 ≤ Ac then
          B0 * (1 / ρ₀) ^ (((mixedComparableComplexRecipe S c₀).monomial n).inversePower 0) else 0) n)
    (hJ : ∀ p : ℕ, (((mixedComparableComplexRecipe S c₀).monomial (p / 11 ^ word.length)).rate 0 +
          c₀ * ((mixedComparableComplexRecipe S c₀).monomial (p / 11 ^ word.length)).rate 1 = ν) →
        ∀ w : MixedCoefficientPoint S × ℂ × ℂ,
          w.1 ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
            (2 * (mixedTreeSize G).parameterRadius) → ‖w.2.2 - (c₀ : ℂ) * w.2.1‖ < 2 * Hb →
          ‖(MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p w.1 w.2.1 w.2.2‖ ≤
            Kc * (monoWeight ((mixedComparableComplexRecipe S c₀).monomial (p / 11 ^ word.length)) +
              (word.length : ℝ)) ^ word.length * Bbfun (p / 11 ^ word.length))
    (W : ℕ → ℝ) (hW0 : ∀ n, 0 ≤ W n)
    (hW : ∀ i : MixedComparableIndex S c₀, W (mixedComparableNumbering S c₀ i) =
        optMajorant (fun t : mixedTreeChargeSet S c₀ => (t : ℝ) = ν)
          (fun q : ℕ => ((3 + |ν| + (Ac : ℝ) + (word.length : ℝ)) + (q : ℝ)) ^ word.length * (1 / 4 : ℝ) ^ q) Ac i)
    (y : (Fin (P + m + 2) → ℂ) × ComplexSpace n')
    (hzC : (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2 ∈
        mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
          (2 * (mixedTreeSize G).parameterRadius))
    (hH : ‖mixedDetuning Y c₀ y.2‖ < 2 * Hb)
    (hΘ : ‖mixedTheta Y P y‖ ≤ 1 / 2)
    (hσ : ‖y.1 ⟨P + 1, by omega⟩‖ ≤ ρ₀ / 8)
    (hMy : ∀ t : Fin (P + m + 2), t.val ≤ P → ‖y.1 t‖ ≤ M)
    (p : ℕ)
    (hcp : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 0 +
        c₀ * ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1 = ν) :
    ‖(MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p
          (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2
          ((Y.clock 0).value y.2) ((Y.clock 1).value y.2) *
        Complex.exp (-(((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1 : ℂ) *
          mixedDetuning Y c₀ y.2) *
        mixedClockPart Y ν P ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p) y‖ ≤
      (Kc * B0 * Real.exp (2 * Hb) * M *
        ((max 1 (4 / ρ₀)) ^ Ac * (max 1 (ρ₀ / 4)) ^ word.length +
          ((max 1 (3 * A0 / 2)) ^ P + 1) * (max 1 (4 / ρ₀)) ^ Ac)) * W (p / 11 ^ word.length) := by
  classical
  have hR := jet_monomial_rate_local C (mixedComparableComplexRecipe S c₀) word p
  have hrate : ∀ j : Fin 2, ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate j =
      ((mixedComparableComplexRecipe S c₀).monomial (p / 11 ^ word.length)).rate j := fun j => congrFun hR j
  have hPc : ((mixedComparableComplexRecipe S c₀).monomial (p / 11 ^ word.length)).rate 0 +
      c₀ * ((mixedComparableComplexRecipe S c₀).monomial (p / 11 ^ word.length)).rate 1 = ν := by
    rw [← hrate 0, ← hrate 1]
    exact hcp
  have hcoef := hJ p hPc ((mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2,
    (Y.clock 0).value y.2, (Y.clock 1).value y.2) hzC hH
  have hr1 : |((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1| ≤ 1 := by
    rw [hrate 1]
    exact comparable_rate1_abs_le_local c₀ _
  have hexp := norm_exp_rate_le_local _ hr1 (mixedDetuning Y c₀ y.2) (2 * Hb) hH.le
  have hjc := jet_monomial_clock_inverse_local C (mixedComparableComplexRecipe S c₀) word p
  have hσ2 : 2 * (ρ₀ / 8) = ρ₀ / 4 := by ring
  have hσ0 : (0 : ℝ) ≤ ρ₀ / 8 := div_nonneg hρ₀.le (by norm_num)
  have hclk := norm_mixedClockPart_le_local Y ν P
    ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p) y hM1 hσ0 hA0 hΘ hσ hMy
  rw [hσ2] at hclk
  have hclk_lt : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).clockPower 0 <
      ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inversePower 0 →
      ‖mixedClockPart Y ν P ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p) y‖ ≤
        M * (ρ₀ / 4) ^ (((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inversePower 0 -
          ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).clockPower 0) := by
    intro hlt
    have h := norm_mixedClockPart_le_lt_local Y ν P
      ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p) y hM1 hσ0 hΘ hσ hMy hlt
    rw [hσ2] at h
    exact h
  generalize hn : p / 11 ^ word.length = n at *
  have hK0 : 0 ≤ Kc * B0 * Real.exp (2 * Hb) * M *
      ((max 1 (4 / ρ₀)) ^ Ac * (max 1 (ρ₀ / 4)) ^ word.length +
          ((max 1 (3 * A0 / 2)) ^ P + 1) * (max 1 (4 / ρ₀)) ^ Ac) := by
    have h1 : (0 : ℝ) ≤ max 1 (4 / ρ₀) := le_max_of_le_left zero_le_one
    have h2 : (0 : ℝ) ≤ max 1 (ρ₀ / 4) := le_max_of_le_left zero_le_one
    have h3 : (0 : ℝ) ≤ max 1 (3 * A0 / 2) := le_max_of_le_left zero_le_one
    have hM0 : 0 ≤ M := by linarith
    apply mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hKc hB0) (Real.exp_pos _).le) hM0)
    exact add_nonneg (mul_nonneg (pow_nonneg h1 _) (pow_nonneg h2 _))
      (mul_nonneg (add_nonneg (pow_nonneg h3 _) zero_le_one) (pow_nonneg h1 _))
  by_cases hr : n ∈ Set.range (mixedComparableNumbering S c₀)
  · obtain ⟨i, hi⟩ := hr
    subst hi
    rw [hBbfun, Set.indicator_apply, if_pos (Set.mem_range_self i)] at hcoef
    simp only [mixedComparableRecipe_monomial_numbering_local] at hcoef hPc hjc ⊢
    by_cases ha : (mixedComparableMonomial c₀ i).clockPower 0 ≤ Ac
    · rw [if_pos ha] at hcoef
      have hWn := hW i
      rw [optMajorant_comparable_eq_local c₀ ν Ac word.length i hPc ha] at hWn
      have hmw := monoWeight_comparable_base_local c₀ ν Ac i hPc ha
      have hcore := term_numeric_core_local ρ₀ M A0 (Real.exp (2 * Hb)) Kc B0
        (monoWeight (mixedComparableMonomial c₀ i)) (3 + |ν| + (Ac : ℝ) + (word.length : ℝ))
        ‖(MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p
          (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2
          ((Y.clock 0).value y.2) ((Y.clock 1).value y.2)‖
        ‖Complex.exp (-(((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1 : ℂ) *
          mixedDetuning Y c₀ y.2)‖
        ‖mixedClockPart Y ν P ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p) y‖
        Ac word.length P ((mixedComparableMonomial c₀ i).inversePower 0) ((mixedComparableMonomial c₀ i).clockPower 0)
        (((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).clockPower 0)
        (((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inversePower 0)
        hρ₀ hM1 (le_trans (norm_nonneg _) hA0) (Real.exp_pos _).le hKc hB0 (monoWeight_nonneg_local _)
        (by linarith [hmw]) (by positivity) hjc.1 ha hjc.2.1 hjc.2.2 (norm_nonneg _) hcoef (norm_nonneg _)
        hexp (norm_nonneg _) hclk (fun hlt => hclk_lt hlt)
      rw [norm_mul, norm_mul, hWn]
      exact hcore
    · rw [if_neg ha, mul_zero] at hcoef
      have hz : ‖(MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p
          (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2
          ((Y.clock 0).value y.2) ((Y.clock 1).value y.2)‖ = 0 :=
        le_antisymm (by simpa using hcoef) (norm_nonneg _)
      rw [norm_mul, norm_mul, hz, zero_mul, zero_mul]
      exact mul_nonneg hK0 (hW0 _)
  · rw [hBbfun, Set.indicator_apply, if_neg hr] at hcoef
    have hz : ‖(MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p
        (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2
        ((Y.clock 0).value y.2) ((Y.clock 1).value y.2)‖ = 0 :=
      le_antisymm (by simpa using hcoef) (norm_nonneg _)
    rw [norm_mul, norm_mul, hz, zero_mul, zero_mul]
    exact mul_nonneg hK0 (hW0 _)

/-- Base facts of the comparable recipe on the four-fraction box and the detuning ball: the slopes
vanish, the coefficients of the terms of the charge `ν` are holomorphic there, and they are bounded by
`(C_free + K₁ K Σ) (1/ρ₀)^q`, with `q` the inverse power of the term and `Σ` the total majorant. -/
private theorem comparable_base_facts_local {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (G : MixedTreeCoefficients S) (c₀ ν Hb ρ₀ K₁ : ℝ) (hHb : 0 < Hb) (hρ₀ : 0 < ρ₀) (hK₁ : 0 ≤ K₁)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (hc₀ : 0 ≤ c₀)
    (hA : ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ → ∀ q : ℕ,
      AnalyticOnNhd ℂ (mixedClusterCoefficient T.cost c₀ ν q) (Metric.ball 0 (4 * Hb)))
    (hB : ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ → ∀ q : ℕ,
      ∀ H ∈ Metric.ball (0 : ℂ) (4 * Hb),
        ‖mixedClusterCoefficient T.cost c₀ ν q H‖ ≤
          K₁ * (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) /
            (T.eventCount.factorial : ℝ)) / ρ₀ ^ q) :
    (∀ n, ((mixedComparableComplexRecipe S c₀).monomial n).slope = 0) ∧
    (∀ n, ((mixedComparableComplexRecipe S c₀).monomial n).rate 0 +
        c₀ * ((mixedComparableComplexRecipe S c₀).monomial n).rate 1 = ν →
      AnalyticOnNhd ℂ
        (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
          (mixedComparableComplexRecipe S c₀).coefficient n w.1 w.2.1 w.2.2)
        {w : MixedCoefficientPoint S × ℂ × ℂ |
          w.1 ∈ mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude) (4 * (mixedTreeSize G).inputRadius)
            (4 * (mixedTreeSize G).parameterRadius) ∧ ‖w.2.2 - (c₀ : ℂ) * w.2.1‖ < 4 * Hb}) ∧
    (∀ n, ((mixedComparableComplexRecipe S c₀).monomial n).rate 0 +
        c₀ * ((mixedComparableComplexRecipe S c₀).monomial n).rate 1 = ν →
      ∀ w ∈ {w : MixedCoefficientPoint S × ℂ × ℂ |
          w.1 ∈ mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude) (4 * (mixedTreeSize G).inputRadius)
            (4 * (mixedTreeSize G).parameterRadius) ∧ ‖w.2.2 - (c₀ : ℂ) * w.2.1‖ < 4 * Hb},
        ‖(mixedComparableComplexRecipe S c₀).coefficient n w.1 w.2.1 w.2.2‖ ≤
          (Set.range (mixedComparableNumbering S c₀)).indicator
            (fun m => if ((mixedComparableComplexRecipe S c₀).monomial m).clockPower 0 ≤
                ⌈2 * ν / S.fastLower⌉₊ then
              ((‖(S.stateCenter : ℂ)‖ + 4 * (mixedTreeSize G).inputRadius) +
                  K₁ * mixedContourBase (mixedRoomData S) *
                    ∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ)) *
                (1 / ρ₀) ^ ((mixedComparableComplexRecipe S c₀).monomial m).inversePower 0
            else 0) n) := by
  classical
  have hK1 : 1 ≤ mixedContourBase (mixedRoomData S) := one_le_mixedContourBase _
  have hK0 : 0 ≤ mixedContourBase (mixedRoomData S) := by linarith
  have hHs : HasSum (fun T : OrderedMixedTree S => G.majorant T / (T.eventCount.factorial : ℝ))
      (∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ)) :=
    G.summable.hasSum
  have hSumnn : 0 ≤ ∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ) :=
    tsum_nonneg fun T => div_nonneg (G.majorant_nonnegative T) (Nat.cast_nonneg _)
  have hin : 0 ≤ (mixedTreeSize G).inputRadius := (mixedTreeSize G).input_positive.le
  have hCfree : 0 ≤ ‖(S.stateCenter : ℂ)‖ + 4 * (mixedTreeSize G).inputRadius := by positivity
  have hBnn : 0 ≤ K₁ * mixedContourBase (mixedRoomData S) *
      ∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ) :=
    mul_nonneg (mul_nonneg hK₁ hK0) hSumnn
  -- the tree sums are bounded on the base region
  have htree_bd : ∀ (a' q' : ℕ) (x : MixedCoefficientPoint S) (H : ℂ),
      x ∈ mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude) (4 * (mixedTreeSize G).inputRadius)
        (4 * (mixedTreeSize G).parameterRadius) → H ∈ Metric.ball (0 : ℂ) (4 * Hb) →
      ‖mixedTreeClusterSum c₀ ν a' q' x H‖ ≤
        K₁ * mixedContourBase (mixedRoomData S) *
          (∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ)) * (1 / ρ₀) ^ q' := by
    intro a' q' x H hx hH
    have hs : HasSum (fun T : OrderedMixedTree S =>
        K₁ * mixedContourBase (mixedRoomData S) / ρ₀ ^ q' *
          (G.majorant T / (T.eventCount.factorial : ℝ)))
        (K₁ * mixedContourBase (mixedRoomData S) / ρ₀ ^ q' *
          ∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ)) :=
      hHs.mul_left _
    have hterm : ∀ T : OrderedMixedTree S,
        ‖(if ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a' + 1 then
          T.weight x * mixedClusterCoefficient T.cost c₀ ν q' H else 0)‖ ≤
        K₁ * mixedContourBase (mixedRoomData S) / ρ₀ ^ q' *
          (G.majorant T / (T.eventCount.factorial : ℝ)) := by
      intro T
      by_cases hc : ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a' + 1
      · rw [if_pos hc]
        exact mixedTree_clusterProduct_bound_local G T q' hK₁ hρ₀ x hx H (hB T hc.1 q' H hH)
      · rw [if_neg hc, norm_zero]
        exact mul_nonneg (div_nonneg (mul_nonneg hK₁ hK0) (pow_nonneg hρ₀.le q'))
          (div_nonneg (G.majorant_nonnegative T) (Nat.cast_nonneg _))
    have hsum := tsum_of_norm_bounded hs hterm
    unfold mixedTreeClusterSum
    refine le_trans hsum (le_of_eq ?_)
    ring
  -- the free coordinate and the tree coefficients are analytic on the base region
  refine ⟨?_, ?_, ?_⟩
  · intro n
    by_cases h : ∃ i, mixedComparableNumbering S c₀ i = n
    · obtain ⟨i, rfl⟩ := h
      rw [mixedComparableRecipe_monomial_numbering_local]
      rcases i with _ | ⟨⟨ν', hν'⟩, a', q'⟩ <;> simp [mixedComparableMonomial]
    · rw [mixedComparableRecipe_monomial_not_range_local c₀ n h]
      simp [mixedComparableMonomial]
  · intro n hn
    by_cases h : ∃ i, mixedComparableNumbering S c₀ i = n
    · obtain ⟨i, rfl⟩ := h
      rw [mixedComparableRecipe_monomial_numbering_local] at hn
      rw [mixedComparableRecipe_coefficient_numbering_local c₀ i]
      rcases i with _ | ⟨⟨ν', hν'⟩, a', q'⟩
      · exact (analyticOnNhd_free_coordinate_local _).mono (Set.subset_univ _)
      · dsimp only
        unfold mixedTreeClusterSum
        have hνeq : ν' = ν := by simpa [mixedComparableMonomial] using hn
        have hA' : ∀ T : OrderedMixedTree S, ν' ∈ mixedMainCharges T.cost c₀ →
            AnalyticOnNhd ℂ (mixedClusterCoefficient T.cost c₀ ν' q') (Metric.ball 0 (4 * Hb)) := by
          intro T hT
          rw [hνeq] at hT ⊢
          exact hA T hT q'
        have hB' : ∀ T : OrderedMixedTree S, ν' ∈ mixedMainCharges T.cost c₀ →
            ∀ H ∈ Metric.ball (0 : ℂ) (4 * Hb),
              ‖mixedClusterCoefficient T.cost c₀ ν' q' H‖ ≤
                K₁ * (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) /
                  (T.eventCount.factorial : ℝ)) / ρ₀ ^ q' := by
          intro T hT H hH
          rw [hνeq] at hT ⊢
          exact hB T hT q' H hH
        have hbig := mixedTreeClusterSum_analyticOn_local G a' q' hK₁ hρ₀ hA' hB'
        obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : (MixedCoefficientPoint S × ℂ × ℂ) →L[ℂ] (MixedCoefficientPoint S × ℂ),
            Ψ = (ContinuousLinearMap.fst ℂ (MixedCoefficientPoint S) (ℂ × ℂ)).prod
              ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ (MixedCoefficientPoint S) (ℂ × ℂ)) -
                (c₀ : ℂ) • (ContinuousLinearMap.fst ℂ ℂ ℂ).comp
                  (ContinuousLinearMap.snd ℂ (MixedCoefficientPoint S) (ℂ × ℂ))) := ⟨_, rfl⟩
        have hΨw : ∀ w : MixedCoefficientPoint S × ℂ × ℂ, Ψ w = (w.1, w.2.2 - (c₀ : ℂ) * w.2.1) := by
          intro w
          rw [hΨdef]
          simp
        have hΨan : AnalyticOnNhd ℂ Ψ
            {w : MixedCoefficientPoint S × ℂ × ℂ |
              w.1 ∈ mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude) (4 * (mixedTreeSize G).inputRadius)
                (4 * (mixedTreeSize G).parameterRadius) ∧ ‖w.2.2 - (c₀ : ℂ) * w.2.1‖ < 4 * Hb} :=
          (Ψ.analyticOnNhd Set.univ).mono (Set.subset_univ _)
        have hcomp := hbig.comp hΨan (fun w hw => by
          rw [hΨw]
          exact ⟨hw.1, Metric.mem_ball.2 (by rw [dist_zero_right]; exact hw.2)⟩)
        have hfun : ((fun z : MixedCoefficientPoint S × ℂ =>
              ∑' T : OrderedMixedTree S, (if ν' ∈ mixedMainCharges T.cost c₀ ∧
                  (mixedCollisionCluster T.cost c₀ ν').card = a' + 1 then
                T.weight z.1 * mixedClusterCoefficient T.cost c₀ ν' q' z.2 else 0)) ∘ Ψ) =
            fun w : MixedCoefficientPoint S × ℂ × ℂ => ∑' T : OrderedMixedTree S,
              (if ν' ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν').card = a' + 1 then
                T.weight w.1 * mixedClusterCoefficient T.cost c₀ ν' q' (w.2.2 - (c₀ : ℂ) * w.2.1) else 0) := by
          funext w
          simp only [Function.comp_apply, hΨw]
        rw [hfun] at hcomp
        exact hcomp
    · rw [mixedComparableRecipe_coefficient_not_range_local c₀ n h]
      exact analyticOnNhd_const.mono (Set.subset_univ _)
  · intro n hn w hw
    by_cases h : ∃ i, mixedComparableNumbering S c₀ i = n
    · obtain ⟨i, rfl⟩ := h
      rw [Set.indicator_of_mem (Set.mem_range_self i)]
      rw [mixedComparableRecipe_monomial_numbering_local] at hn ⊢
      rw [mixedComparableRecipe_coefficient_numbering_local c₀ i]
      rcases i with _ | ⟨⟨ν', hν'⟩, a', q'⟩
      · rw [if_pos (by simp [mixedComparableMonomial])]
        simp only [mixedComparableMonomial, Matrix.cons_val_zero, Pi.zero_apply, pow_zero, mul_one]
        show ‖w.1.2.2.1‖ ≤ _
        obtain ⟨_, _, h3, _⟩ := hw.1
        have h1 : ‖w.1.2.2.1‖ ≤ ‖w.1.2.2.1 - (S.stateCenter : ℂ)‖ + ‖(S.stateCenter : ℂ)‖ := by
          have := norm_add_le (w.1.2.2.1 - (S.stateCenter : ℂ)) (S.stateCenter : ℂ)
          simpa using this
        linarith [hBnn]
      · have hνeq : ν' = ν := by simpa [mixedComparableMonomial] using hn
        by_cases ha : a' ≤ ⌈2 * ν / S.fastLower⌉₊
        · rw [if_pos (by simpa [mixedComparableMonomial] using ha)]
          simp only [mixedComparableMonomial, Matrix.cons_val_zero]
          show ‖mixedTreeClusterSum c₀ ν' a' q' w.1 (w.2.2 - (c₀ : ℂ) * w.2.1)‖ ≤ _
          rw [hνeq]
          have hb := htree_bd a' q' w.1 (w.2.2 - (c₀ : ℂ) * w.2.1) hw.1
            (Metric.mem_ball.2 (by rw [dist_zero_right]; exact hw.2))
          have hpq : 0 ≤ (1 / ρ₀) ^ q' := pow_nonneg (div_nonneg zero_le_one hρ₀.le) _
          nlinarith [mul_nonneg hCfree hpq]
        · have hz : mixedTreeClusterSum c₀ ν' a' q' w.1 (w.2.2 - (c₀ : ℂ) * w.2.1) = 0 := by
            unfold mixedTreeClusterSum
            have hzero : ∀ T : OrderedMixedTree S,
                (if ν' ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν').card = a' + 1 then
                  T.weight w.1 * mixedClusterCoefficient T.cost c₀ ν' q' (w.2.2 - (c₀ : ℂ) * w.2.1)
                else 0) = 0 := by
              intro T
              rw [if_neg]
              rintro ⟨_, hc⟩
              have hcard := mixedCollisionCluster_card_le_local hrates hfast hc₀ T ν'
              rw [hc] at hcard
              have : ⌈2 * ν' / S.fastLower⌉₊ = ⌈2 * ν / S.fastLower⌉₊ := by rw [hνeq]
              omega
            simp only [hzero, tsum_zero]
          rw [if_neg (by simpa [mixedComparableMonomial] using ha)]
          simp only [mixedComparableMonomial, Matrix.cons_val_zero]
          show ‖mixedTreeClusterSum c₀ ν' a' q' w.1 (w.2.2 - (c₀ : ℂ) * w.2.1)‖ ≤ _
          rw [hz, norm_zero]
    · have hnot : n ∉ Set.range (mixedComparableNumbering S c₀) := fun hm => h hm
      rw [mixedComparableRecipe_coefficient_not_range_local c₀ n h, Set.indicator_apply, if_neg hnot]
      simp

/-- Setup of the summands on the wide room: a summable majorant `W` of the base indices and a constant `KB`
with `‖summand_p y‖ ≤ KB · M · W(p / 11^L)` whenever the clock slots of `y` are bounded by `M ≥ 1`. -/
theorem chargeSummand_setup_local {S : MixedSpec} [Countable (OrderedMixedTree S)] {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {E : FlagChartExtension D} {A : PrimitiveFlagMap (.mixed S C) D}
    (G : MixedTreeCoefficients S) (Y : MixedChartData A E) (word : List (Fin a))
    {c₀ ν : ℝ} (hν : 0 ≤ ν) {Hb ρ₀ K₁ : ℝ} (hHb : 0 < Hb) (hρ₀ : 0 < ρ₀) (hK₁ : 0 ≤ K₁) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (hcl : ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ → ∀ q : ℕ,
      AnalyticOnNhd ℂ (mixedClusterCoefficient T.cost c₀ ν q) (Metric.ball 0 (4 * Hb)) ∧
        ∀ H ∈ Metric.ball (0 : ℂ) (4 * Hb), ‖mixedClusterCoefficient T.cost c₀ ν q H‖ ≤
          K₁ * (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) /
            (T.eventCount.factorial : ℝ)) / ρ₀ ^ q) (P : ℕ) :
    ∃ KB : ℝ, 0 ≤ KB ∧ ∃ W : ℕ → ℝ, (∀ n, 0 ≤ W n) ∧ Summable (fun p : ℕ => W (p / 11 ^ word.length)) ∧
      (∀ p : ℕ, ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 0 +
          c₀ * ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1 = ν →
        ∀ w : MixedCoefficientPoint S × ℂ × ℂ,
          w.1 ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
            (2 * (mixedTreeSize G).parameterRadius) → ‖w.2.2 - (c₀ : ℂ) * w.2.1‖ < 2 * Hb →
          AnalyticAt ℂ (fun w' : MixedCoefficientPoint S × ℂ × ℂ =>
            (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p w'.1 w'.2.1 w'.2.2) w) ∧
      (∀ M : ℝ, 1 ≤ M → ∀ y ∈ mixedWideRoom G Y c₀ P (ρ₀ / 16) Hb,
        (∀ t : Fin (P + m + 2), t.val ≤ P → ‖y.1 t‖ ≤ M) → ∀ p : ℕ,
          ‖mixedChargeSummand Y (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν P p y‖ ≤
            KB * M * W (p / 11 ^ word.length)) := by
  have hc0 : 0 ≤ c₀ := hc₀.le
  obtain ⟨hs0, hbase_an, hbb⟩ := comparable_base_facts_local G c₀ ν Hb ρ₀ K₁ hHb hρ₀ hK₁ hrates hfast hc0
    (fun T hT q => (hcl T hT q).1) (fun T hT q => (hcl T hT q).2)
  have hamp := (mixedTreeSize G).amplitude_positive
  have hI := (mixedTreeSize G).input_positive
  have hP' := (mixedTreeSize G).parameter_positive
  have hR : 0 < min (min (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius))
      (min (2 * (mixedTreeSize G).parameterRadius) (2 * Hb / (1 + c₀))) :=
    lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (div_pos (by linarith) (by linarith)))
  obtain ⟨Λ, hΛ0, hΛ⟩ : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ j : Fin a,
      |(C.layout (Pi.single j 1)).1| + |(C.layout (Pi.single j 1)).2.1| +
        ‖(mixedDirection (C.layout (Pi.single j 1))).2‖ ≤ Λ :=
    ⟨∑ j : Fin a, (|(C.layout (Pi.single j 1)).1| + |(C.layout (Pi.single j 1)).2.1| +
        ‖(mixedDirection (C.layout (Pi.single j 1))).2‖),
      Finset.sum_nonneg (fun j _ => by positivity),
      fun j => Finset.single_le_sum (f := fun j : Fin a => |(C.layout (Pi.single j 1)).1| +
        |(C.layout (Pi.single j 1)).2.1| + ‖(mixedDirection (C.layout (Pi.single j 1))).2‖)
        (fun j _ => by positivity) (Finset.mem_univ j)⟩
  obtain ⟨Kc, hKc, hjet⟩ := jet_coef_bound_local C (mixedComparableComplexRecipe S c₀)
    {w : MixedCoefficientPoint S × ℂ × ℂ | w.1 ∈ mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude)
      (4 * (mixedTreeSize G).inputRadius) (4 * (mixedTreeSize G).parameterRadius) ∧
      ‖w.2.2 - (c₀ : ℂ) * w.2.1‖ < 4 * Hb}
    {w : MixedCoefficientPoint S × ℂ × ℂ | w.1 ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
      (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius) ∧
      ‖w.2.2 - (c₀ : ℂ) * w.2.1‖ < 2 * Hb}
    _ Λ hR hΛ0 hΛ hs0 (ball_center_subset_local c₀ (mixedTreeSize G).amplitude (mixedTreeSize G).inputRadius
      (mixedTreeSize G).parameterRadius Hb hc0)
    (fun n => ((mixedComparableComplexRecipe S c₀).monomial n).rate 0 +
      c₀ * ((mixedComparableComplexRecipe S c₀).monomial n).rate 1 = ν)
    hbase_an
    (fun n => (Set.range (mixedComparableNumbering S c₀)).indicator
      (fun m => if ((mixedComparableComplexRecipe S c₀).monomial m).clockPower 0 ≤ ⌈2 * ν / S.fastLower⌉₊ then
        ((‖(S.stateCenter : ℂ)‖ + 4 * (mixedTreeSize G).inputRadius) +
          K₁ * mixedContourBase (mixedRoomData S) *
            ∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ)) *
          (1 / ρ₀) ^ ((mixedComparableComplexRecipe S c₀).monomial m).inversePower 0
      else 0) n)
    hbb word.length

  have hB0nn : 0 ≤ ((‖(S.stateCenter : ℂ)‖ + 4 * (mixedTreeSize G).inputRadius) + K₁ * mixedContourBase (mixedRoomData S) * ∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ)) := by
    have h1 : 0 ≤ ∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ) :=
      tsum_nonneg (fun T => div_nonneg (G.majorant_nonnegative T) (Nat.cast_nonneg _))
    have h2 : 0 ≤ mixedContourBase (mixedRoomData S) := by
      linarith [one_le_mixedContourBase (mixedRoomData S)]
    have h3 : 0 ≤ ‖(S.stateCenter : ℂ)‖ + 4 * (mixedTreeSize G).inputRadius := by positivity
    exact add_nonneg h3 (mul_nonneg (mul_nonneg hK₁ h2) h1)
  obtain ⟨W, hW0, hWsum, hW⟩ := exists_numbering_majorant_local (S := S) c₀ ν
    (fun q : ℕ => ((3 + |ν| + ((⌈2 * ν / S.fastLower⌉₊ : ℕ) : ℝ) + (word.length : ℝ)) + (q : ℝ)) ^ word.length * (1 / 4 : ℝ) ^ q)
    (fun q => by positivity)
    (summable_shift_poly_local word.length (3 + |ν| + ((⌈2 * ν / S.fastLower⌉₊ : ℕ) : ℝ) + (word.length : ℝ))
      (by positivity)) ⌈2 * ν / S.fastLower⌉₊
  have hWsum' : Summable (fun p : ℕ => W (p / 11 ^ word.length)) :=
    summable_nat_div_local W hW0 hWsum (11 ^ word.length) (by positivity)
  have hJ : ∀ p : ℕ, ((mixedComparableComplexRecipe S c₀).monomial (p / 11 ^ word.length)).rate 0 +
      c₀ * ((mixedComparableComplexRecipe S c₀).monomial (p / 11 ^ word.length)).rate 1 = ν →
      ∀ w : MixedCoefficientPoint S × ℂ × ℂ,
        w.1 ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
          (2 * (mixedTreeSize G).parameterRadius) → ‖w.2.2 - (c₀ : ℂ) * w.2.1‖ < 2 * Hb →
        ‖(MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p w.1 w.2.1 w.2.2‖ ≤
          Kc * (monoWeight ((mixedComparableComplexRecipe S c₀).monomial (p / 11 ^ word.length)) +
            (word.length : ℝ)) ^ word.length * (fun n => (Set.range (mixedComparableNumbering S c₀)).indicator
      (fun m => if ((mixedComparableComplexRecipe S c₀).monomial m).clockPower 0 ≤ ⌈2 * ν / S.fastLower⌉₊ then
        ((‖(S.stateCenter : ℂ)‖ + 4 * (mixedTreeSize G).inputRadius) + K₁ * mixedContourBase (mixedRoomData S) * ∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ)) * (1 / ρ₀) ^ ((mixedComparableComplexRecipe S c₀).monomial m).inversePower 0
      else 0) n) (p / 11 ^ word.length) := by
    intro p hPc w hw hH
    exact (hjet word rfl p hPc w ⟨hw, hH⟩).2 w (Metric.mem_ball_self (div_pos hR (by positivity)))
  have hKB0 : 0 ≤ (Kc * ((‖(S.stateCenter : ℂ)‖ + 4 * (mixedTreeSize G).inputRadius) + K₁ * mixedContourBase (mixedRoomData S) * ∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ)) * Real.exp (2 * Hb) * ((max 1 (4 / ρ₀)) ^ ⌈2 * ν / S.fastLower⌉₊ * (max 1 (ρ₀ / 4)) ^ word.length +
        ((max 1 (3 * ‖(mixedLeadCoeff A : ℂ)‖ / 2)) ^ P + 1) * (max 1 (4 / ρ₀)) ^ ⌈2 * ν / S.fastLower⌉₊)) := by
    have h1 : (0 : ℝ) ≤ max 1 (4 / ρ₀) := le_max_of_le_left zero_le_one
    have h2 : (0 : ℝ) ≤ max 1 (ρ₀ / 4) := le_max_of_le_left zero_le_one
    have h3 : (0 : ℝ) ≤ max 1 (3 * ‖(mixedLeadCoeff A : ℂ)‖ / 2) := le_max_of_le_left zero_le_one
    exact mul_nonneg (mul_nonneg (mul_nonneg hKc hB0nn) (Real.exp_pos _).le)
      (add_nonneg (mul_nonneg (pow_nonneg h1 _) (pow_nonneg h2 _))
        (mul_nonneg (add_nonneg (pow_nonneg h3 _) zero_le_one) (pow_nonneg h1 _)))
  refine ⟨(Kc * ((‖(S.stateCenter : ℂ)‖ + 4 * (mixedTreeSize G).inputRadius) + K₁ * mixedContourBase (mixedRoomData S) * ∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ)) * Real.exp (2 * Hb) * ((max 1 (4 / ρ₀)) ^ ⌈2 * ν / S.fastLower⌉₊ * (max 1 (ρ₀ / 4)) ^ word.length +
        ((max 1 (3 * ‖(mixedLeadCoeff A : ℂ)‖ / 2)) ^ P + 1) * (max 1 (4 / ρ₀)) ^ ⌈2 * ν / S.fastLower⌉₊)), hKB0, W, hW0, hWsum', ?_, ?_⟩
  · intro p hclass w hw hH
    have hPc := jet_class_base_local C c₀ ν word p hclass
    exact (hjet word rfl p hPc w ⟨hw, hH⟩).1 w (Metric.mem_ball_self (div_pos hR (by positivity)))
  · intro M hM y hy hyM p
    obtain ⟨hmem, hbox, hΘ, hσ0, hH⟩ := hy
    unfold mixedChargeSummand
    split_ifs with hc
    · have hterm := term_majorant_local G Y word P ⌈2 * ν / S.fastLower⌉₊ hρ₀ hHb hM (le_refl _) hB0nn hKc (fun n => (Set.range (mixedComparableNumbering S c₀)).indicator
      (fun m => if ((mixedComparableComplexRecipe S c₀).monomial m).clockPower 0 ≤ ⌈2 * ν / S.fastLower⌉₊ then
        ((‖(S.stateCenter : ℂ)‖ + 4 * (mixedTreeSize G).inputRadius) + K₁ * mixedContourBase (mixedRoomData S) * ∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ)) * (1 / ρ₀) ^ ((mixedComparableComplexRecipe S c₀).monomial m).inversePower 0
      else 0) n)
        (fun n => rfl) hJ W hW0 hW y hbox hH hΘ.le (by linarith [hσ0]) hyM p hc.1
      exact le_of_le_of_eq hterm (by ring)
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg hKB0 (by linarith)) (hW0 _)
  

/-- Analyticity of the charge value of the jet recipe on the wide room. -/
theorem mixedChargeValue_analyticOn_big {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {E : FlagChartExtension D} (G : MixedTreeCoefficients S)
    {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (word : List (Fin a))
    {c₀ ν : ℝ} (hν : 0 ≤ ν) {Hb ρ₀ K₁ : ℝ} (hHb : 0 < Hb) (hρ₀ : 0 < ρ₀) (hK₁ : 0 ≤ K₁) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (hcl : ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ → ∀ q : ℕ,
      AnalyticOnNhd ℂ (mixedClusterCoefficient T.cost c₀ ν q) (Metric.ball 0 (4 * Hb)) ∧
        ∀ H ∈ Metric.ball (0 : ℂ) (4 * Hb), ‖mixedClusterCoefficient T.cost c₀ ν q H‖ ≤
          K₁ * (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) /
            (T.eventCount.factorial : ℝ)) / ρ₀ ^ q)
    (P : ℕ) :
    AnalyticOnNhd ℂ (mixedRecipeChargeValue Y (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀))
      c₀ ν P) (mixedWideRoom G Y c₀ P (ρ₀ / 16) Hb) := by
  obtain ⟨KB, hKB0, W, hW0, hWsum, hA, hbound⟩ :=
    chargeSummand_setup_local G Y word hν hHb hρ₀ hK₁ hc₀ hrates hfast hcl P
  intro y0 hy0
  obtain ⟨M, hM1, hMy⟩ := exists_clockBound_local P y0
  have hUopen : IsOpen (mixedWideRoom G Y c₀ P (ρ₀ / 16) Hb ∩
      {y : (Fin (P + m + 2) → ℂ) × ComplexSpace n | ∀ t : Fin (P + m + 2), t.val ≤ P → ‖y.1 t‖ < M}) :=
    (isOpen_mixedWideRoom_local G Y c₀ P (ρ₀ / 16) Hb).inter (isOpen_clockBound_local P M)
  have hsum : AnalyticOnNhd ℂ (fun y => ∑' p : ℕ, mixedChargeSummand Y
      (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν P p y)
      (mixedWideRoom G Y c₀ P (ρ₀ / 16) Hb ∩
        {y : (Fin (P + m + 2) → ℂ) × ComplexSpace n | ∀ t : Fin (P + m + 2), t.val ≤ P → ‖y.1 t‖ < M}) := by
    refine analyticOnNhd_tsum_countable_local hUopen (f := fun p y => mixedChargeSummand Y
      (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν P p y)
      (fun p z hz => analyticAt_chargeSummand_local G Y word c₀ ν ρ₀ Hb hρ₀ P p z hz.1 (hA p))
      (b := fun p : ℕ => KB * M * W (p / 11 ^ word.length)) (hWsum.mul_left (KB * M)) ?_
    intro p z hz
    exact hbound M hM1 z hz.1 (fun t ht => (hz.2 t ht).le) p
  have hcongr := analyticOnNhd_congr_local hUopen hsum (fun u _ =>
    (mixedRecipeChargeValue_eq_tsum_local Y _ c₀ ν P u).symm)
  exact hcongr y0 ⟨hy0, hMy⟩

/-- Boundedness of the charge value on the wide room, for clock slots of modulus at most one. -/
private theorem mixedChargeValue_bounded_wide {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {E : FlagChartExtension D} (G : MixedTreeCoefficients S)
    {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (word : List (Fin a))
    {c₀ ν : ℝ} (hν : 0 ≤ ν) {Hb ρ₀ K₁ : ℝ} (hHb : 0 < Hb) (hρ₀ : 0 < ρ₀) (hK₁ : 0 ≤ K₁) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (hcl : ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ → ∀ q : ℕ,
      AnalyticOnNhd ℂ (mixedClusterCoefficient T.cost c₀ ν q) (Metric.ball 0 (4 * Hb)) ∧
        ∀ H ∈ Metric.ball (0 : ℂ) (4 * Hb), ‖mixedClusterCoefficient T.cost c₀ ν q H‖ ≤
          K₁ * (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) /
            (T.eventCount.factorial : ℝ)) / ρ₀ ^ q)
    (P : ℕ) :
    ∃ M : ℝ, ∀ y ∈ mixedWideRoom G Y c₀ P (ρ₀ / 16) Hb,
      (∀ t : Fin (P + m + 2), t.val ≤ P → ‖y.1 t‖ ≤ 1) →
        ‖mixedRecipeChargeValue Y (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀))
          c₀ ν P y‖ ≤ M := by
  obtain ⟨KB, hKB0, W, hW0, hWsum, _, hbound⟩ :=
    chargeSummand_setup_local G Y word hν hHb hρ₀ hK₁ hc₀ hrates hfast hcl P
  have hg : HasSum (fun p : ℕ => KB * 1 * W (p / 11 ^ word.length))
      (∑' p : ℕ, KB * 1 * W (p / 11 ^ word.length)) :=
    ((hWsum.mul_left (KB * 1)).hasSum)
  refine ⟨∑' p : ℕ, KB * 1 * W (p / 11 ^ word.length), fun y hy hy1 => ?_⟩
  rw [mixedRecipeChargeValue_eq_tsum_local]
  exact tsum_of_norm_bounded hg (fun p => hbound 1 le_rfl y hy hy1 p)

/-- Room data with a prescribed detuning bound exist for chart data of a comparable proportional substitution. -/
theorem exists_mixedChargeRooms_of_bound {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧ ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D)
    (hprop : clockCoefficients (A.clockExpression 1) = c₀ • clockCoefficients (A.clockExpression 0))
    {E : FlagChartExtension D} (Y : MixedChartData A E) (Hb : ℝ) (hHb : 0 < Hb) :
    ∃ M : MixedChargeRooms G Y (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀,
      M.detuningBound = Hb := by
  classical
  -- For each charge, a clock radius and a cluster bound from the contour base (for `ν ≥ 0`).
  have hcl : ∀ ν : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ (0 ≤ ν → ∃ K₁ : ℝ, 0 ≤ K₁ ∧
      ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ → ∀ q : ℕ,
        AnalyticOnNhd ℂ (mixedClusterCoefficient T.cost c₀ ν q) (Metric.ball 0 (4 * Hb)) ∧
          ∀ H ∈ Metric.ball (0 : ℂ) (4 * Hb), ‖mixedClusterCoefficient T.cost c₀ ν q H‖ ≤
            K₁ * (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) /
              (T.eventCount.factorial : ℝ)) / ρ ^ q) := by
    intro ν
    by_cases hν : 0 ≤ ν
    · obtain ⟨ρ, K₁, hρ, hK₁, h⟩ :=
        (mixedContourBase_spec (mixedRoomData S) S rfl c₀ hc₀ hrates hfast).2.1 ν hν (4 * Hb)
          (by linarith)
      exact ⟨ρ, hρ, fun _ => ⟨K₁, hK₁, h⟩⟩
    · exact ⟨1, one_pos, fun h => absurd h hν⟩
  choose ρf hρf using hcl
  have hA0 := (mixedTreeSize G).amplitude_positive
  have hI0 := (mixedTreeSize G).input_positive
  have hP0 := (mixedTreeSize G).parameter_positive
  refine ⟨{ size := fun ν => ⌈2 * ν / S.fastLower⌉₊ + word.length
          , radius := fun ν => ρf ν / 16
          , detuningBound := Hb
          , room_open := fun ν => isOpen_mixedRoom_local G Y c₀ _ _ _
          , analytic := fun ν hν => ?_
          , radius_pos := fun ν => div_pos (hρf ν).1 (by norm_num)
          , detuningBound_pos := hHb
          , wide_open := fun ν => isOpen_mixedWideRoom_local G Y c₀ _ _ _
          , wide_analytic := fun ν hν => ?_
          , wide_bounded := fun ν hν => ?_
          , size_bound := fun ν => Nat.le_add_right _ _ }, rfl⟩
  · obtain ⟨K₁, hK₁, hcl'⟩ := (hρf ν).2 hν
    refine (mixedChargeValue_analyticOn_big G Y word hν hHb (hρf ν).1 hK₁ hc₀ hrates hfast hcl' _).mono ?_
    intro y hy
    obtain ⟨h1, h2, h3, h4, h5⟩ := hy
    exact ⟨h1, mixedCoefficientBox_mono_radii (by linarith) (by linarith) (by linarith) h2,
      by linarith, by linarith [(hρf ν).1], by linarith⟩
  · obtain ⟨K₁, hK₁, hcl'⟩ := (hρf ν).2 hν
    refine (mixedChargeValue_analyticOn_big G Y word hν hHb (hρf ν).1 hK₁ hc₀ hrates hfast hcl' _).mono ?_
    intro y hy
    obtain ⟨h1, h2, h3, h4, h5⟩ := hy
    exact ⟨h1, h2, by linarith, by linarith, by linarith⟩
  · obtain ⟨K₁, hK₁, hcl'⟩ := (hρf ν).2 hν
    exact mixedChargeValue_bounded_wide G Y word hν hHb (hρf ν).1 hK₁ hc₀ hrates hfast hcl' _

end Hilbert16.MixedLayers
