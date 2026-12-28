import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.InputCount
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedEventCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.FastAdmissibilityDefs
import Hilbert16.MixedLayers.Pending.RecipeJetCoefficientAnalytic
import Hilbert16.MixedLayers.Pending.RecipeOrdinaryComposition
import Hilbert16.MixedLayers.Pending.SmallSeparatedTermAnalytic
import Hilbert16.MixedLayers.Pending.SmallSeparatedWeightedBound
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCoefficientBounds
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallCostGeometry
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalConvergence
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallResidues
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
/-!
# Analyticity of the small-slope recipe jets
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators

/- Proof sketch (sketch step (1) of `mixedSmallRecipe_admissible`). Rates first: the geometry
`g := (nonempty_mixedUnbalancedGeometry A 0 reg hreg hA).some` (UnbalancedGeometry.lean; `hreg` is the `lt` order of the
first clock leading) gives `H := mixedSmall_rateData_of_geometry g` (SmallCostGeometry.lean: zero limiting slope when undamped,
through the reference ratio), then `J := mixedSmallCostControl H`, `P := mixedSmallDiskControl mixedSmallResidueCalculus J`
(SmallResidues.lean) and `Z := mixedSmallCoefficientBounds J P` (SmallCoefficientBounds.lean): the inputs of
`mixedSmall_separated_normal_bound` (Pending/SmallSeparatedWeightedBound.lean), with its scalar input
`mixedSmall_separated_scalar_bound` and `mixedSmallNormalCoefficients` (SmallNormalConvergence.lean).
Then `mixedRecipeJet_coefficient_analytic` (Pending/RecipeJetCoefficientAnalytic.lean) reduces the jets to the base
coefficients; `recipeCoefficient_analytic_comp` (Pending/RecipeOrdinaryComposition.lean) composes with the bounded arguments
and clock ordinary parts at `b`; the base separated tree sums are analytic on the room that `hC` selects
(`mixedSmall_separatedTerm_analytic`, Pending/SmallSeparatedTermAnalytic.lean, summed by `tsum` against the normal bound).
Source: `08-mixed.tex:3–65,105–127,519–560`. -/
private theorem mixedSmall_monomial_smul {n : ℕ} (lam : ℂ) (v : ComplexSpace n) (μ : Fin n → ℕ) :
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

/-- Tree weights scale by the total fast degree in the fast coordinates. -/
private theorem mixedSmall_weight_scale {S : MixedSpec} (T : OrderedMixedTree S) (lam : ℂ)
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
            fastMonomial (Fin.append x.1 x.2.1) (T.index p)))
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
      rw [hcoeff p, happend, mixedSmall_monomial_smul]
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

/-- Every event carries a fast factor, so the fast degree is at least the event count. -/
private theorem mixedSmall_eventCount_le {S : MixedSpec} (T : OrderedMixedTree S) :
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

private def mixedSmallComplexify (d : ℕ) : Space d →L[ℝ] ComplexSpace d :=
  ContinuousLinearMap.pi fun i =>
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj i)

private def mixedSmallKernelPointMap (S : MixedSpec) :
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
  exact ContinuousLinearMap.prod (mixedSmallComplexify S.left.count |>.comp left)
    (ContinuousLinearMap.prod (mixedSmallComplexify S.right.count |>.comp right)
      (ContinuousLinearMap.prod (Complex.ofRealCLM.comp state)
        (mixedSmallComplexify S.ordinaryDimension |>.comp parameters)))

private theorem mixedSmallKernelPointMap_apply {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) :
    mixedSmallKernelPointMap S (C.layout x) = mixedKernelPoint C x := by
  rcases h : C.layout x with ⟨L, W, e, d, z, η⟩
  simp [mixedSmallKernelPointMap, mixedSmallComplexify, mixedKernelPoint,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, h]
  exact ⟨rfl, ⟨rfl, rfl⟩⟩

private def mixedSmallKernelPointCLM {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) : Space a →L[ℝ] MixedCoefficientPoint S :=
  (mixedSmallKernelPointMap S).comp C.layout.toContinuousLinearMap

@[simp] private theorem mixedSmallKernelPointCLM_apply {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) :
    mixedSmallKernelPointCLM C x = mixedKernelPoint C x := by
  simp [mixedSmallKernelPointCLM, mixedSmallKernelPointMap_apply]

private def mixedSmallStateCLM (S : MixedSpec) : MixedCoefficientPoint S →L[ℝ] ℂ :=
  let E := ComplexSpace S.left.count
  let H := ComplexSpace S.right.count
  let P := ComplexSpace S.ordinaryDimension
  (ContinuousLinearMap.fst ℝ ℂ P).comp
    ((ContinuousLinearMap.snd ℝ H (ℂ × P)).comp
      (ContinuousLinearMap.snd ℝ E (H × ℂ × P)))

@[simp] private theorem mixedSmallStateCLM_apply {S : MixedSpec} (x : MixedCoefficientPoint S) :
    mixedSmallStateCLM S x = x.2.2.1 := by
  simp [mixedSmallStateCLM, ContinuousLinearMap.comp_apply]

private theorem mixedSmall_norm_complexify {q : ℕ} (v : Space q) :
    ‖complexify v‖ = ‖v‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm v j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify v))).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm (complexify v) j

private theorem mixedSmall_argRoom_open {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) {room : Set (MixedCoefficientPoint S)} (hroom : IsOpen room) :
    IsOpen {x : Space a | mixedKernelPoint C x ∈ room} := by
  have hEq : {x : Space a | mixedKernelPoint C x ∈ room} =
      (mixedSmallKernelPointCLM C) ⁻¹' room := by
    ext x
    simp
  rw [hEq]
  exact IsOpen.preimage (mixedSmallKernelPointCLM C).continuous hroom

private theorem mixedSmall_charge_nonneg {S : MixedSpec} (J : MixedSmallCostControl S)
    (ν : mixedTreeChargeSet S 0) : 0 ≤ (ν : ℝ) := by
  classical
  obtain ⟨T, hT⟩ := ν.property
  unfold mixedMainCharges at hT
  obtain ⟨j, -, hg⟩ := Finset.mem_image.mp hT
  simpa [hg] using J.main_nonnegative T j

/-- The limiting bounded arguments land in the ordinary room of radius `G.* / 32`. -/
private theorem mixedSmall_bounded_mem {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S)
    (hC : C.amplitude ≤ G.amplitude / 32 ∧ C.inputRadius ≤ G.inputRadius / 32 ∧
      C.parameterSlack ≤ G.parameterRadius / 32)
    (A : PrimitiveFlagMap (.mixed S C) D) :
    A.boundedArguments b ∈ {y | mixedKernelPoint C y ∈ mixedSmallCoefficientRoom G 64} := by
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
  have hamp : C.amplitude ≤ 2 * G.amplitude / 64 := by
    have hr : (2 : ℝ) * G.amplitude / 64 = G.amplitude / 32 := by ring
    rw [hr]
    exact hC.1
  have hin : C.inputRadius ≤ 2 * G.inputRadius / 64 := by
    have hr : (2 : ℝ) * G.inputRadius / 64 = G.inputRadius / 32 := by ring
    rw [hr]
    exact hC.2.1
  have hparameter : C.parameterSlack ≤ 2 * G.parameterRadius / 64 := by
    have hr : (2 : ℝ) * G.parameterRadius / 64 = G.parameterRadius / 32 := by ring
    rw [hr]
    exact hC.2.2
  change mixedKernelPoint C (A.boundedArguments b) ∈ mixedSmallCoefficientRoom G 64
  rw [hpt]
  simp only [mixedSmallCoefficientRoom, mixedCoefficientBox, Set.mem_ofPred_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlt : ‖complexify e‖ < C.amplitude := by
      rw [mixedSmall_norm_complexify]
      exact he
    exact lt_of_lt_of_le hlt hamp
  · have hlt : ‖complexify d‖ < C.amplitude := by
      rw [mixedSmall_norm_complexify]
      exact hd
    exact lt_of_lt_of_le hlt hamp
  · have hlt : ‖(z : ℂ) - (S.stateCenter : ℂ)‖ < C.inputRadius := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hz
    exact lt_of_lt_of_le hlt hin
  · have hηsub : complexify η - complexify S.parameterCenter =
        complexify (η - S.parameterCenter) := by
      funext j
      simp [complexify]
    have hlt : ‖complexify η - complexify S.parameterCenter‖ < C.parameterSlack := by
      rw [hηsub, mixedSmall_norm_complexify]
      exact hη
    exact lt_of_lt_of_le hlt hparameter

private theorem mixedSmall_base_coefficient_analytic {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S)
    (N : MixedSmallNormalCoefficients G 64) (J : MixedSmallCostControl S) :
    ∀ sign p, AnalyticOnNhd ℝ (recipeCoefficientMap (mixedSeparatedRecipe C 0) sign p)
      {x : Space a × ℝ × ℝ | x.1 ∈ {y | mixedKernelPoint C y ∈ mixedSmallCoefficientRoom G 64}} := by
  classical
  intro sign p
  let room : Set (Space a) := {y | mixedKernelPoint C y ∈ mixedSmallCoefficientRoom G 64}
  let U : Set (Space a × ℝ × ℝ) := {x | x.1 ∈ room}
  let pointMap : Space a × ℝ × ℝ →L[ℝ] MixedCoefficientPoint S :=
    (mixedSmallKernelPointCLM C).comp (ContinuousLinearMap.fst ℝ (Space a) (ℝ × ℝ))
  have hpoint : AnalyticOnNhd ℝ (fun x : Space a × ℝ × ℝ => mixedKernelPoint C x.1) U := by
    have h := pointMap.analyticOnNhd U
    have heq : (fun x : Space a × ℝ × ℝ => pointMap x) =
        fun x => mixedKernelPoint C x.1 := by
      funext x
      simp [pointMap, mixedSmallKernelPointCLM_apply]
    change AnalyticOnNhd ℝ (fun x : Space a × ℝ × ℝ => pointMap x) U at h
    rw [heq] at h
    exact h
  have hUopen : IsOpen U := by
    dsimp [U, room]
    exact IsOpen.preimage (continuous_fst : Continuous fun x : Space a × ℝ × ℝ => x.1)
      (mixedSmall_argRoom_open C N.room_open)
  let f : Space a × ℝ × ℝ → ℂ := fun x =>
    if h : ∃ i, mixedSeparatedNumbering S 0 i = p then
      mixedSeparatedCoefficientFun C 0 h.choose x.1 x.2.1 x.2.2
    else 0
  have hf : AnalyticOnNhd ℝ f U := by
    by_cases ht : ∃ i, mixedSeparatedNumbering S 0 i = p
    · rcases hchoose : ht.choose with (_ | ⟨ν, B, l, e⟩)
      · have hfree : AnalyticOnNhd ℝ
            (fun x : Space a × ℝ × ℝ => (mixedKernelPoint C x.1).2.2.1) U := by
          simpa [Function.comp_def, mixedSmallStateCLM_apply] using
            (mixedSmallStateCLM S).comp_analyticOnNhd hpoint
        have hEq : f = fun x => (mixedKernelPoint C x.1).2.2.1 := by
          funext x
          simp [f, dite_eq_left ht, hchoose, mixedSeparatedCoefficientFun]
        simpa [hEq] using hfree
      · have hν : 0 ≤ (ν : ℝ) := mixedSmall_charge_nonneg J ν
        have hsum : AnalyticOnNhd ℂ (mixedTreeSeparatedSum 0 (ν : ℝ) B l e)
            (mixedSmallCoefficientRoom G 64) := N.analytic (ν : ℝ) hν B l e
        have hcomp : AnalyticOnNhd ℝ
            (fun x : Space a × ℝ × ℝ =>
              mixedTreeSeparatedSum 0 (ν : ℝ) B l e (mixedKernelPoint C x.1)) U := by
          apply (hsum.restrictScalars (𝕜 := ℝ)).comp hpoint
          intro x hx
          exact hx
        have hEq : f = fun x =>
            mixedTreeSeparatedSum 0 (ν : ℝ) B l e (mixedKernelPoint C x.1) := by
          funext x
          simp [f, dite_eq_left ht, hchoose, mixedSeparatedCoefficientFun]
        simpa [hEq] using hcomp
    · have hEq : f = fun _ => (0 : ℂ) := by
        funext x
        simp [f, dite_eq_right ht]
      simpa [hEq] using (analyticOnNhd_const : AnalyticOnNhd ℝ (fun _ : Space a × ℝ × ℝ => (0 : ℂ)) U)
  have hEqOn : U.EqOn (recipeCoefficientMap (mixedSeparatedRecipe C 0) sign p) f := by
    intro x _
    simp only [recipeCoefficientMap, f]
    unfold mixedSeparatedRecipe
    dsimp
    rw [dite_apply, dite_apply, dite_apply]
  exact (analyticOnNhd_congr hUopen hEqOn).mpr hf

/-- Analyticity of the ambient jets of the separated recipe at the limiting ordinary point. It composes
`mixedRecipeJet_coefficient_analytic` with `recipeCoefficient_analytic_comp`, and needs analyticity of the
separated tree sums on the room selected by `hC`, with the rate data of the `lt` regime. -/
theorem mixedSmall_recipe_analytic {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b} (G : MixedTreeCoefficients S)
    (C : MixedCertificate K S) (hC : C.amplitude ≤ G.amplitude / 32 ∧ C.inputRadius ≤ G.inputRadius / 32 ∧
      C.parameterSlack ≤ G.parameterRadius / 32) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .lt)
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    ∀ sign p, AnalyticAt ℝ (mixedTermFunction (mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A sign p) b := by
  have hreg' : reg.order = unbalancedMixedOrder 0 := by
    simpa [unbalancedMixedOrder] using hreg
  obtain ⟨g⟩ := nonempty_mixedUnbalancedGeometry A 0 reg hreg' hA
  have H := mixedSmall_rateData_of_geometry g
  have J := mixedSmallCostControl H
  have P := mixedSmallDiskControl mixedSmallResidueCalculus J
  have Z := mixedSmallCoefficientBounds J P
  have N := mixedSmallNormalCoefficients G (64 : ℝ) le_rfl mixedSmallResidueCalculus J P Z
    mixedSmall_weight_scale mixedSmall_eventCount_le
  let U : Set (Space a) := {x | mixedKernelPoint C x ∈ mixedSmallCoefficientRoom G 64}
  have hU : IsOpen U := mixedSmall_argRoom_open C N.room_open
  have hbase := mixedSmall_base_coefficient_analytic G C N J
  exact recipeCoefficient_analytic_comp
    (mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A U
    (mixedRecipeJet_coefficient_analytic C.layout (mixedSeparatedRecipe C 0) U hU hbase word)
    (mixedSmall_bounded_mem G C hC A)

end Hilbert16.MixedLayers
