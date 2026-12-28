import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FormalRoom
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Entry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAWorkingPoint
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.LateralFormalArguments
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # The lateral fiber change and its formal expansion -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The lateral fiber change is its optimal formal expansion in `w⁻¹` at working points, uniformly on the fiber disk.
Proof sketch: `L.converges`: `transform x u = ∑_m coefficient x m u^m` with `coefficient 0 = graph`, `coefficient 1 = 1`;
`fiber_expansion`: `fiberCoefficient j (X, u) = graph_j X + [j = 0] u + ∑_m A_{m+2,j} X u^{m+2}`, `X` the lateral formal
arguments. The difference is `(graph - ∑_{j<J} s^j graph_j) + ∑_m (coefficient (m+2) - ∑_{j<J} s^j A_{m+2,j}) u^{m+2}`,
`s = exp (-logarithm w)` (`additiveASlowPartial`; `A.formal.coefficient (fiber 1)`-free since `coefficient 1 = 1` and the
`j = 0` term of `u` is exact). The first part by `A.formal.lateral_remainder .graph 0` with the empty word, the second by
`A.formal.fiber_remainder 0` with the empty word: `≤ ∑_m M J m |w|^{-J} |u|^{m+2} ≤ K^{J+1} J! |w|^{-J}` (`‖u‖ < fiberRadius`);
`rpow` of `-J` is `(‖w‖ ^ J)⁻¹`. `K` := sum of the two constants, `c := min` of the two cutoffs; the `D = 0` instances.
Source: `06-additive.tex:285–294,416–473`. -/
theorem exists_lateralTransform_formal {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (A : AdditiveASlowCoefficientLibrary L) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S) (u : ℂ) (J : ℕ),
        L.geometry.threshold < q → 4 * q < R → 1 ≤ J → (J : ℝ) ≤ c * ‖x.2.1‖ →
        additiveAWorkingPoint L A.formal.profileRadius A.formal.parameterRadius upper q R x →
        lateralFormalArguments L.geometry S upper q R x ∈
          formalSlowRoom S A.formal.profileRadius A.formal.parameterRadius →
        ‖u‖ < A.formal.fiberRadius →
          ‖L.transform upper q R x u -
              ∑ j ∈ Finset.range J, Complex.exp (-L.geometry.logarithm upper q R x.2.1) ^ j *
                A.formal.fiberCoefficient j (lateralFormalArguments L.geometry S upper q R x, u)‖ ≤
            K ^ (J + 1) * (J.factorial : ℝ) * (‖x.2.1‖ ^ J)⁻¹ := by
  classical
  obtain ⟨Kgraph, cgraph, hKgraph, hcgraph, hgraph⟩ :=
    A.formal.lateral_remainder .graph 0
  obtain ⟨Kfiber, cfiber, M, hKfiber, hcfiber, hMnonneg, hMsum, hMgevrey, hfiber⟩ :=
    A.formal.fiber_remainder 0
  refine ⟨Kgraph + Kfiber, min cgraph cfiber, by positivity,
    lt_min hcgraph hcfiber, ?_⟩
  intro upper q R x u J hq hR hJ hJc hwork hX hu
  let w : ℂ := x.2.1
  let X : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
    lateralFormalArguments L.geometry S upper q R x
  let s : ℂ := Complex.exp (-L.geometry.logarithm upper q R w)
  let rInv : ℝ := (‖w‖ ^ J)⁻¹
  let graphPart : ℂ :=
    ∑ j ∈ Finset.range J, s ^ j * A.formal.coefficient .graph j X
  let formalUnit (j : ℕ) : ℂ := if j = 0 then u else 0
  let formalRemainder (j : ℕ) : ℂ :=
    A.formal.fiberCoefficient j (X, u) - A.formal.coefficient .graph j X - formalUnit j
  let formalRemainderSum : ℂ :=
    ∑ j ∈ Finset.range J, s ^ j * formalRemainder j
  let truncation : ℂ :=
    ∑ j ∈ Finset.range J, s ^ j * A.formal.fiberCoefficient j (X, u)
  let actualTerm : ℕ → ℂ := fun m => L.coefficient upper q R x (m + 2) * u ^ (m + 2)
  let actualTail : ℂ := L.transform upper q R x u - (L.graph upper q R x + u)
  let formalTerm : ℕ → ℂ := fun m =>
    ∑ j ∈ Finset.range J,
      s ^ j * (A.formal.coefficient (.fiber (m + 2) (by omega)) j X * u ^ (m + 2))
  let fiberDiff : ℕ → ℂ := fun m =>
    (L.coefficient upper q R x (m + 2) -
      ∑ j ∈ Finset.range J,
        s ^ j * A.formal.coefficient (.fiber (m + 2) (by omega)) j X) * u ^ (m + 2)

  have hprofileRoom :
      ‖fun i : Fin (S.slow.count + 1) => X (Fin.castAdd S.ordinaryDimension i)‖ <
        4 * A.formal.profileRadius := by
    simpa [X, formalSlowRoom] using hX.1
  have hparameterRoom :
      ‖(fun i : Fin S.ordinaryDimension =>
        X (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖ <
        4 * A.formal.parameterRadius := by
    simpa [X, formalSlowRoom] using hX.2

  have hrho : A.formal.profileRadius ≤ L.profileRadius := by
    linarith [A.formal.profileRoom, A.formal.profileRadius_positive]
  have heta : A.formal.parameterRadius ≤ L.parameterRadius := by
    linarith [A.formal.parameterRoom, A.formal.parameterRadius_positive]
  have hdomain :
      x ∈ additiveAParameterDomain L.geometry S A.formal.profileRadius
        A.formal.parameterRadius upper q R := hwork.1
  change x.1 ∈ L.geometry.innerRoom upper q R ∧
    x.2.1 ∈ L.geometry.domain upper q R ∧
    x.2.2 ∈ radialProfileBox S.slow (complexify S.parameterCenter)
      A.formal.profileRadius A.formal.parameterRadius R at hdomain
  have hformalBox := hdomain.2.2
  change ‖fun i : Fin (S.slow.count + 1) => x.2.2 (Fin.castAdd S.ordinaryDimension i) *
      (if 0 < additiveSlowWeight S.slow i then
        (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ <
        A.formal.profileRadius ∧
    ‖(fun i : Fin S.ordinaryDimension =>
      x.2.2 (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖ <
        A.formal.parameterRadius at hformalBox
  have hboxL : x.2.2 ∈ radialProfileBox S.slow (complexify S.parameterCenter)
      L.profileRadius L.parameterRadius R := by
    change ‖fun i : Fin (S.slow.count + 1) => x.2.2 (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ <
          A.formal.profileRadius ∧
      ‖(fun i : Fin S.ordinaryDimension =>
        x.2.2 (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖ <
          A.formal.parameterRadius at hformalBox
    change ‖fun i : Fin (S.slow.count + 1) => x.2.2 (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ <
          L.profileRadius ∧
      ‖(fun i : Fin S.ordinaryDimension =>
        x.2.2 (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖ <
          L.parameterRadius
    exact ⟨lt_of_lt_of_le hformalBox.1 hrho,
      lt_of_lt_of_le hformalBox.2 heta⟩
  have hxL :
      x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R :=
    ⟨hdomain.1, hdomain.2.1, hboxL⟩
  have huL : ‖u‖ < L.stateRadius := by
    linarith [A.formal.fiberRadius_smaller, L.stateRadius_positive]

  have hlogDomain : w ∈ L.geometry.domain upper q R := by
    simpa [w] using hdomain.2.1
  have hexp := L.geometry.exponential upper q R w hq hR hlogDomain
  have hw0 : w ≠ 0 := by
    intro hw
    have heq : Complex.exp (L.geometry.logarithm upper q R w) = 0 := hexp.trans hw
    exact (Complex.exp_ne_zero _) heq
  have hwNorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hrInv : 0 ≤ rInv := by positivity
  have hrpow :
      Real.rpow ‖w‖
          ((radialJetWeight S.slow
              ([] : List (Fin (S.slow.count + 1 + S.ordinaryDimension))) : ℝ) -
            (J : ℝ)) = rInv := by
    have hweight : radialJetWeight S.slow
        ([] : List (Fin (S.slow.count + 1 + S.ordinaryDimension))) = 0 := by
      simp [radialJetWeight]
    calc
      _ = Real.rpow ‖w‖ (-(J : ℝ)) := by simp [hweight]
      _ = (Real.rpow ‖w‖ (J : ℝ))⁻¹ := Real.rpow_neg hwNorm.le _
      _ = rInv := by
        dsimp [rInv]
        exact congrArg (fun y : ℝ => y⁻¹) (Real.rpow_natCast ‖w‖ J)
  have hJgraph : (J : ℝ) ≤ cgraph * ‖w‖ := by
    have hmin := mul_le_mul_of_nonneg_right (min_le_left cgraph cfiber) (norm_nonneg w)
    simpa [w] using hJc.trans hmin
  have hJfiber : (J : ℝ) ≤ cfiber * ‖w‖ := by
    have hmin := mul_le_mul_of_nonneg_right (min_le_right cgraph cfiber) (norm_nonneg w)
    simpa [w] using hJc.trans hmin

  have hpointNorm : x.2.1 = w := rfl
  have hpoint : (x.1, w, x.2.2) = x := by
    cases x with
    | mk a p =>
      cases p with
      | mk b y => simp [w]
  have hgraphRaw := hgraph upper q R x
      ([] : List (Fin (S.slow.count + 1 + S.ordinaryDimension))) J hq hR (by simp)
      hJ hJgraph hwork
  rw [hpointNorm] at hgraphRaw
  simp only [complexProfileJet] at hgraphRaw
  rw [hpoint] at hgraphRaw
  have hgraphBound' :
      ‖L.graph upper q R x - graphPart‖ ≤
        Kgraph ^ (J + 1) * (J.factorial : ℝ) *
          Real.rpow ‖w‖
            ((radialJetWeight S.slow
                ([] : List (Fin (S.slow.count + 1 + S.ordinaryDimension))) : ℝ) - (J : ℝ)) := by
    simpa [complexProfileJet, AdditiveALateralLinearization.entry, additiveASlowPartial,
      graphPart, X, s] using hgraphRaw
  have hgraphBound :
      ‖L.graph upper q R x - graphPart‖ ≤
        Kgraph ^ (J + 1) * (J.factorial : ℝ) * rInv := by
    simpa only [hrpow] using hgraphBound'

  have hfiberRaw (m : ℕ) := hfiber upper q R x
      ([] : List (Fin (S.slow.count + 1 + S.ordinaryDimension))) J m hq hR (by simp)
      hJ hJfiber hwork
  rw [hpointNorm] at hfiberRaw
  simp only [complexProfileJet] at hfiberRaw
  rw [hpoint] at hfiberRaw
  have hfiberCoeff' (m : ℕ) :
      ‖L.coefficient upper q R x (m + 2) -
        ∑ j ∈ Finset.range J,
          s ^ j * A.formal.coefficient (.fiber (m + 2) (by omega)) j X‖ ≤
        M J m * Real.rpow ‖w‖
          ((radialJetWeight S.slow
              ([] : List (Fin (S.slow.count + 1 + S.ordinaryDimension))) : ℝ) - (J : ℝ)) := by
    simpa [complexProfileJet, AdditiveALateralLinearization.entry, additiveASlowPartial,
      X, s] using hfiberRaw m
  have hfiberCoeff (m : ℕ) :
      ‖L.coefficient upper q R x (m + 2) -
        ∑ j ∈ Finset.range J,
          s ^ j * A.formal.coefficient (.fiber (m + 2) (by omega)) j X‖ ≤ M J m * rInv := by
    simpa only [hrpow] using hfiberCoeff' m

  have hseries : HasSum
      (fun m => L.coefficient upper q R x m * u ^ m)
      (L.transform upper q R x u) := L.converges upper q R x u hq hR hxL huL
  have hactual : HasSum actualTerm actualTail := by
    dsimp [actualTerm, actualTail]
    simpa [Finset.sum_range_succ, L.zero_coefficient, L.linear_coefficient] using
      (hasSum_nat_add_iff' 2).mpr hseries

  have hexpansion (j : ℕ) : HasSum
      (fun m => A.formal.coefficient (.fiber (m + 2) (by omega)) j X * u ^ (m + 2))
      (formalRemainder j) := by
    simpa [formalRemainder, formalUnit] using
      A.formal.fiber_expansion j X u hprofileRoom hparameterRoom hu
  have hformal : HasSum formalTerm formalRemainderSum := by
    dsimp [formalTerm, formalRemainderSum]
    apply hasSum_sum
    intro j hj
    exact (hexpansion j).mul_left (s ^ j)

  have hfiberTermEq : (fun m => actualTerm m - formalTerm m) = fiberDiff := by
    funext m
    dsimp [actualTerm, formalTerm, fiberDiff]
    calc
      _ = L.coefficient upper q R x (m + 2) * u ^ (m + 2) -
          ∑ j ∈ Finset.range J,
            (s ^ j * A.formal.coefficient (.fiber (m + 2) (by omega)) j X) * u ^ (m + 2) := by
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = (L.coefficient upper q R x (m + 2) -
          ∑ j ∈ Finset.range J,
            s ^ j * A.formal.coefficient (.fiber (m + 2) (by omega)) j X) * u ^ (m + 2) := by
        rw [← Finset.sum_mul]
        ring
  have hfiberSeries : HasSum fiberDiff (actualTail - formalRemainderSum) := by
    rw [← hfiberTermEq]
    exact hactual.sub hformal

  have hfiberTermBound (m : ℕ) :
      ‖fiberDiff m‖ ≤ rInv * (M J m * A.formal.fiberRadius ^ (m + 2)) := by
    dsimp [fiberDiff]
    rw [norm_mul, norm_pow]
    calc
      _ ≤ (M J m * rInv) * ‖u‖ ^ (m + 2) :=
        mul_le_mul_of_nonneg_right (hfiberCoeff m)
          (pow_nonneg (norm_nonneg u) _)
      _ ≤ (M J m * rInv) * A.formal.fiberRadius ^ (m + 2) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg u) hu.le _)
          (mul_nonneg (hMnonneg J m) hrInv)
      _ = rInv * (M J m * A.formal.fiberRadius ^ (m + 2)) := by ring
  have hmajorant : Summable (fun m => M J m * A.formal.fiberRadius ^ (m + 2)) := hMsum J
  have hscaledMajorant := hmajorant.mul_left rInv
  have hfiberNormSummable : Summable (fun m => ‖fiberDiff m‖) :=
    hscaledMajorant.of_nonneg_of_le (fun m => norm_nonneg (fiberDiff m)) hfiberTermBound
  have hfiberBound :
      ‖actualTail - formalRemainderSum‖ ≤
        Kfiber ^ (J + 1) * (J.factorial : ℝ) * rInv := by
    calc
      _ = ‖∑' m, fiberDiff m‖ := by rw [← hfiberSeries.tsum_eq]
      _ ≤ ∑' m, ‖fiberDiff m‖ := norm_tsum_le_tsum_norm hfiberNormSummable
      _ ≤ ∑' m, rInv * (M J m * A.formal.fiberRadius ^ (m + 2)) :=
        hfiberNormSummable.tsum_le_tsum hfiberTermBound hscaledMajorant
      _ = rInv * ∑' m, M J m * A.formal.fiberRadius ^ (m + 2) := tsum_mul_left
      _ ≤ rInv * (Kfiber ^ (J + 1) * (J.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (hMgevrey J) hrInv
      _ = Kfiber ^ (J + 1) * (J.factorial : ℝ) * rInv := by ring

  have hunitSum :
      (∑ j ∈ Finset.range J, s ^ j * formalUnit j) = u := by
    have hJpos : 0 < J := by omega
    dsimp [formalUnit]
    calc
      _ = ∑ j ∈ Finset.range J, if j = 0 then u else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hj0 : j = 0 <;> simp [hj0]
      _ = u := by simp [Finset.sum_ite_eq', Finset.mem_range, hJpos]
  have htruncExpand : truncation = graphPart + u + formalRemainderSum := by
    calc
      truncation = ∑ j ∈ Finset.range J, s ^ j *
          (A.formal.coefficient .graph j X + formalUnit j + formalRemainder j) := by
        dsimp [truncation]
        apply Finset.sum_congr rfl
        intro j hj
        simp [formalRemainder]
        <;> ring
      _ = (∑ j ∈ Finset.range J, s ^ j * A.formal.coefficient .graph j X) +
          (∑ j ∈ Finset.range J, s ^ j * formalUnit j) + formalRemainderSum := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        <;> ring
      _ = graphPart + u + formalRemainderSum := by
        rw [hunitSum]

  have hdecomp : L.transform upper q R x u - truncation =
      (L.graph upper q R x - graphPart) + (actualTail - formalRemainderSum) := by
    rw [htruncExpand]
    dsimp [actualTail]
    ring
  calc
    ‖L.transform upper q R x u - truncation‖ =
        ‖(L.graph upper q R x - graphPart) + (actualTail - formalRemainderSum)‖ := by
          rw [hdecomp]
    _ ≤ ‖L.graph upper q R x - graphPart‖ +
        ‖actualTail - formalRemainderSum‖ := norm_add_le _ _
    _ ≤ Kgraph ^ (J + 1) * (J.factorial : ℝ) * rInv +
        Kfiber ^ (J + 1) * (J.factorial : ℝ) * rInv := add_le_add hgraphBound hfiberBound
    _ = (Kgraph ^ (J + 1) + Kfiber ^ (J + 1)) *
        (J.factorial : ℝ) * rInv := by ring
    _ ≤ (Kgraph + Kfiber) ^ (J + 1) * (J.factorial : ℝ) * rInv := by
      apply mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (pow_add_pow_le hKgraph.le hKfiber.le (by omega)) (by positivity))
        (by positivity)
    _ = (Kgraph + Kfiber) ^ (J + 1) * (J.factorial : ℝ) * (‖x.2.1‖ ^ J)⁻¹ := by
      simp [rInv, w]

end Hilbert16.AdditiveA
