import Hilbert16.Preparation.ArgumentCubeNeighborhoods
import Hilbert16.Preparation.CenterDistance
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DerivativeDefinability
import Hilbert16.Preparation.FinitePowerBounds
import Hilbert16.Preparation.GeneralPreparedFamilyCenterChange
import Hilbert16.Preparation.PreparedFamilyRestriction
import Hilbert16.Preparation.Statements
/-!
# Domain-uniform near-recentering radius for prepared families

The relative-displacement recentering radius in
`PreparedFamily.exists_recenter_radius` depends only on `Q₀.unitNeighborhood`
and `Q₀.argumentExponent`, which are preserved definitionally under
`PreparedFamily.restrict`. Consequently one radius works on every globally
subanalytic subdomain `D ⊆ C`, breaking any circularity between the recentering
radius and the subdomain defined by that radius.
-/

namespace Hilbert16.Preparation

open Set

/-- One relative-displacement radius for the original family works on every
globally subanalytic subdomain with any target preparation center. -/
theorem PreparedFamily.exists_uniform_recenter_radius
    {n M : ℕ} {C : Set (Space (n + 1))}
    {g : Fin M → Space (n + 1) → ℝ}
    (Q₀ : PreparedFamily C g) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ {N : ℕ} {D : Set (Space (n + 1))}
        {f : Fin N → Space (n + 1) → ℝ}
        (P : PreparedFamily D f), GloballySubanalytic D → D ⊆ C →
        (∀ z ∈ D, |Q₀.center (Fin.init z) - P.center (Fin.init z)| ≤
          ρ * |z (Fin.last n) - P.center (Fin.init z)|) →
        Nonempty {R : PreparedFamily D g // R.center = P.center} := by
  obtain ⟨WQ, hWQ, hcubeQ, hunitQ⟩ := Q₀.unitNeighborhood
  obtain ⟨ε, hε, hmargin⟩ := exists_argumentCube_margin hWQ hcubeQ
  let κ : ℝ := Real.sqrt (1 + ε)
  have hκ : 1 < κ := by
    change 1 < Real.sqrt (1 + ε)
    simpa only [Real.sqrt_one] using
      Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 1 from zero_le_one)
        (show (1 : ℝ) < 1 + ε by linarith)
  have hκ0 : 0 < κ := lt_trans zero_lt_one hκ
  have hκsq : κ * κ = 1 + ε := Real.mul_self_sqrt (by linarith)
  obtain ⟨ρ, hρ0, hρ1, hpowers⟩ :=
    exists_uniform_rpow_bounds_near_one (fun j => (Q₀.argumentExponent j : ℝ)) hκ
  refine ⟨ρ, hρ0, hρ1, ?_⟩
  intro N D f P hD hDC hclose
  let Q : PreparedFamily D g := Q₀.restrict hD hDC
  have hrpowNeg1 (x : ℝ) : Real.rpow x (-1) = x⁻¹ := Real.rpow_neg_one x
  let β : Space n → ℝ := fun p => (Q.center p - P.center p) * ρ⁻¹
  let c : Fin Q.argumentCount → Space n → ℝ :=
    fun j p => Q.argumentCoefficient j p * κ⁻¹
  let d : Space (n + 1) → ℝ := fun z => |z (Fin.last n) - P.center (Fin.init z)|
  let t : Space (n + 1) → ℝ := fun z => β (Fin.init z) * (d z)⁻¹
  let A : Space (n + 1) → Space (Q.argumentCount + 1) := fun z =>
    Fin.snoc (fun j => c j (Fin.init z) * Real.rpow (d z) (Q.argumentExponent j : ℝ))
      (t z)
  let B : Space (n + 1) → Space Q.argumentCount := fun z j =>
    Q.argumentCoefficient j (Fin.init z) *
      Real.rpow |z (Fin.last n) - Q.center (Fin.init z)| (Q.argumentExponent j : ℝ)
  let v : Space (Q.argumentCount + 1) → ℝ :=
    fun y => 1 - P.side * ρ * y (Fin.last Q.argumentCount)
  let H : Space (Q.argumentCount + 1) → Space Q.argumentCount := fun y j =>
    κ * y j.castSucc * Real.rpow (v y) (Q.argumentExponent j : ℝ)
  let monomials : Space (n + 1) → Space (Q.argumentCount + 1) := fun z j =>
    (Fin.snoc c β : Fin (Q.argumentCount + 1) → Space n → ℝ) j (Fin.init z) *
      Real.rpow (d z) ((Fin.snoc Q.argumentExponent (-1) :
        Fin (Q.argumentCount + 1) → ℚ) j : ℝ)
  have hbase : GloballySubanalytic (parameterBase D) :=
    GloballySubanalytic.projection hD
  have hβdef : GloballySubanalyticOn (parameterBase D) β :=
    (Q.centerDefinable.sub P.centerDefinable hbase).mul
      (GloballySubanalyticOn.const hbase ρ⁻¹) hbase
  have hβan : AnalyticOn ℝ β (parameterBase D) :=
    (Q.centerAnalytic.sub P.centerAnalytic).mul (analyticOn_const (v := ρ⁻¹))
  have hcdef (j : Fin Q.argumentCount) : GloballySubanalyticOn (parameterBase D) (c j) :=
    (Q.argumentDefinable j).mul (GloballySubanalyticOn.const hbase κ⁻¹) hbase
  have hcan (j : Fin Q.argumentCount) : AnalyticOn ℝ (c j) (parameterBase D) :=
    (Q.argumentAnalytic j).mul (analyticOn_const (v := κ⁻¹))
  have hshift (z : Space (n + 1)) (hz : z ∈ D) :
      |t z| ≤ 1 ∧ 0 < v (A z) ∧
        |z (Fin.last n) - Q.center (Fin.init z)| = d z * v (A z) := by
    have hQcenter : Q.center = Q₀.center := rfl
    simpa only [t, β, d, A, v, Fin.snoc_last, hQcenter] using
      centeredDistance_factor_of_close P.sideSign (P.centerSign z hz)
        hρ0 hρ1 (hclose z hz)
  have hsideAbs : |P.side| = 1 := by
    rcases P.sideSign with hs | hs <;> simp only [hs, abs_neg, abs_one]
  have hnear (y : Space (Q.argumentCount + 1))
      (hy : |y (Fin.last Q.argumentCount)| ≤ 1) : |v y - 1| ≤ ρ := by
    have hv : v y - 1 = -(P.side * ρ * y (Fin.last Q.argumentCount)) := by
      dsimp only [v]
      ring
    rw [hv, abs_neg, abs_mul, abs_mul, hsideAbs, abs_of_pos hρ0, one_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hy hρ0.le
  have hfactor (y : Space (Q.argumentCount + 1))
      (hy : |y (Fin.last Q.argumentCount)| ≤ 1) :
      0 < v y ∧ ∀ j, κ⁻¹ ≤ Real.rpow (v y) (Q.argumentExponent j : ℝ) ∧
        Real.rpow (v y) (Q.argumentExponent j : ℝ) ≤ κ := hpowers (v y) (hnear y hy)
  have hdistPow (z : Space (n + 1)) (hz : z ∈ D) (r : ℝ) :
      Real.rpow |z (Fin.last n) - Q.center (Fin.init z)| r =
        Real.rpow (d z) r * Real.rpow (v (A z)) r := by
    change |z (Fin.last n) - Q.center (Fin.init z)| ^ r =
      (d z) ^ r * (v (A z)) ^ r
    rw [(hshift z hz).2.2, Real.mul_rpow (abs_nonneg _) (hshift z hz).2.1.le]
  have hAB (z : Space (n + 1)) (hz : z ∈ D) : H (A z) = B z := by
    funext j
    change κ * A z j.castSucc *
      Real.rpow (v (A z)) (Q.argumentExponent j : ℝ) =
        Q.argumentCoefficient j (Fin.init z) *
          Real.rpow |z (Fin.last n) - Q.center (Fin.init z)| (Q.argumentExponent j : ℝ)
    have hAj : A z j.castSucc =
        c j (Fin.init z) * Real.rpow (d z) (Q.argumentExponent j : ℝ) := by
      simp only [A, Fin.snoc_castSucc]
    rw [hAj, hdistPow z hz]
    calc
      _ = (κ * κ⁻¹) * (Q.argumentCoefficient j (Fin.init z) *
          (Real.rpow (d z) (Q.argumentExponent j : ℝ) *
            Real.rpow (v (A z)) (Q.argumentExponent j : ℝ))) := by dsimp only [c]; ring
      _ = _ := by rw [mul_inv_cancel₀ hκ0.ne', one_mul]
  have hargs (z : Space (n + 1)) : monomials z = A z := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [monomials, A, t, Fin.snoc_last, Rat.cast_neg, Rat.cast_one, hrpowNeg1]
    · simp only [monomials, A, Fin.snoc_castSucc]
  have hAbounded (z : Space (n + 1)) (hz : z ∈ D) :
      A z ∈ argumentCube (Q.argumentCount + 1) := by
    have ht : |A z (Fin.last Q.argumentCount)| ≤ 1 := by
      simpa only [A, Fin.snoc_last] using (hshift z hz).1
    have hf := hfactor (A z) ht
    intro j
    refine Fin.lastCases ht (fun k => ?_) j
    have hlow : 1 ≤ κ * Real.rpow (v (A z)) (Q.argumentExponent k : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left ((hf.2 k).1) hκ0.le
      simpa only [mul_inv_cancel₀ hκ0.ne'] using hh
    have hB : |B z k| ≤ 1 := Q.boundedArguments z hz k
    have hnorm : |B z k| = |A z k.castSucc| *
        (κ * Real.rpow (v (A z)) (Q.argumentExponent k : ℝ)) := by
      have hh : κ * A z k.castSucc * Real.rpow (v (A z))
          (Q.argumentExponent k : ℝ) = B z k := congrFun (hAB z hz) k
      have hp : 0 < Real.rpow (v (A z)) (Q.argumentExponent k : ℝ) :=
        Real.rpow_pos_of_pos hf.1 _
      rw [← hh, abs_mul, abs_mul, abs_of_pos hκ0,
        abs_of_pos hp]
      ring
    rw [hnorm] at hB
    calc
      |A z k.castSucc| = |A z k.castSucc| * 1 := (mul_one _).symm
      _ ≤ |A z k.castSucc| * (κ * Real.rpow (v (A z)) (Q.argumentExponent k : ℝ)) :=
        mul_le_mul_of_nonneg_left hlow (abs_nonneg _)
      _ ≤ 1 := hB
  let U : Set (Space (Q.argumentCount + 1)) := {y | 0 < v y}
  have hvcont : Continuous v :=
    continuous_const.sub (continuous_const.mul (continuous_apply (Fin.last Q.argumentCount)))
  have hU : IsOpen U := isOpen_Ioi.preimage hvcont
  have hlastA : AnalyticOnNhd ℝ
      (fun y : Space (Q.argumentCount + 1) => y (Fin.last Q.argumentCount)) U :=
    (ContinuousLinearMap.proj (Fin.last Q.argumentCount) :
      Space (Q.argumentCount + 1) →L[ℝ] ℝ).analyticOnNhd U
  have hvA : AnalyticOnNhd ℝ v U :=
    (analyticOnNhd_const (v := (1 : ℝ))).sub
      ((analyticOnNhd_const (v := P.side * ρ)).mul hlastA)
  have hlogA : AnalyticOnNhd ℝ (fun y => Real.log (v y)) U :=
    analyticOnNhd_log.comp hvA (fun _ hy => hy)
  have hpowerA (r : ℝ) : AnalyticOnNhd ℝ (fun y => Real.rpow (v y) r) U := by
    apply AnalyticOnNhd.congr hU ((hlogA.mul (analyticOnNhd_const (v := r))).rexp)
    intro y hy
    exact (Real.rpow_def_of_pos hy r).symm
  have hHA : AnalyticOnNhd ℝ H U := by
    apply AnalyticOnNhd.pi
    intro j
    exact ((analyticOnNhd_const (v := κ)).mul
      ((ContinuousLinearMap.proj j.castSucc :
        Space (Q.argumentCount + 1) →L[ℝ] ℝ).analyticOnNhd U)).mul
          (hpowerA (Q.argumentExponent j : ℝ))
  let W : Set (Space (Q.argumentCount + 1)) := U ∩ H ⁻¹' WQ
  have hW : IsOpen W := hHA.continuousOn.isOpen_inter_preimage hU hWQ
  have hWU : W ⊆ U := inter_subset_left
  have hcubeW : argumentCube (Q.argumentCount + 1) ⊆ W := by
    intro y hy
    have hf := hfactor y (hy (Fin.last Q.argumentCount))
    refine ⟨hf.1, hmargin ?_⟩
    intro j
    have hp : 0 < Real.rpow (v y) (Q.argumentExponent j : ℝ) :=
      Real.rpow_pos_of_pos hf.1 _
    change |κ * y j.castSucc * Real.rpow (v y) (Q.argumentExponent j : ℝ)| ≤ 1 + ε
    rw [abs_mul, abs_mul, abs_of_pos hκ0, abs_of_pos hp]
    calc
      κ * |y j.castSucc| * Real.rpow (v y) (Q.argumentExponent j : ℝ) ≤
          κ * 1 * Real.rpow (v y) (Q.argumentExponent j : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hy j.castSucc) hκ0.le) hp.le
      _ ≤ κ * 1 * κ := mul_le_mul_of_nonneg_left (hf.2 j).2 (by simpa using hκ0.le)
      _ = 1 + ε := by rw [mul_one, hκsq]
  refine ⟨⟨{
    center := P.center
    centerDefinable := P.centerDefinable
    centerAnalytic := P.centerAnalytic
    side := P.side
    sideSign := P.sideSign
    centerSign := P.centerSign
    centerClose := P.centerClose
    coefficient := Q.coefficient
    coefficientDefinable := Q.coefficientDefinable
    coefficientAnalytic := Q.coefficientAnalytic
    coefficientZero := Q.coefficientZero
    exponent := Q.exponent
    argumentCount := Q.argumentCount + 1
    argumentCoefficient := Fin.snoc c β
    argumentDefinable := ?_
    argumentAnalytic := ?_
    argumentExponent := Fin.snoc Q.argumentExponent (-1)
    unit := fun i y => Real.rpow (v y) (Q.exponent i : ℝ) * Q.unit i (H y)
    unitNeighborhood := ?_
    boundedArguments := ?_
    representation := ?_ }, rfl⟩⟩
  · intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [Fin.snoc_last] using hβdef
    · simpa only [Fin.snoc_castSucc] using hcdef k
  · intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [Fin.snoc_last] using hβan
    · simpa only [Fin.snoc_castSucc] using hcan k
  · refine ⟨W, hW, hcubeW, ?_⟩
    intro i
    exact ⟨((hpowerA (Q.exponent i : ℝ)).mono hWU).mul
      ((hunitQ i).1.comp (hHA.mono hWU) (fun _ hy => hy.2)),
      fun _ hy => mul_pos (Real.rpow_pos_of_pos hy.1 _) ((hunitQ i).2 _ hy.2)⟩
  · intro z hz
    change monomials z ∈ argumentCube (Q.argumentCount + 1)
    rw [hargs z]
    exact hAbounded z hz
  · intro i z hz
    change g i z = Q.coefficient i (Fin.init z) * Real.rpow (d z) (Q.exponent i : ℝ) *
      (Real.rpow (v (monomials z)) (Q.exponent i : ℝ) * Q.unit i (H (monomials z)))
    rw [hargs z]
    calc
      g i z = Q.coefficient i (Fin.init z) *
          Real.rpow |z (Fin.last n) - Q.center (Fin.init z)| (Q.exponent i : ℝ) *
            Q.unit i (B z) := Q.representation i z hz
      _ = _ := by rw [hdistPow z hz, hAB z hz]; ring

end Hilbert16.Preparation
