import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.Weighted.Pending.GeometricMoments
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

private lemma mixedSmall_inverseOrder_le {S : MixedSpec} (ν : ℝ) (q : ℕ) :
    mixedSmallLaurentOrder S ν (mixedSmallInverseIndex S ν q) ≤
      q + 2 * mixedSmallClusterBound S ν := by
  by_cases hν : ν = 0
  · simp [mixedSmallLaurentOrder, mixedSmallInverseIndex, mixedSmallInverseShift, hν]
  · simp [mixedSmallLaurentOrder, mixedSmallInverseIndex, mixedSmallInverseShift, hν]

/-- Source: `08-mixed.tex:737–753`.

Let c=clusterBound, d=2c, A=max(1,momentScale), b=rho^(-1)>=1. The selected Laurent order Q=(q-inverseShift).toNat+2c is <=q+d. Pull the fixed constant out of the summable majorant using N.moment_summable, apply hmoment and enlarge Q to q+d. Then hfact gives the factorial q bound with K=A*b*(d+1). Choose positive M at least2*c*componentPrefactor*residueBase*A^(d+1)*b^d*d!. Constants: M and K may depend on G and the fixed main charge; the ordinary/slow-exponential rooms are unchanged and the bound is uniform in l and q. -/
theorem mixedSmall_dampingSeries_gevrey {S : MixedSpec} (G : MixedTreeCoefficients S)
    (lamRoom : ℝ) (P : MixedSmallDiskControl S) (Z : MixedSmallCoefficientBounds S)
    (N : MixedSmallNormalCoefficients G lamRoom) (hrho : mixedSmallRatioRadius S ≤ 1)
    (hmoment : ∀ Q : ℕ, (∑' T : OrderedMixedTree S, mixedMassMomentMajorant G Q T) ≤
      mixedSmallMomentScale G ^ (Q + 1) * (Q.factorial : ℝ))
    (hseries : ∀ ν : ℝ, 0 ≤ ν → ∀ l e y, y ∈ mixedSmallDampingRoom G lamRoom →
      ‖mixedSmallDampingSeries S ν l e y‖ ≤ 2 * ∑' T : OrderedMixedTree S,
        mixedSmallSeparatedMajorant G ν e T)
    (hfact : ∀ q d : ℕ, ((q + d).factorial : ℝ) ≤
      (d.factorial : ℝ) * ((d + 1 : ℕ) : ℝ) ^ q * (q.factorial : ℝ)) :
    ∀ ν : ℝ, 0 ≤ ν → ∃ M K : ℝ, 0 < M ∧ 0 < K ∧ ∀ l q y,
      y ∈ mixedSmallDampingRoom G lamRoom →
      ‖mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν q) y‖ ≤
        M * K ^ q * (q.factorial : ℝ) := by
  intro ν hν
  let c : ℕ := mixedSmallClusterBound S ν
  let d : ℕ := 2 * c
  let A : ℝ := max 1 (mixedSmallMomentScale G)
  let b : ℝ := 1 / mixedSmallRatioRadius S
  let C : ℝ := (c : ℝ) * mixedSmallComponentPrefactor S ν * mixedSmallResidueBase S
  let M : ℝ := 2 * C * b ^ d * A ^ (d + 1) * (d.factorial : ℝ)
  let K : ℝ := A * b * ((d + 1 : ℕ) : ℝ)
  have hcpos : 0 < c := by
    dsimp [c, mixedSmallClusterBound]
    omega
  have hscale : 0 < mixedSmallMomentScale G := by
    unfold mixedSmallMomentScale
    exact (geometric_moment_factorial_bound G.ratio G.ratio_positive G.ratio_small).choose_spec.1
  have hAone : 1 ≤ A := by
    dsimp [A]
    exact le_max_left _ _
  have hAscale : mixedSmallMomentScale G ≤ A := by
    dsimp [A]
    exact le_max_right _ _
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hAone
  have hρpos : 0 < mixedSmallRatioRadius S := P.radius_positive
  have hbpos : 0 < b := by
    dsimp [b]
    positivity
  have hbone : 1 ≤ b := by
    dsimp [b]
    rw [le_div_iff₀ hρpos]
    simpa using hrho
  have hbase : 0 < mixedSmallResidueBase S :=
    lt_of_lt_of_le zero_lt_one Z.base_one
  have hCpos : 0 < C := by
    dsimp [C]
    exact mul_pos (mul_pos (by exact_mod_cast hcpos) (Z.prefactor_positive ν)) hbase
  have hMpos : 0 < M := by
    dsimp [M]
    positivity
  have hKpos : 0 < K := by
    dsimp [K]
    positivity
  refine ⟨M, K, hMpos, hKpos, ?_⟩
  intro l q y hy
  let e : ℤ := mixedSmallInverseIndex S ν q
  let Q : ℕ := mixedSmallLaurentOrder S ν e
  have hQ : Q ≤ q + d := by
    dsimp [Q, e, d, c]
    exact mixedSmall_inverseOrder_le ν q
  have hQplus : Q + 1 ≤ q + d + 1 := by omega
  have hfactQ : (Q.factorial : ℝ) ≤ ((q + d).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hQ
  have hpowMoment : mixedSmallMomentScale G ^ (Q + 1) ≤ A ^ (q + d + 1) := by
    calc
      mixedSmallMomentScale G ^ (Q + 1) ≤ A ^ (Q + 1) :=
        pow_le_pow_left₀ hscale.le hAscale _
      _ ≤ A ^ (q + d + 1) := pow_le_pow_right₀ hAone hQplus
  have hmomentBound :
      (∑' T : OrderedMixedTree S, mixedMassMomentMajorant G Q T) ≤
        A ^ (q + d + 1) * ((q + d).factorial : ℝ) := by
    calc
      (∑' T : OrderedMixedTree S, mixedMassMomentMajorant G Q T) ≤
          mixedSmallMomentScale G ^ (Q + 1) * (Q.factorial : ℝ) := hmoment Q
      _ ≤ A ^ (q + d + 1) * ((q + d).factorial : ℝ) := by
          exact mul_le_mul hpowMoment hfactQ (by positivity) (by positivity)
  have hmassNonneg (T : OrderedMixedTree S) : 0 ≤ mixedMassMomentMajorant G Q T := by
    unfold mixedMassMomentMajorant
    exact mul_nonneg
      (div_nonneg (G.majorant_nonnegative T) (by positivity))
      (pow_nonneg (by positivity) _)
  have hsumMoment : Summable (mixedMassMomentMajorant G Q) := N.moment_summable Q
  have hsumMajorant :
      Summable (mixedSmallSeparatedMajorant G ν e) := by
    unfold mixedSmallSeparatedMajorant
    exact hsumMoment.mul_left _
  have hfactorTsum :
      (∑' T : OrderedMixedTree S, mixedSmallSeparatedMajorant G ν e T) =
        (mixedSmallSeparatedConstant S ν e * mixedSmallResidueBase S) *
          (∑' T : OrderedMixedTree S, mixedMassMomentMajorant G Q T) := by
    simpa [mixedSmallSeparatedMajorant, Q, mixedSmallLaurentOrder] using
      hsumMoment.tsum_mul_left (mixedSmallSeparatedConstant S ν e * mixedSmallResidueBase S)
  have hQb : b ^ Q ≤ b ^ (q + d) := pow_le_pow_right₀ hbone hQ
  have hfactorEq :
      mixedSmallSeparatedConstant S ν e * mixedSmallResidueBase S = C * b ^ Q := by
    dsimp [mixedSmallSeparatedConstant, Q, e, C, b]
    rw [div_pow]
    simp only [one_pow]
    field_simp [ne_of_gt (pow_pos hρpos _)]
    ring
  have hfactorLe :
      mixedSmallSeparatedConstant S ν e * mixedSmallResidueBase S ≤ C * b ^ (q + d) := by
    rw [hfactorEq]
    exact mul_le_mul_of_nonneg_left hQb hCpos.le
  have hsumNonneg :
      0 ≤ ∑' T : OrderedMixedTree S, mixedMassMomentMajorant G Q T :=
    tsum_nonneg hmassNonneg
  have hmajorantBound :
      (∑' T : OrderedMixedTree S, mixedSmallSeparatedMajorant G ν e T) ≤
        (C * b ^ (q + d)) * (A ^ (q + d + 1) * ((q + d).factorial : ℝ)) := by
    rw [hfactorTsum]
    exact mul_le_mul hfactorLe hmomentBound hsumNonneg (by positivity)
  have hfinalFactorial := hfact q d
  have hfinal :
      2 * ((C * b ^ (q + d)) *
        (A ^ (q + d + 1) * ((q + d).factorial : ℝ))) ≤
          M * K ^ q * (q.factorial : ℝ) := by
    calc
      2 * ((C * b ^ (q + d)) *
          (A ^ (q + d + 1) * ((q + d).factorial : ℝ))) =
          (2 * C * b ^ (q + d) * A ^ (q + d + 1)) * ((q + d).factorial : ℝ) := by ring
      _ ≤ (2 * C * b ^ (q + d) * A ^ (q + d + 1)) *
            ((d.factorial : ℝ) * ((d + 1 : ℕ) : ℝ) ^ q * (q.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hfinalFactorial (by positivity)
      _ = M * K ^ q * (q.factorial : ℝ) := by
          dsimp [M, K]
          rw [show q + d + 1 = q + (d + 1) by omega, pow_add, pow_add, mul_pow, mul_pow]
          ring
  calc
    ‖mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν q) y‖ ≤
        2 * ∑' T : OrderedMixedTree S, mixedSmallSeparatedMajorant G ν
          (mixedSmallInverseIndex S ν q) T := hseries ν hν l
            (mixedSmallInverseIndex S ν q) y hy
    _ ≤ 2 * ((C * b ^ (q + d)) *
          (A ^ (q + d + 1) * ((q + d).factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left hmajorantBound (by norm_num)
    _ ≤ M * K ^ q * (q.factorial : ℝ) := hfinal

end Hilbert16.MixedLayers
