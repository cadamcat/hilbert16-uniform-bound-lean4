import Mathlib.Topology.Order.Compact
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinablePowers
/-! # Uniform comparison with pure representatives of prepared functions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

theorem argumentCube_isCompact (n : ℕ) : IsCompact (argumentCube n) := by
  convert (isCompact_univ_pi (fun _ : Fin n => (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)))) using 1
  ext x
  simp only [argumentCube, mem_setOf_eq, mem_pi, mem_univ, true_implies, mem_Icc, abs_le]

/-- A finite family of positive strong units has one reciprocal comparison
constant on the entire closed argument cube. -/
theorem positive_units_common_bound {n N : ℕ} (U : Fin N → Space n → ℝ)
    (hc : ∀ i, ContinuousOn (U i) (argumentCube n))
    (hp : ∀ i x, x ∈ argumentCube n → 0 < U i x) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ i x, x ∈ argumentCube n → K⁻¹ ≤ U i x ∧ U i x ≤ K := by
  have hne : (argumentCube n).Nonempty := ⟨0, by simp [argumentCube]⟩
  have hpoint (i : Fin N) :
      ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ argumentCube n, K⁻¹ ≤ U i x ∧ U i x ≤ K := by
    obtain ⟨lo, hlo, hmin⟩ := (argumentCube_isCompact n).exists_isMinOn hne (hc i)
    obtain ⟨hi, hhi, hmax⟩ := (argumentCube_isCompact n).exists_isMaxOn hne (hc i)
    let K := max 1 (max (U i hi) (U i lo)⁻¹)
    have hK : 1 ≤ K := le_max_left _ _
    have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
    refine ⟨K, hK, fun x hx => ⟨?_, ?_⟩⟩
    · have hlow : K⁻¹ ≤ U i lo := (inv_le_comm₀ hKpos (hp i lo hlo)).mpr
        ((le_max_right _ _).trans (le_max_right _ _))
      exact hlow.trans (hmin hx)
    · exact (hmax hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  choose K hK hbound using hpoint
  let M := 1 + ∑ i, K i
  have hnonneg (i : Fin N) : 0 ≤ K i := le_trans zero_le_one (hK i)
  have hsum : 0 ≤ ∑ i, K i := Finset.sum_nonneg (fun i _ => hnonneg i)
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hKM (i : Fin N) : K i ≤ M := by
    have h := Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
    dsimp [M]
    linarith
  refine ⟨M, hM, fun i x hx => ⟨?_, ?_⟩⟩
  · exact (inv_anti₀ (lt_of_lt_of_le zero_lt_one (hK i)) (hKM i)).trans (hbound i x hx).1
  · exact (hbound i x hx).2.trans (hKM i)

theorem PreparedFamily.unit_bounds {n N : ℕ} {C : Set (Space (n + 1))}
    {f : Fin N → Space (n + 1) → ℝ} (P : PreparedFamily C f) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ i y, y ∈ argumentCube P.argumentCount →
      K⁻¹ ≤ P.unit i y ∧ P.unit i y ≤ K := by
  obtain ⟨W, _, hcube, hu⟩ := P.unitNeighborhood
  exact positive_units_common_bound P.unit
    (fun i => (hu i).1.continuousOn.mono hcube) (fun i y hy => (hu i).2 y (hcube hy))

def PreparedFamily.pureRepresentative {n N : ℕ} {C : Set (Space (n + 1))}
    {f : Fin N → Space (n + 1) → ℝ} (P : PreparedFamily C f)
    (i : Fin N) (z : Space (n + 1)) : ℝ :=
  P.coefficient i (Fin.init z) *
    Real.rpow |z (Fin.last n) - P.center (Fin.init z)| (P.exponent i : ℝ)

/-- Every nonnegative prepared datum is comparable with its actual pure
representative, with a single constant for the whole finite family.
Source: 09-subdivision.tex:187–204. -/
theorem PreparedFamily.pure_comparison {n N : ℕ} {C : Set (Space (n + 1))}
    {f : Fin N → Space (n + 1) → ℝ} (P : PreparedFamily C f) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ i z, z ∈ C → 0 ≤ f i z →
      K⁻¹ * (PreparedFamily.pureRepresentative P) i z ≤ f i z ∧
        f i z ≤ K * (PreparedFamily.pureRepresentative P) i z := by
  obtain ⟨K, hK, hbounds⟩ := PreparedFamily.unit_bounds P
  refine ⟨K, hK, fun i z hz hnonneg => ?_⟩
  let y : Space P.argumentCount := fun j => P.argumentCoefficient j (Fin.init z) *
    Real.rpow |z (Fin.last n) - P.center (Fin.init z)| (P.argumentExponent j : ℝ)
  have hy : y ∈ argumentCube P.argumentCount := P.boundedArguments z hz
  have hrepr : f i z = (PreparedFamily.pureRepresentative P) i z * P.unit i y := P.representation i z hz
  have hunitpos : 0 < P.unit i y := by
    obtain ⟨W, _, hcube, hu⟩ := P.unitNeighborhood
    exact (hu i).2 y (hcube hy)
  have hs : 0 ≤ (PreparedFamily.pureRepresentative P) i z := by
    have h := hnonneg
    rw [hrepr] at h
    exact (mul_nonneg_iff_of_pos_right hunitpos).mp h
  have h := hbounds i y hy
  rw [hrepr]
  constructor <;> nlinarith

#print axioms positive_units_common_bound
#print axioms PreparedFamily.pure_comparison

end Hilbert16.ScalarSubdivision
