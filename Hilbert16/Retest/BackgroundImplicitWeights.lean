import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ArrayDerivation
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.ChartComposition
import Hilbert16.Retest.DerivativeSupport
import Hilbert16.Retest.FiniteJet
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.HomogeneousTaylor
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PositiveTaylorComposition
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.RawTaylorComposition
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.TaylorExtraction
import Hilbert16.Retest.TaylorGerm
/-!
# Actual implicit weights with background and formal directions

Nonnegative raw support makes exponent-zero extraction an ordinary germ
calculation. Background Taylor images of ambient coefficient jets and full
formal direction matrices define actual finite coefficient arrays. Their
coefficients give multilinear root weights with the selected ordinary root
and Jacobian normalization.
-/

noncomputable section

open scoped BigOperators Pointwise

namespace Hilbert16.Retest

universe u v

variable {n k r : ℕ}

/-- Two nonnegative summands with zero sum both vanish. -/
theorem nonnegative_summands_eq_zero {x y : FlagExponent n}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hsum : x + y = 0) : x = 0 ∧ y = 0 := by
  have hx0 : x = 0 := le_antisymm (by
    calc
      x ≤ x + y := le_add_of_nonneg_right hy
      _ = 0 := hsum) hx
  exact ⟨hx0, by simpa [hx0] using hsum⟩

namespace CoefficientArray

variable {R : Type u} [CommRing R]

/-- Multiplication retains nonnegative exponent support. -/
theorem support_mul_nonnegative (a b : CoefficientArray n R)
    (ha : ∀ g ∈ Function.support a.coeff, 0 ≤ g)
    (hb : ∀ g ∈ Function.support b.coeff, 0 ≤ g) :
    ∀ g ∈ Function.support (a * b).coeff, 0 ≤ g := by
  intro g hg
  rcases support_mul_subset a b hg with ⟨left, hl, right, hr, rfl⟩
  exact add_nonneg (ha left hl) (hb right hr)

/-- The ordinary coefficient of a product is its ordinary product when
both actual raw supports are nonnegative. -/
theorem coeff_mul_zero_of_nonnegative (a b : CoefficientArray n R)
    (ha : ∀ g ∈ Function.support a.coeff, 0 ≤ g)
    (hb : ∀ g ∈ Function.support b.coeff, 0 ≤ g) :
    (a * b).coeff 0 = a.coeff 0 * b.coeff 0 := by
  classical
  rw [coeff_mul]
  apply Finset.sum_eq_single (0, 0)
  · intro p hp hne
    have hp' := Finset.mem_antidiagonal.mp hp
    have hz := nonnegative_summands_eq_zero (ha p.1 hp'.1) (hb p.2 hp'.2.1) hp'.2.2
    exact False.elim (hne (Prod.ext hz.1 hz.2))
  · intro hnot
    by_cases ha0 : a.coeff 0 = 0
    · simp [ha0]
    · have hb0 : b.coeff 0 = 0 := by
        by_contra hn
        exact hnot (Finset.mem_antidiagonal.mpr ⟨ha0, hn, by simp⟩)
      simp [hb0]

/-- Finite products of nonnegative arrays retain nonnegative support. -/
theorem support_prod_fin_nonnegative (a : Fin k → CoefficientArray n R)
    (ha : ∀ j, ∀ g ∈ Function.support (a j).coeff, 0 ≤ g) :
    ∀ g ∈ Function.support (∏ j, a j).coeff, 0 ≤ g := by
  induction k with
  | zero =>
      intro g hg
      by_cases hz : g = 0
      · simp [hz]
      · exact False.elim (hg (by simp [hz]))
  | succ k ih =>
      rw [Fin.prod_univ_succ]
      exact support_mul_nonnegative (a 0) (∏ j : Fin k, a j.succ) (ha 0)
        (ih (fun j => a j.succ) (fun j => ha j.succ))

/-- Ordinary coefficient extraction also commutes with finite products
of nonnegative arrays, including the empty product. -/
theorem coeff_prod_fin_zero_of_nonnegative (a : Fin k → CoefficientArray n R)
    (ha : ∀ j, ∀ g ∈ Function.support (a j).coeff, 0 ≤ g) :
    (∏ j, a j).coeff 0 = ∏ j, (a j).coeff 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.prod_univ_succ,
        coeff_mul_zero_of_nonnegative _ _ (ha 0)
          (support_prod_fin_nonnegative (fun j : Fin k => a j.succ) (fun j => ha j.succ)),
        ih (fun j => a j.succ) (fun j => ha j.succ), Fin.prod_univ_succ]

/-- Any additive submonoid enclosing every summand support also encloses
the support of the actual finite array sum. -/
theorem support_sum_submonoid {ι : Type v} (P : AddSubmonoid (FlagExponent n))
    (s : Finset ι) (a : ι → CoefficientArray n R)
    (ha : ∀ i ∈ s, Function.support (a i).coeff ⊆ P) :
    Function.support (∑ i ∈ s, a i).coeff ⊆ P := by
  classical
  intro g hg
  by_contra hn
  apply hg
  rw [coeff_sum]
  apply Finset.sum_eq_zero
  intro i hi
  by_contra hne
  exact hn (ha i hi hne)

end CoefficientArray

variable {Context : Type v} {c d : OrdinaryChart Context}

namespace OrdinaryChartMap

/-- Positive increments preserve nonnegative raw support under extraction. -/
theorem taylorTransportHom_nonnegative (φ : OrdinaryChartMap c d)
    (Γ : PositiveChartIncrements n c d) (a : CoefficientArray n (ChartGerm d))
    (ha : ∀ g ∈ Function.support a.coeff, 0 ≤ g) :
    ∀ g ∈ Function.support (φ.taylorTransportHom Γ a).coeff, 0 ≤ g := by
  intro g hg
  rcases φ.support_taylorTransportHom_subset Γ a hg with ⟨raw, hr, inc, hi, rfl⟩
  exact add_nonneg (ha raw hr) (nonneg_of_mem_positiveClosure Γ.support_positive hi)

/-- At exponent zero, extraction of a nonnegative raw array is exactly
ordinary pullback. Negative raw exponents are excluded by the hypothesis. -/
theorem taylorTransportHom_coeff_zero_of_nonnegative (φ : OrdinaryChartMap c d)
    (Γ : PositiveChartIncrements n c d) (a : CoefficientArray n (ChartGerm d))
    (ha : ∀ g ∈ Function.support a.coeff, 0 ≤ g) :
    (φ.taylorTransportHom Γ a).coeff 0 = φ.pullback (a.coeff 0) := by
  classical
  rw [φ.taylorTransportHom_coeff_grouped Γ a.prefixLeftFinite Γ.prefixLeftFinite
    Γ.support_positive Set.Subset.rfl a Set.Subset.rfl 0]
  calc
    _ = (φ.taylorGermRingHom Γ (a.coeff 0)).coeff 0 := by
      apply Finset.sum_eq_single (0, 0)
      · intro p hp hne
        have hp' := Finset.mem_antidiagonal.mp hp
        have hz := nonnegative_summands_eq_zero (ha p.1 hp'.1)
          (nonneg_of_mem_positiveClosure Γ.support_positive hp'.2.1) hp'.2.2
        exact False.elim (hne (Prod.ext hz.1 hz.2))
      · intro hnot
        have hz : a.coeff 0 = 0 := by
          by_contra hn
          exact hnot (Finset.mem_antidiagonal.mpr
            ⟨hn, (AddSubmonoid.closure Γ.support).zero_mem, by simp⟩)
        simp [hz]
    _ = _ := φ.taylorGermRingHom_coeff_zero Γ _

/-- Extraction retains any common increment-generated semigroup already
enclosing the raw support. -/
theorem support_taylorTransportHom_subset_closure (φ : OrdinaryChartMap c d)
    (Γ : PositiveChartIncrements n c d) {H : Set (FlagExponent n)}
    (hΓ : Γ.support ⊆ H) (a : CoefficientArray n (ChartGerm d))
    (ha : Function.support a.coeff ⊆ AddSubmonoid.closure H) :
    Function.support (φ.taylorTransportHom Γ a).coeff ⊆ AddSubmonoid.closure H := by
  intro g hg
  rcases φ.support_taylorTransportHom_subset Γ a hg with ⟨raw, hr, inc, hi, rfl⟩
  exact (AddSubmonoid.closure H).add_mem (ha hr) (AddSubmonoid.closure_mono hΓ hi)

/-- The actual coefficient array for a fixed root-slot assignment:
background-extracted ambient jets times all formal direction entries. -/
def backgroundDirectionCoefficient (φ : OrdinaryChartMap c d)
    (Γ : PositiveChartIncrements n c d)
    (M : Fin d.dimension → Fin r → CoefficientArray n (ChartGerm c))
    (k : ℕ) (α : Fin k → Fin r) (Q : CoefficientArray n (ChartGerm d)) :
    CoefficientArray n (ChartGerm c) :=
  CoefficientArray.constantHom n (ChartGerm c) (ChartGerm.taylorNormalization c k) *
    ∑ β : Fin k → Fin d.dimension,
      φ.taylorTransportHom Γ
          (CoefficientArray.coefficientMap (ChartGerm.iteratedJet (List.ofFn β)) Q) *
        ∏ j, M (β j) (α j)

/-- Its ordinary coefficient depends only on ordinary matrix entries and
the ordinary ambient coefficient jets, regardless of positive background. -/
theorem backgroundDirectionCoefficient_coeff_zero (φ : OrdinaryChartMap c d)
    (Γ : PositiveChartIncrements n c d)
    (M : Fin d.dimension → Fin r → CoefficientArray n (ChartGerm c))
    (hM : ∀ i j, ∀ g ∈ Function.support (M i j).coeff, 0 ≤ g)
    (k : ℕ) (α : Fin k → Fin r) (Q : CoefficientArray n (ChartGerm d))
    (hQ : ∀ g ∈ Function.support Q.coeff, 0 ≤ g) :
    (φ.backgroundDirectionCoefficient Γ M k α Q).coeff 0 =
      ChartGerm.taylorNormalization c k *
        ∑ β : Fin k → Fin d.dimension,
          φ.pullback (ChartGerm.iteratedJet (List.ofFn β) (Q.coeff 0)) *
            ∏ j, (M (β j) (α j)).coeff 0 := by
  classical
  have hjet (β : Fin k → Fin d.dimension) :
      ∀ g ∈ Function.support
        (CoefficientArray.coefficientMap (ChartGerm.iteratedJet (List.ofFn β)) Q).coeff, 0 ≤ g :=
    fun g hg => hQ g (CoefficientArray.support_coefficientMap_subset _ Q hg)
  rw [backgroundDirectionCoefficient, CoefficientArray.coeff_constantHom_mul,
    CoefficientArray.coeff_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro β _
  rw [CoefficientArray.coeff_mul_zero_of_nonnegative _ _
      (φ.taylorTransportHom_nonnegative Γ _ (hjet β))
      (CoefficientArray.support_prod_fin_nonnegative _ (fun j => hM (β j) (α j))),
    φ.taylorTransportHom_coeff_zero_of_nonnegative Γ _ (hjet β),
    CoefficientArray.coeff_coefficientMap,
    CoefficientArray.coeff_prod_fin_zero_of_nonnegative _ (fun j => hM (β j) (α j))]

/-- A common seed semigroup encloses these actual coefficient arrays
uniformly in the root degree and the root/ambient assignments. -/
theorem support_backgroundDirectionCoefficient_subset (φ : OrdinaryChartMap c d)
    (Γ : PositiveChartIncrements n c d)
    (M : Fin d.dimension → Fin r → CoefficientArray n (ChartGerm c))
    {H : Set (FlagExponent n)} (hΓ : Γ.support ⊆ H)
    (hM : ∀ i j, Function.support (M i j).coeff ⊆ AddSubmonoid.closure H)
    (k : ℕ) (α : Fin k → Fin r) (Q : CoefficientArray n (ChartGerm d))
    (hQ : Function.support Q.coeff ⊆ AddSubmonoid.closure H) :
    Function.support (φ.backgroundDirectionCoefficient Γ M k α Q).coeff ⊆
      AddSubmonoid.closure H := by
  classical
  intro g hg
  change (φ.backgroundDirectionCoefficient Γ M k α Q).coeff g ≠ 0 at hg
  rw [backgroundDirectionCoefficient, CoefficientArray.coeff_constantHom_mul] at hg
  have hsum : (∑ β : Fin k → Fin d.dimension,
      φ.taylorTransportHom Γ
        (CoefficientArray.coefficientMap (ChartGerm.iteratedJet (List.ofFn β)) Q) *
        ∏ j, M (β j) (α j)).coeff g ≠ 0 := by
    intro hz
    exact hg (by rw [hz, mul_zero])
  apply CoefficientArray.support_sum_submonoid (AddSubmonoid.closure H) Finset.univ _ _ hsum
  intro β _ output hout
  rcases CoefficientArray.support_mul_subset _ _ hout with ⟨left, hl, right, hr, rfl⟩
  apply (AddSubmonoid.closure H).add_mem
  · exact φ.support_taylorTransportHom_subset_closure Γ hΓ _
      ((CoefficientArray.support_coefficientMap_subset _ Q).trans hQ) hl
  · exact CoefficientArray.support_prod_fin_submonoid (AddSubmonoid.closure H)
      (fun j => M (β j) (α j)) (fun j => hM (β j) (α j)) hr

/-- Degree zero retains exactly the full background-extracted equation. -/
theorem backgroundDirectionCoefficient_degree_zero (φ : OrdinaryChartMap c d)
    (Γ : PositiveChartIncrements n c d)
    (M : Fin d.dimension → Fin r → CoefficientArray n (ChartGerm c))
    (α : Fin 0 → Fin r) (Q : CoefficientArray n (ChartGerm d)) :
    φ.backgroundDirectionCoefficient Γ M 0 α Q = φ.taylorTransportHom Γ Q := by
  have hid : CoefficientArray.coefficientMap (AddMonoidHom.id (ChartGerm d)) Q = Q := by
    apply CoefficientArray.ext
    rfl
  simp [backgroundDirectionCoefficient, ChartGerm.iteratedJet, hid]

/-- Actual multilinear root weights obtained from the defined finite
coefficient arrays, one vector equation component at a time. -/
def backgroundRootTerm (φ : OrdinaryChartMap c d) (Γ : PositiveChartIncrements n c d)
    (M : Fin d.dimension → Fin r → CoefficientArray n (ChartGerm c))
    (Q : Fin r → CoefficientArray n (ChartGerm d)) (seed : FlagExponent n) (k : ℕ) :
    MultilinearMap (ChartGerm c) (fun _ : Fin k => Fin r → ChartGerm c)
      (Fin r → ChartGerm c) :=
  MultilinearMap.pi (fun i => ∑ α : Fin k → Fin r,
    (MultilinearMap.mkPiRing (ChartGerm c) (Fin k)
      ((φ.backgroundDirectionCoefficient Γ M k α (Q i)).coeff seed)).compLinearMap
        (fun j => (LinearMap.proj (α j) :
          (Fin r → ChartGerm c) →ₗ[ChartGerm c] ChartGerm c)))

/-- The weight is the finite coordinate contraction of its actual
coefficient germs with the supplied root vectors. -/
theorem backgroundRootTerm_apply (φ : OrdinaryChartMap c d)
    (Γ : PositiveChartIncrements n c d)
    (M : Fin d.dimension → Fin r → CoefficientArray n (ChartGerm c))
    (Q : Fin r → CoefficientArray n (ChartGerm d)) (seed : FlagExponent n) (k : ℕ)
    (v : Fin k → Fin r → ChartGerm c) (i : Fin r) :
    φ.backgroundRootTerm Γ M Q seed k v i =
      ∑ α : Fin k → Fin r,
        (φ.backgroundDirectionCoefficient Γ M k α (Q i)).coeff seed * ∏ j, v j (α j) := by
  classical
  simp only [backgroundRootTerm, MultilinearMap.pi_apply, sum_apply,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply,
    LinearMap.proj_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro α _
  ac_rfl

/-- The ordinary degree-zero weight is exactly the selected ordinary
root equation, with no contribution from positive background increments. -/
theorem backgroundRootTerm_zero_degree_zero (φ : OrdinaryChartMap c d)
    (Γ : PositiveChartIncrements n c d)
    (M : Fin d.dimension → Fin r → CoefficientArray n (ChartGerm c))
    (Q : Fin r → CoefficientArray n (ChartGerm d))
    (hQ : ∀ i, ∀ g ∈ Function.support (Q i).coeff, 0 ≤ g)
    (v : Fin 0 → Fin r → ChartGerm c) :
    φ.backgroundRootTerm Γ M Q 0 0 v = fun i => φ.pullback ((Q i).coeff 0) := by
  funext i
  rw [backgroundRootTerm_apply]
  simp only [backgroundDirectionCoefficient_degree_zero, Fin.prod_univ_zero, mul_one]
  simpa using φ.taylorTransportHom_coeff_zero_of_nonnegative Γ (Q i) (hQ i)

/-- The computed ordinary root Jacobian is the actual degree-one weight
at exponent zero. -/
def backgroundRootJacobian (φ : OrdinaryChartMap c d)
    (Γ : PositiveChartIncrements n c d)
    (M : Fin d.dimension → Fin r → CoefficientArray n (ChartGerm c))
    (Q : Fin r → CoefficientArray n (ChartGerm d)) :
    (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin r → ChartGerm c) :=
  (MultilinearMap.ofSubsingleton (ChartGerm c) (Fin r → ChartGerm c)
    (Fin r → ChartGerm c) (0 : Fin 1)).symm (φ.backgroundRootTerm Γ M Q 0 1)

/-- The ordinary Jacobian uses only actual ordinary matrix entries and
ambient coefficient jets; its displayed formula contains no background. -/
theorem backgroundRootJacobian_apply (φ : OrdinaryChartMap c d)
    (Γ : PositiveChartIncrements n c d)
    (M : Fin d.dimension → Fin r → CoefficientArray n (ChartGerm c))
    (hM : ∀ i j, ∀ g ∈ Function.support (M i j).coeff, 0 ≤ g)
    (Q : Fin r → CoefficientArray n (ChartGerm d))
    (hQ : ∀ i, ∀ g ∈ Function.support (Q i).coeff, 0 ≤ g)
    (v : Fin r → ChartGerm c) (i : Fin r) :
    φ.backgroundRootJacobian Γ M Q v i =
      ∑ α : Fin 1 → Fin r,
        (ChartGerm.taylorNormalization c 1 *
          ∑ β : Fin 1 → Fin d.dimension,
            φ.pullback (ChartGerm.iteratedJet (List.ofFn β) ((Q i).coeff 0)) *
              ∏ j, (M (β j) (α j)).coeff 0) * ∏ j, v (α j) := by
  change φ.backgroundRootTerm Γ M Q 0 1 (fun _ => v) i = _
  rw [backgroundRootTerm_apply]
  simp_rw [backgroundDirectionCoefficient_coeff_zero φ Γ M hM _ _ (Q i) (hQ i)]

/-- Every singleton root tuple is evaluated by that computed Jacobian. -/
theorem backgroundRootTerm_zero_degree_one (φ : OrdinaryChartMap c d)
    (Γ : PositiveChartIncrements n c d)
    (M : Fin d.dimension → Fin r → CoefficientArray n (ChartGerm c))
    (Q : Fin r → CoefficientArray n (ChartGerm d))
    (v : Fin 1 → Fin r → ChartGerm c) :
    φ.backgroundRootTerm Γ M Q 0 1 v = φ.backgroundRootJacobian Γ M Q (v 0) := by
  change φ.backgroundRootTerm Γ M Q 0 1 v = φ.backgroundRootTerm Γ M Q 0 1 (fun _ => v 0)
  congr 1
  funext j
  exact congrArg v (Subsingleton.elim j 0)

/-- Normalize the actual background and formal-matrix weights by the
selected ordinary inverse Jacobian. -/
def normalizedBackgroundRootTerm (φ : OrdinaryChartMap c d)
    (Γ : PositiveChartIncrements n c d)
    (M : Fin d.dimension → Fin r → CoefficientArray n (ChartGerm c))
    (J : (Fin r → ChartGerm c) ≃ₗ[ChartGerm c] (Fin r → ChartGerm c))
    (Q : Fin r → CoefficientArray n (ChartGerm d)) (seed : FlagExponent n) (k : ℕ) :
    MultilinearMap (ChartGerm c) (fun _ : Fin k => Fin r → ChartGerm c)
      (Fin r → ChartGerm c) :=
  (-J.symm.toLinearMap).compMultilinearMap (φ.backgroundRootTerm Γ M Q seed k)

@[simp]
theorem normalizedBackgroundRootTerm_apply (φ : OrdinaryChartMap c d)
    (Γ : PositiveChartIncrements n c d)
    (M : Fin d.dimension → Fin r → CoefficientArray n (ChartGerm c))
    (J : (Fin r → ChartGerm c) ≃ₗ[ChartGerm c] (Fin r → ChartGerm c))
    (Q : Fin r → CoefficientArray n (ChartGerm d)) (seed : FlagExponent n) (k : ℕ)
    (v : Fin k → Fin r → ChartGerm c) :
    φ.normalizedBackgroundRootTerm Γ M J Q seed k v =
      -J.symm (φ.backgroundRootTerm Γ M Q seed k v) := rfl

/-- The selected ordinary root cancels the zero-seed constant weight. -/
theorem normalizedBackgroundRootTerm_degree_zero (φ : OrdinaryChartMap c d)
    (Γ : PositiveChartIncrements n c d)
    (M : Fin d.dimension → Fin r → CoefficientArray n (ChartGerm c))
    (J : (Fin r → ChartGerm c) ≃ₗ[ChartGerm c] (Fin r → ChartGerm c))
    (Q : Fin r → CoefficientArray n (ChartGerm d))
    (hQ : ∀ i, ∀ g ∈ Function.support (Q i).coeff, 0 ≤ g)
    (hroot : ∀ i, φ.pullback ((Q i).coeff 0) = 0) (v : Fin 0 → Fin r → ChartGerm c) :
    φ.normalizedBackgroundRootTerm Γ M J Q 0 0 v = 0 := by
  rw [normalizedBackgroundRootTerm_apply, backgroundRootTerm_zero_degree_zero φ Γ M Q hQ v]
  have hz : (fun i => φ.pullback ((Q i).coeff 0)) = 0 := funext hroot
  rw [hz, map_zero, neg_zero]

/-- The actual selected inverse cancels the zero-seed linear weight. -/
theorem normalizedBackgroundRootTerm_degree_one (φ : OrdinaryChartMap c d)
    (Γ : PositiveChartIncrements n c d)
    (M : Fin d.dimension → Fin r → CoefficientArray n (ChartGerm c))
    (J : (Fin r → ChartGerm c) ≃ₗ[ChartGerm c] (Fin r → ChartGerm c))
    (Q : Fin r → CoefficientArray n (ChartGerm d))
    (hJ : J.toLinearMap = φ.backgroundRootJacobian Γ M Q)
    (v : Fin 1 → Fin r → ChartGerm c) :
    φ.normalizedBackgroundRootTerm Γ M J Q 0 1 v = -v 0 := by
  rw [normalizedBackgroundRootTerm_apply, backgroundRootTerm_zero_degree_one, ← hJ]
  simp

end OrdinaryChartMap

#print axioms nonnegative_summands_eq_zero
#print axioms CoefficientArray.support_mul_nonnegative
#print axioms CoefficientArray.coeff_mul_zero_of_nonnegative
#print axioms CoefficientArray.support_prod_fin_nonnegative
#print axioms CoefficientArray.coeff_prod_fin_zero_of_nonnegative
#print axioms CoefficientArray.support_sum_submonoid
#print axioms OrdinaryChartMap.taylorTransportHom_nonnegative
#print axioms OrdinaryChartMap.taylorTransportHom_coeff_zero_of_nonnegative
#print axioms OrdinaryChartMap.support_taylorTransportHom_subset_closure
#print axioms OrdinaryChartMap.backgroundDirectionCoefficient
#print axioms OrdinaryChartMap.backgroundDirectionCoefficient_coeff_zero
#print axioms OrdinaryChartMap.support_backgroundDirectionCoefficient_subset
#print axioms OrdinaryChartMap.backgroundDirectionCoefficient_degree_zero
#print axioms OrdinaryChartMap.backgroundRootTerm
#print axioms OrdinaryChartMap.backgroundRootTerm_apply
#print axioms OrdinaryChartMap.backgroundRootTerm_zero_degree_zero
#print axioms OrdinaryChartMap.backgroundRootJacobian
#print axioms OrdinaryChartMap.backgroundRootJacobian_apply
#print axioms OrdinaryChartMap.backgroundRootTerm_zero_degree_one
#print axioms OrdinaryChartMap.normalizedBackgroundRootTerm
#print axioms OrdinaryChartMap.normalizedBackgroundRootTerm_apply
#print axioms OrdinaryChartMap.normalizedBackgroundRootTerm_degree_zero
#print axioms OrdinaryChartMap.normalizedBackgroundRootTerm_degree_one

end Hilbert16.Retest
