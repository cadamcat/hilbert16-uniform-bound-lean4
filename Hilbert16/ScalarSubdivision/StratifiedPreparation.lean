import Hilbert16.Blueprint.Interfaces.SimultaneousPreparation
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoefficientStrata
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PreparedRadii
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
/-! # Simultaneous preparation retaining the coefficient strata -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

/-- Each prepared cell retains its parent coefficient stratum. The cover
omits only the zero clock, before selecting open physical clock fibers.
Source: 09-subdivision.tex:158–204. -/
structure StratifiedPreparation {a r N : ℕ} {B : Set (Space (a + 1))}
    {coefficient : Fin r → Space (a + 1) → ℝ}
    (S : RegularCoefficientStrata B coefficient) (f : Fin N → Space (a + 1) → ℝ) where
  count : ℕ
  cell : Fin count → Set (Space (a + 1))
  parent : Fin count → Fin S.count
  subset : ∀ k, cell k ⊆ S.base (parent k)
  analyticCell : ∀ k, IsAnalyticCell (cell k)
  definableCell : ∀ k, GloballySubanalytic (cell k)
  prepared : ∀ k, PreparedFamily (cell k) f
  covers : ∀ z, (z ∈ B ∧ z (Fin.last a) ≠ 0) ↔ ∃ k, z ∈ cell k

theorem stratifiedPreparation_of_preparation (hPrep : SimultaneousPreparation)
    {a r N : ℕ} {B : Set (Space (a + 1))}
    {coefficient : Fin r → Space (a + 1) → ℝ}
    (S : RegularCoefficientStrata B coefficient) (f : Fin N → Space (a + 1) → ℝ)
    (hf : ∀ i, GloballySubanalyticOn B (f i)) : Nonempty (StratifiedPreparation S f) := by
  classical
  have hex (s : Fin S.count) := hPrep a N (S.base s) f (S.baseDefinable s)
    (fun i => globallySubanalyticOn_mono (hf i) (S.baseDefinable s) (S.subset s))
  choose D hD using hex
  let Q (s : Fin S.count) (k : Fin (D s).count) := Classical.choice (hD s k)
  let I := (s : Fin S.count) × Fin (D s).count
  let e := Fintype.equivFin I
  let atIndex (k : Fin (Fintype.card I)) := e.symm k
  refine ⟨{
    count := Fintype.card I
    cell := fun k => (D (atIndex k).1).cell (atIndex k).2
    parent := fun k => (atIndex k).1
    subset := ?_
    analyticCell := fun k => (D (atIndex k).1).analyticCell (atIndex k).2
    definableCell := fun k => (D (atIndex k).1).definableCell (atIndex k).2
    prepared := fun k => Q (atIndex k).1 (atIndex k).2
    covers := ?_ }⟩
  · intro k z hz
    exact ((D (atIndex k).1).cover z).mpr ⟨(atIndex k).2, hz⟩ |>.1
  · intro z
    constructor
    · rintro ⟨hz, hn⟩
      obtain ⟨s, hs⟩ := (S.covers z).mp hz
      obtain ⟨k, hk⟩ := ((D s).cover z).mp ⟨hs, hn⟩
      refine ⟨e ⟨s, k⟩, ?_⟩
      have heq := e.symm_apply_apply (⟨s, k⟩ : I)
      change z ∈ (fun t : I => (D t.1).cell t.2) (e.symm (e ⟨s, k⟩))
      rw [heq]
      exact hk
    · rintro ⟨k, hk⟩
      have hmem := ((D (atIndex k).1).cover z).mpr ⟨(atIndex k).2, hk⟩
      exact ⟨S.subset _ hmem.1, hmem.2⟩

theorem stratifiedPreparation {a r N : ℕ} {B : Set (Space (a + 1))}
    {coefficient : Fin r → Space (a + 1) → ℝ}
    (S : RegularCoefficientStrata B coefficient) (f : Fin N → Space (a + 1) → ℝ)
    (hf : ∀ i, GloballySubanalyticOn B (f i)) : Nonempty (StratifiedPreparation S f) :=
  stratifiedPreparation_of_preparation Hilbert16.Blueprint.Packages.simultaneous_preparation S f hf

theorem StratifiedPreparation.coefficient_zero_or_nonzero
    {a r N : ℕ} {B : Set (Space (a + 1))} {coefficient : Fin r → Space (a + 1) → ℝ}
    {S : RegularCoefficientStrata B coefficient} {f : Fin N → Space (a + 1) → ℝ}
    (E : StratifiedPreparation S f) (k : Fin E.count) (i : Fin r) :
    (∀ z ∈ E.cell k, coefficient i z = 0) ∨
      (∀ z ∈ E.cell k, coefficient i z ≠ 0) := by
  rcases S.zero_or_nonzero (E.parent k) i with h | h
  · exact Or.inl (fun z hz => h z (E.subset k hz))
  · exact Or.inr (fun z hz => h z (E.subset k hz))

/-- A single comparison constant works for every datum on every cell,
even when the cells were prepared separately on different zero strata. -/
theorem StratifiedPreparation.pure_comparison
    {a r N : ℕ} {B : Set (Space (a + 1))} {coefficient : Fin r → Space (a + 1) → ℝ}
    {S : RegularCoefficientStrata B coefficient} {f : Fin N → Space (a + 1) → ℝ}
    (E : StratifiedPreparation S f) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ k i z, z ∈ E.cell k → 0 ≤ f i z →
      K⁻¹ * PreparedFamily.pureRepresentative (E.prepared k) i z ≤ f i z ∧
        f i z ≤ K * PreparedFamily.pureRepresentative (E.prepared k) i z := by
  classical
  choose K hK hbound using (fun k => PreparedFamily.pure_comparison (E.prepared k))
  let M := 1 + ∑ k, K k
  have hnonneg (k : Fin E.count) : 0 ≤ K k := le_trans zero_le_one (hK k)
  have hsum : 0 ≤ ∑ k, K k := Finset.sum_nonneg (fun k _ => hnonneg k)
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hKM (k : Fin E.count) : K k ≤ M := by
    have h := Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ k)
    dsimp [M]
    linarith
  refine ⟨M, hM, fun k i z hz hn => ?_⟩
  have h := hbound k i z hz hn
  have hs : 0 ≤ PreparedFamily.pureRepresentative (E.prepared k) i z :=
    (mul_nonneg_iff_of_pos_left (lt_of_lt_of_le zero_lt_one (hK k))).mp (hn.trans h.2)
  exact ⟨(mul_le_mul_of_nonneg_right
    (inv_anti₀ (lt_of_lt_of_le zero_lt_one (hK k)) (hKM k)) hs).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right (hKM k) hs)⟩

#print axioms stratifiedPreparation_of_preparation
#print axioms stratifiedPreparation
#print axioms StratifiedPreparation.pure_comparison

end Hilbert16.ScalarSubdivision
