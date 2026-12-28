import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateTaylorPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# A fiber composition without fibers
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-! Polynomials in `k + 1` variables all of whose monomials have exponent `0` in the last variable. -/

private theorem lastFree_add {k : ℕ} {p q : MvPolynomial (Fin (k + 1)) ℂ}
    (hp : ∀ d ∈ p.support, d (Fin.last k) = 0) (hq : ∀ d ∈ q.support, d (Fin.last k) = 0) :
    ∀ d ∈ (p + q).support, d (Fin.last k) = 0 := by
  classical
  intro d hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
  · exact hp d h
  · exact hq d h

private theorem lastFree_mul {k : ℕ} {p q : MvPolynomial (Fin (k + 1)) ℂ}
    (hp : ∀ d ∈ p.support, d (Fin.last k) = 0) (hq : ∀ d ∈ q.support, d (Fin.last k) = 0) :
    ∀ d ∈ (p * q).support, d (Fin.last k) = 0 := by
  classical
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hd)
  simp [hp a ha, hq b hb]

private theorem lastFree_C {k : ℕ} (c : ℂ) :
    ∀ d ∈ (MvPolynomial.C c : MvPolynomial (Fin (k + 1)) ℂ).support, d (Fin.last k) = 0 := by
  classical
  intro d hd
  rw [MvPolynomial.support_C] at hd
  split_ifs at hd with hc
  · simp at hd
  · rw [Finset.mem_singleton] at hd
    subst hd
    simp

private theorem lastFree_X {k : ℕ} {j : Fin (k + 1)} (hj : j ≠ Fin.last k) :
    ∀ d ∈ (MvPolynomial.X j : MvPolynomial (Fin (k + 1)) ℂ).support, d (Fin.last k) = 0 := by
  intro d hd
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
  subst hd
  simp [hj]

private theorem lastFree_monomial {k : ℕ} (e : Fin (k + 1) →₀ ℕ) (c : ℂ)
    (h : c ≠ 0 → e (Fin.last k) = 0) :
    ∀ d ∈ (MvPolynomial.monomial e c : MvPolynomial (Fin (k + 1)) ℂ).support,
      d (Fin.last k) = 0 := by
  classical
  intro d hd
  by_cases hc : c = 0
  · subst hc
    simp at hd
  · have hde : d = e := by simpa [MvPolynomial.support_monomial, hc] using hd
    subst hde
    exact h hc

private theorem lastFree_finiteFastPolynomial {k : ℕ} (N : ℕ) (c : (Fin (k + 1) → ℕ) → ℂ)
    (hc : ∀ ν : Fin (k + 1) → ℕ, c ν ≠ 0 → ν (Fin.last k) = 0) :
    ∀ d ∈ (finiteFastPolynomial N c).support, d (Fin.last k) = 0 := by
  intro d hd
  unfold finiteFastPolynomial at hd
  obtain ⟨μ, -, hμ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
  exact lastFree_monomial _ _ (fun h => hc (fun i => (μ i).val) h) d hμ

private theorem lastFree_mixedFiberPolynomial (S : MixedSpec) (φ : MixedFastIndex S → ℂ)
    (t : ℕ → MixedFastIndex S → ℂ) (ht : ∀ k, 1 ≤ k → t k = 0) (N : ℕ) :
    ∀ d ∈ (mixedFiberPolynomial S φ t N).support,
      d (Fin.last (S.left.count + S.right.count)) = 0 := by
  unfold mixedFiberPolynomial
  refine lastFree_finiteFastPolynomial N _ ?_
  intro ν hν
  by_contra hlast
  apply hν
  simp only [hlast, ↓reduceIte]
  rw [ht _ (Nat.one_le_iff_ne_zero.mpr hlast)]
  rfl

private theorem lastFree_eval₂ {k : ℕ} (f : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ)
    (hf : ∀ i, ∀ d ∈ (f i).support, d (Fin.last k) = 0) (p : MvPolynomial (Fin (k + 1)) ℂ) :
    ∀ d ∈ (MvPolynomial.eval₂Hom MvPolynomial.C f p).support, d (Fin.last k) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.eval₂Hom_C]; exact lastFree_C a
  | add p q hp hq => rw [map_add]; exact lastFree_add hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.eval₂Hom_X']; exact lastFree_mul hp (hf i)

private theorem coeff_eq_zero_of_lastFree {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℂ)
    (μ : Fin k → ℕ) {m : ℕ} (hm : 1 ≤ m) (hp : ∀ d ∈ p.support, d (Fin.last k) = 0) :
    p.coeff (Finsupp.equivFunOnFinite.symm (Fin.append μ (fun _ : Fin 1 => m))) = 0 := by
  by_contra hne
  have h := hp _ (MvPolynomial.mem_support_iff.mpr hne)
  rw [Finsupp.coe_equivFunOnFinite_symm] at h
  have hl : Fin.append μ (fun _ : Fin 1 => m) (Fin.last k) = m :=
    Fin.append_right μ (fun _ : Fin 1 => m) 0
  rw [hl] at h
  omega

/- Proof sketch (formal). With all fibers below `1` only (`t k = 0` for `1 ≤ k`; `t 0` is never read by
`mixedFiberPolynomial`), the fiber polynomial `P` contains no monomial with a positive last exponent, and neither do the
variables `X ⟨i, _⟩`, `i < n`, substituted for the layer variables; so the substituted Taylor polynomial lies in the subalgebra of
polynomials without the last variable (`MvPolynomial.eval₂Hom` of polynomials in `MvPolynomial.rename (Fin.castSucc)`-range, or
`MvPolynomial.vars` / degree in the last variable is `0`), and its coefficient at an exponent with last entry `m ≥ 1` is zero. -/
/-- Without positive fibers, a fiber composition vanishes at every positive fiber order. -/
theorem mixedFiberComposition_no_fibers (S : MixedSpec) (F : MixedFastIndex S → ℂ → ℂ) (φ : MixedFastIndex S → ℂ)
    (t : ℕ → MixedFastIndex S → ℂ) (ht : ∀ k, 1 ≤ k → t k = 0) {m : ℕ} (hm : 1 ≤ m) (μ : MixedFastIndex S) :
    mixedFiberComposition S F φ t m μ = 0 := by
  dsimp only [mixedFiberComposition]
  apply coeff_eq_zero_of_lastFree _ _ hm
  refine lastFree_eval₂ _ (fun i => ?_) _
  split_ifs with h
  · apply lastFree_X
    intro heq
    simp [Fin.ext_iff] at heq
    omega
  · exact lastFree_mixedFiberPolynomial S φ t ht _

end Hilbert16.MixedLayers
