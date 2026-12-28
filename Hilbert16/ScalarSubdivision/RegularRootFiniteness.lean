import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.DiscreteSubset
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.UniformBoxRealJets
/-! # Finiteness of full regular critical-root fibers -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- A positive derivative margin makes the full compact candidate-root
set finite, including when the underlying function is identically zero
on some other parameter fibers.
Source: 09-subdivision.tex:433–452. -/
theorem finite_regular_roots_on_compact {f g : ℝ → ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hderiv : ∀ t ∈ K, HasDerivAt f (g t) t) {m : ℝ} (hm : 0 < m) :
    {t : ℝ | t ∈ K ∧ f t = 0 ∧ m ≤ |g t|}.Finite := by
  let S : Set ℝ := {t | t ∈ K ∧ f t = 0 ∧ m ≤ |g t|}
  have hclosed : IsClosed S := by
    have hzero : IsClosed {t ∈ K | f t = 0} :=
      hK.isClosed.isClosed_eq hf continuousOn_const
    have hmargin : IsClosed {t ∈ K | m ≤ |g t|} :=
      hK.isClosed.isClosed_le continuousOn_const hg.abs
    convert hzero.inter hmargin using 1
    ext t
    simp only [S, mem_setOf_eq, mem_inter_iff]
    tauto
  have hcompact : IsCompact S := hK.of_isClosed_subset hclosed (fun _ ht => ht.1)
  apply hcompact.finite
  apply isDiscrete_iff_nhdsNE.mpr
  intro t ht
  have hgzero : g t ≠ 0 := by
    intro heq
    have hmargin := ht.2.2
    rw [heq, abs_zero] at hmargin
    linarith
  have hne : ∀ᶠ u in 𝓝[≠] t, u ∉ S :=
    ((hderiv t ht.1).eventually_ne hgzero).mono (fun u hu hmem => hu hmem.2.1)
  exact Filter.inf_principal_eq_bot.mpr hne

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The full candidate-center fiber of an arbitrary actual box is finite
before lower-jet restrictions are imposed.
Source: 09-subdivision.tex:433–452. -/
theorem UniformBoxForm.finite_critical_roots (B : UniformBoxForm P) (n : ℕ)
    {x : Space (a + 2)} (hx : x ∈ P.region) {θ : ℝ} (hθ : 0 < θ) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := (P.coordinate x).1
    {t : ℝ | t ∈ Icc (-(3 * B.radius / 2)) (3 * B.radius / 2) ∧
      iteratedDeriv n (B.extension p τ) (t : ℂ) = 0 ∧
      θ * B.scale p τ ≤ ‖iteratedDeriv (n + 1) (B.extension p τ) (t : ℂ)‖}.Finite := by
  dsimp only
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let τ := (P.coordinate x).1
  let K : Set ℝ := Icc (-(3 * B.radius / 2)) (3 * B.radius / 2)
  have hroom (t : ℝ) (ht : t ∈ K) : |t| < 2 * B.radius :=
    (abs_le.mpr ht).trans_lt (by linarith [B.radius_positive])
  have hfinite := finite_regular_roots_on_compact (f := boxRealJet B n p τ)
    (g := boxRealJet B (n + 1) p τ) (K := K) isCompact_Icc
    (fun t ht => (boxRealJet_hasDerivAt B p τ n (hroom t ht)).continuousAt.continuousWithinAt)
    (fun t ht => (boxRealJet_hasDerivAt B p τ (n + 1) (hroom t ht)).continuousAt.continuousWithinAt)
    (fun t ht => boxRealJet_hasDerivAt B p τ n (hroom t ht))
    (mul_pos hθ (B.scale_positive x hx))
  apply hfinite.subset
  intro t ht
  refine ⟨ht.1, congrArg Complex.re ht.2.1, ?_⟩
  rw [boxRealJet_abs_eq_norm B hx (n + 1) (hroom t ht.1)]
  exact ht.2.2

#print axioms finite_regular_roots_on_compact
#print axioms UniformBoxForm.finite_critical_roots

end Hilbert16.ScalarSubdivision
