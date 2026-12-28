import Mathlib.Topology.Compactness.Compact
import Hilbert16.Preparation.PolynomialEvaluation
import Hilbert16.Preparation.PolynomialRootGraph
import Hilbert16.Preparation.Statements
/-!
# Finite analytic root graphs over compact scalar sets

When all base roots in a compact scalar set are simple, finitely many
analytic branches cover every nearby root in that set. Compactness turns
the local graph descriptions and nonvanishing at nonroots into one
parameter neighborhood.
-/

namespace Hilbert16.Preparation

open Filter Set
open scoped Topology

/-- Simple base roots on a compact set give a finite analytic graph cover nearby. -/
theorem exists_compact_analytic_root_graphs {n d : ℕ}
    {P : Space n → Polynomial ℝ} {a : Space n} {K : Set ℝ}
    (hcoeff : ∀ k, AnalyticAt ℝ (fun x => (P x).coeff k) a)
    (hdeg : ∀ᶠ x in 𝓝 a, (P x).natDegree ≤ d)
    (hne : P a ≠ 0) (hK : IsCompact K)
    (hsimple : ∀ b ∈ K, (P a).eval b = 0 → (P a).derivative.eval b ≠ 0) :
    ∃ (I : Finset ℝ) (g : I → Space n → ℝ) (U : Set (Space n)),
      (∀ b, b ∈ I ↔ b ∈ K ∧ (P a).eval b = 0) ∧
      IsOpen U ∧ a ∈ U ∧
      (∀ i, AnalyticOnNhd ℝ (g i) U ∧ g i a = i.val) ∧
      ∀ x ∈ U, Function.Injective (fun i => g i x) ∧
        (∀ i, (P x).eval (g i x) = 0) ∧
        ∀ t ∈ K, (P x).eval t = 0 ↔ ∃ i, g i x = t := by
  classical
  let R : Set ℝ := {b | b ∈ K ∧ (P a).eval b = 0}
  have hR : R.Finite :=
    (Polynomial.finite_setOfPred_isRoot hne).subset fun b hb => hb.2
  let I : Finset ℝ := hR.toFinset
  have hI (b : ℝ) : b ∈ I ↔ b ∈ K ∧ (P a).eval b = 0 := by
    simp only [I, Set.Finite.mem_toFinset, R, Set.mem_setOf_eq]
  have hroot (i : I) : (P a).eval i.val = 0 := ((hI i.val).mp i.property).2
  have hsimpleI (i : I) : (P a).derivative.eval i.val ≠ 0 :=
    hsimple i.val ((hI i.val).mp i.property).1 (hroot i)
  choose g hg hga hrootg hlocal using fun i : I =>
    exists_analytic_polynomial_root hcoeff hdeg (hroot i) (hsimpleI i)
  have hinj : ∀ᶠ x in 𝓝 a, Function.Injective (fun i => g i x) := by
    have hpair : ∀ i j : I, ∀ᶠ x in 𝓝 a, i ≠ j → g i x ≠ g j x := by
      intro i j
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => (h hij).elim
      · have hval : g i a ≠ g j a := by
          rw [hga, hga]
          exact fun h => hij (Subtype.ext h)
        exact (((hg i).continuousAt.ne_iff_eventually_ne (hg j).continuousAt).mp hval).mono
          fun _ h _ => h
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hpair i)] with x hx
    intro i j hij
    by_contra hneij
    exact hx i j hneij hij
  have hcover : ∀ᶠ x in 𝓝 a, ∀ t ∈ K,
      (P x).eval t = 0 → ∃ i, g i x = t := by
    apply hK.eventually_forall_of_forall_eventually
    intro b hb
    by_cases hbase : (P a).eval b = 0
    · let i : I := ⟨b, (hI b).mpr ⟨hb, hbase⟩⟩
      filter_upwards [hlocal i] with z hz hr
      exact ⟨i, (hz.mp hr).symm⟩
    · have hnonzero : ∀ᶠ z : Space n × ℝ in 𝓝 (a, b),
          (P z.1).eval z.2 ≠ 0 :=
        ((analyticAt_polynomialFamily_eval (b := b) hcoeff hdeg).continuousAt.ne_iff_eventually_ne
          continuousAt_const).mp hbase
      filter_upwards [hnonzero] with z hz hr
      exact (hz hr).elim
  have hall : ∀ᶠ x in 𝓝 a,
      (∀ i, AnalyticAt ℝ (g i) x) ∧ Function.Injective (fun i => g i x) ∧
        (∀ i, (P x).eval (g i x) = 0) ∧
        ∀ t ∈ K, (P x).eval t = 0 ↔ ∃ i, g i x = t := by
    filter_upwards [eventually_all.mpr fun i => (hg i).eventually_analyticAt,
      hinj, eventually_all.mpr hrootg, hcover] with x hx hi hr hc
    refine ⟨hx, hi, hr, ?_⟩
    intro t ht
    constructor
    · exact hc t ht
    · rintro ⟨i, rfl⟩
      exact hr i
  obtain ⟨U, hUsub, hU, haU⟩ := mem_nhds_iff.mp hall
  refine ⟨I, g, U, hI, hU, haU, ?_, ?_⟩
  · intro i
    exact ⟨fun x hx => (hUsub hx).1 i, hga i⟩
  · intro x hx
    exact (hUsub hx).2

end Hilbert16.Preparation
