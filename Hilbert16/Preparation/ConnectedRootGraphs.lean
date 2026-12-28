import Hilbert16.Preparation.CanonicalRootEnumeration
import Hilbert16.Preparation.ConnectedRootCounts
import Hilbert16.Preparation.Statements
/-!
# Ordered analytic root graphs on preconnected parameter sets

Simple interior roots in a fixed compact window can be enumerated by
globally ordered analytic functions over a preconnected parameter set.
The number of graphs is bounded by the degree of the polynomial family.
-/

namespace Hilbert16.Preparation

open Filter Set
open scoped Topology

/-- Simple interior window roots form at most the degree bound many ordered analytic graphs
over a nonempty preconnected parameter set. -/
theorem exists_ordered_analytic_root_graphs_on_preconnected {n d : ℕ}
    {P : Space n → Polynomial ℝ} {S : Set (Space n)} {K : Set ℝ}
    (hS : IsPreconnected S) (hSne : S.Nonempty)
    (hcoeff : ∀ k, AnalyticOnNhd ℝ (fun x => (P x).coeff k) S)
    (hdeg : ∀ a ∈ S, ∀ᶠ x in 𝓝 a, (P x).natDegree ≤ d)
    (hne : ∀ a ∈ S, P a ≠ 0) (hK : IsCompact K)
    (hsimple : ∀ a ∈ S, ∀ b ∈ K,
      (P a).eval b = 0 → (P a).derivative.eval b ≠ 0)
    (hinterior : ∀ a ∈ S, ∀ b ∈ K,
      (P a).eval b = 0 → b ∈ interior K) :
    ∃ (c : ℕ) (g : Fin c → Space n → ℝ), c ≤ d ∧
      (∀ i, AnalyticOnNhd ℝ (g i) S) ∧
      ∀ x ∈ S, StrictMono (fun i => g i x) ∧
        (∀ i, g i x ∈ K ∧ (P x).eval (g i x) = 0) ∧
        ∀ t ∈ K, (P x).eval t = 0 ↔ ∃ i, g i x = t := by
  classical
  obtain ⟨a, ha⟩ := hSne
  let c : ℕ := {t : ℝ | t ∈ K ∧ (P a).eval t = 0}.ncard
  let g : Fin c → Space n → ℝ := fun i x => orderedRoot c (P x) K i
  have hcard (x : Space n) (hx : x ∈ S) :
      {t : ℝ | t ∈ K ∧ (P x).eval t = 0}.ncard = c :=
    analyticPolynomialFamily_ncard_roots_eq_on_preconnected hS hcoeff hdeg hne
      hK hsimple hinterior hx ha
  have hfinite (x : Space n) (hx : x ∈ S) :
      {t : ℝ | t ∈ K ∧ (P x).eval t = 0}.Finite :=
    (Polynomial.finite_setOfPred_isRoot (hne x hx)).subset fun _ ht => ht.2
  have hspec (x : Space n) (hx : x ∈ S) :
      StrictMono (fun i : Fin c => g i x) ∧
        (∀ i, g i x ∈ K ∧ (P x).eval (g i x) = 0) ∧
        ∀ t ∈ K, (P x).eval t = 0 ↔ ∃ i, g i x = t :=
    orderedRoot_spec (hfinite x hx) (hcard x hx)
  refine ⟨c, g, ?_, ?_, hspec⟩
  · by_contra hle
    have hlt : (P a).natDegree < Fintype.card (Fin c) := by
      simpa only [Fintype.card_fin] using
        lt_of_le_of_lt (hdeg a ha).self_of_nhds (lt_of_not_ge hle)
    exact hne a ha (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (P a) (hspec a ha).1.injective (fun i => ((hspec a ha).2.1 i).2) hlt)
  · intro i x hx
    exact analyticAt_orderedRoot (fun k => hcoeff k x hx) (hdeg x hx) (hne x hx)
      hK (hsimple x hx) (hinterior x hx) (hcard x hx) i

end Hilbert16.Preparation
