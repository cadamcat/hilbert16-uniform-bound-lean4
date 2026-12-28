import Mathlib.Data.Finset.Sort
import Hilbert16.Preparation.OrderedRootGraphs
import Hilbert16.Preparation.RootCountStability
import Hilbert16.Preparation.Statements
/-!
# Canonical analytic enumeration of real roots

The increasing enumeration of the roots in a fixed scalar window agrees
locally with the analytic branches of simple interior roots.
-/

namespace Hilbert16.Preparation

open Filter Set
open scoped Topology

/-- Increasingly enumerate the window roots when their finite count is `c`, and use zero otherwise. -/
noncomputable def orderedRoot (c : ℕ) (P : Polynomial ℝ) (K : Set ℝ) : Fin c → ℝ := by
  classical
  let R : Set ℝ := {t | t ∈ K ∧ P.eval t = 0}
  exact if h : R.Finite ∧ R.ncard = c then
    (h.1.toFinset.orderEmbOfFin
      ((Set.ncard_eq_toFinset_card R h.1).symm.trans h.2) : Fin c → ℝ)
  else fun _ => 0

/-- A strictly increasing list of the correct number of window roots is the canonical list. -/
theorem orderedRoot_eq_of_strictMono {c : ℕ} {P : Polynomial ℝ} {K : Set ℝ}
    (hfinite : {t : ℝ | t ∈ K ∧ P.eval t = 0}.Finite)
    (hcard : {t : ℝ | t ∈ K ∧ P.eval t = 0}.ncard = c)
    {f : Fin c → ℝ} (hroots : ∀ i, f i ∈ K ∧ P.eval (f i) = 0)
    (hmono : StrictMono f) : orderedRoot c P K = f := by
  classical
  unfold orderedRoot
  dsimp only
  rw [dite_eq_left ⟨hfinite, hcard⟩]
  exact (Finset.orderEmbOfFin_unique
    ((Set.ncard_eq_toFinset_card _ hfinite).symm.trans hcard)
    (fun i => hfinite.mem_toFinset.mpr (hroots i)) hmono).symm

/-- The canonical list is strictly increasing and contains exactly the window roots. -/
theorem orderedRoot_spec {c : ℕ} {P : Polynomial ℝ} {K : Set ℝ}
    (hfinite : {t : ℝ | t ∈ K ∧ P.eval t = 0}.Finite)
    (hcard : {t : ℝ | t ∈ K ∧ P.eval t = 0}.ncard = c) :
    StrictMono (orderedRoot c P K) ∧
      (∀ i, orderedRoot c P K i ∈ K ∧ P.eval (orderedRoot c P K i) = 0) ∧
      ∀ t ∈ K, P.eval t = 0 ↔ ∃ i, orderedRoot c P K i = t := by
  classical
  unfold orderedRoot
  dsimp only
  rw [dite_eq_left ⟨hfinite, hcard⟩]
  let hc : hfinite.toFinset.card = c :=
    (Set.ncard_eq_toFinset_card _ hfinite).symm.trans hcard
  let e : Fin c ↪o ℝ := hfinite.toFinset.orderEmbOfFin hc
  change StrictMono e ∧ (∀ i, e i ∈ K ∧ P.eval (e i) = 0) ∧
    ∀ t ∈ K, P.eval t = 0 ↔ ∃ i, e i = t
  have hroots (i : Fin c) : e i ∈ K ∧ P.eval (e i) = 0 :=
    hfinite.mem_toFinset.mp (hfinite.toFinset.orderEmbOfFin_mem hc i)
  refine ⟨e.strictMono, hroots, ?_⟩
  intro t htK
  constructor
  · intro ht
    have htr : t ∈ (hfinite.toFinset : Set ℝ) :=
      hfinite.mem_toFinset.mpr ⟨htK, ht⟩
    rw [← Finset.range_orderEmbOfFin hfinite.toFinset hc] at htr
    exact htr
  · rintro ⟨i, rfl⟩
    exact (hroots i).2

/-- The canonical roots of a locally bounded-degree analytic polynomial family are analytic
at a point where all window roots are simple and interior. -/
theorem analyticAt_orderedRoot {n d c : ℕ}
    {P : Space n → Polynomial ℝ} {a : Space n} {K : Set ℝ}
    (hcoeff : ∀ k, AnalyticAt ℝ (fun x => (P x).coeff k) a)
    (hdeg : ∀ᶠ x in 𝓝 a, (P x).natDegree ≤ d)
    (hne : P a ≠ 0) (hK : IsCompact K)
    (hsimple : ∀ b ∈ K, (P a).eval b = 0 → (P a).derivative.eval b ≠ 0)
    (hinterior : ∀ b ∈ K, (P a).eval b = 0 → b ∈ interior K)
    (hcard : {t : ℝ | t ∈ K ∧ (P a).eval t = 0}.ncard = c)
    (i : Fin c) :
    AnalyticAt ℝ (fun x => orderedRoot c (P x) K i) a := by
  classical
  obtain ⟨I, g, U, hI, hU, haU, hg, hsheets⟩ :=
    exists_ordered_compact_analytic_root_graphs hcoeff hdeg hne hK hsimple hinterior
  have hIset : (I : Set ℝ) = {t : ℝ | t ∈ K ∧ (P a).eval t = 0} := by
    ext t
    exact hI t
  have hIcard : I.card = c := by
    rw [← Set.ncard_coe_finset I, hIset]
    exact hcard
  let e : Fin c ≃o I := I.orderIsoOfFin hIcard
  have hcount := analyticPolynomialFamily_eventually_ncard_roots_eq
    hcoeff hdeg hne hK hsimple hinterior
  have heq : (fun x => g (e i) x) =ᶠ[𝓝 a]
      (fun x => orderedRoot c (P x) K i) := by
    filter_upwards [hU.mem_nhds haU, hcount] with x hx hc
    have hlocal : orderedRoot c (P x) K = fun j : Fin c => g (e j) x :=
      orderedRoot_eq_of_strictMono hc.1 (hc.2.trans hcard)
        (fun j => (hsheets x hx).2.1 (e j))
        ((hsheets x hx).1.comp e.strictMono)
    exact (congrFun hlocal i).symm
  exact ((hg (e i)).1 a haU).congr heq

end Hilbert16.Preparation
