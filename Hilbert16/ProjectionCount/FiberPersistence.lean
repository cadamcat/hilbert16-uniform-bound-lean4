import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Filter.Finite
import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.BlockDerivative
import Hilbert16.ProjectionCount.RegularLevelChart
import Hilbert16.ProjectionCount.SquareFibers
import Hilbert16.ProjectionCount.ZeroLevelChart
/-!
# Persistence of finite selections of regular solutions

Regular square solutions extend to continuous local parameter branches.
Any finite collection of distinct solutions remains distinct nearby. Thus a
uniform fiber bound on a dense set of retained parameters holds everywhere.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Hilbert16.Blueprint.OpenSystem Set Filter Topology MeasureTheory

/-- A regular square fiber point has a continuous local solution branch,
with all original open restrictions retained. -/
theorem square_fiber_local_branch {a n : ℕ} (S : OpenSystem a n n)
    (hreg : S.RowRegular) (p : Space a) (x : Space n) (hx : x ∈ S.fiber p) :
    ∃ φ : Space a → Space n, ContinuousAt φ p ∧ φ p = x ∧
      ∀ᶠ q in 𝓝 p, φ q ∈ S.fiber q := by
  have hsurj := hreg.2 p x hx
  obtain ⟨W, V, ψ, _, _, hWU, hV, hpV, hψ, hψp, hmap, _⟩ :=
    exists_regular_zero_level_chart S.domain_open S.equation
      S.equation_analytic.contDiffOn_of_completeSpace p x hx.1 hx.2
      ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
  let tail : Space (a + n) → Space n := fun z j => z (Fin.natAdd a j)
  have htail : Continuous tail := continuous_pi fun j => continuous_apply (Fin.natAdd a j)
  let φ := tail ∘ ψ
  have hφ : ContinuousAt φ p := htail.continuousAt.comp
    (hψ.continuousOn.continuousAt (hV.mem_nhds hpV))
  refine ⟨φ, hφ, ?_, ?_⟩
  · ext j
    simp [φ, tail, hψp]
  · filter_upwards [hV.mem_nhds hpV] with q hq
    have hprefix := (hmap q hq).2.1
    have hrestore : Fin.append (parameterCoordinates (ψ q)) (φ q) = ψ q :=
      (appendCoordinates a n).apply_symm_apply (ψ q)
    have heq : Fin.append q (φ q) = ψ q :=
      (congrArg (fun t => Fin.append t (φ q)) hprefix).symm.trans hrestore
    change Fin.append q (φ q) ∈ S.zeros
    rw [heq]
    exact ⟨hWU (hmap q hq).1, (hmap q hq).2.2⟩

/-- Every finite selection of distinct regular fiber points persists as a
selection of distinct points in all sufficiently nearby fibers. -/
theorem finite_square_fiber_selection_persists {a n : ℕ} (S : OpenSystem a n n)
    (hreg : S.RowRegular) {ι : Type*} [Finite ι] (p : Space a)
    (x : ι → Space n) (hx : ∀ i, x i ∈ S.fiber p) (hinj : Function.Injective x) :
    ∀ᶠ q in 𝓝 p, Nonempty (ι ↪ S.fiber q) := by
  classical
  choose φ hφ using fun i => square_fiber_local_branch S hreg p (x i) (hx i)
  have hmem : ∀ᶠ q in 𝓝 p, ∀ i, φ i q ∈ S.fiber q :=
    eventually_all.mpr fun i => (hφ i).2.2
  have hne (i j : ι) : ∀ᶠ q in 𝓝 p, i ≠ j → φ i q ≠ φ j q := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · have hroot : φ i p ≠ φ j p := by
        rw [(hφ i).2.1, (hφ j).2.1]
        exact fun h => hij (hinj h)
      exact (((hφ i).1.ne_iff_eventually_ne (hφ j).1).mp hroot).mono fun _ h _ => h
  have hneAll : ∀ᶠ q in 𝓝 p, ∀ i j, i ≠ j → φ i q ≠ φ j q :=
    eventually_all.mpr fun i => eventually_all.mpr (hne i)
  filter_upwards [hmem, hneAll] with q hq hneQ
  refine ⟨⟨fun i => ⟨φ i q, hq i⟩, ?_⟩⟩
  intro i j hij
  by_contra hneij
  exact hneQ i j hneij (congrArg Subtype.val hij)

/-- A finite point bound valid on a dense set of retained parameters extends
to every parameter of a square regular system. -/
theorem square_fiber_bound_of_dense_retained {b n : ℕ}
    (S : OpenSystem (b + 1) n n) (hreg : S.RowRegular)
    (D : Set (Space b)) (hD : Dense D) (N : ℕ)
    (hN : ∀ p ∈ D, ∀ t : Space 1, (S.fiber (Fin.append p t)).encard ≤ N) :
    ∀ (p : Space b) (t : Space 1), (S.fiber (Fin.append p t)).encard ≤ N := by
  classical
  intro p t
  apply ENat.forall_natCast_le_iff_le.mp
  intro k hk
  have hcard : (univ : Set (Fin k)).encard ≤ (S.fiber (Fin.append p t)).encard := by
    simpa only [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] using hk
  obtain ⟨x, hx, hinj⟩ := (finite_univ : (univ : Set (Fin k)).Finite).exists_injOn_of_encard_le hcard
  have hlocal := finite_square_fiber_selection_persists S hreg (Fin.append p t) x
    (fun i => hx (mem_univ i)) (fun i j h => hinj (mem_univ i) (mem_univ j) h)
  have hc : Continuous (fun q : Space b => Fin.append q t) :=
    (appendCoordinates b 1).continuous.comp (continuous_id.prodMk continuous_const)
  have hnear : ∀ᶠ q in 𝓝 p, Nonempty (Fin k ↪ S.fiber (Fin.append q t)) :=
    hc.continuousAt.tendsto.eventually hlocal
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp hnear
  obtain ⟨q, hqD, hqV⟩ := hD.exists_mem_open hV ⟨p, hpV⟩
  obtain ⟨e⟩ := hVsub hqV
  have hle : (k : ℕ∞) ≤ (S.fiber (Fin.append q t)).encard := by
    simpa only [encard, ENat.card_eq_coe_fintype_card, Fintype.card_fin] using
      ENat.card_le_card_of_injective e.injective
  exact hle.trans (hN q hqD t)

/-- An almost-everywhere bound uniform in the last parameter holds for
every retained parameter, since volume is positive on nonempty opens. -/
theorem square_fiber_bound_of_ae_retained {b n : ℕ}
    (S : OpenSystem (b + 1) n n) (hreg : S.RowRegular) (N : ℕ)
    (hN : ∀ᵐ p : Space b ∂volume, ∀ t : Space 1,
      (S.fiber (Fin.append p t)).encard ≤ N) :
    ∀ (p : Space b) (t : Space 1), (S.fiber (Fin.append p t)).encard ≤ N := by
  exact square_fiber_bound_of_dense_retained S hreg _
    (Measure.dense_of_ae (μ := volume) hN) N (fun _ hp => hp)

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.square_fiber_local_branch
#print axioms Hilbert16.ProjectionCount.finite_square_fiber_selection_persists
#print axioms Hilbert16.ProjectionCount.square_fiber_bound_of_dense_retained
#print axioms Hilbert16.ProjectionCount.square_fiber_bound_of_ae_retained
