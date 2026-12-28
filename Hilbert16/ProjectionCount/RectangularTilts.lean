import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.BlockDerivative
import Hilbert16.ProjectionCount.MultiplierDeterminant
import Hilbert16.ProjectionCount.MultiplierExpressions
import Hilbert16.ProjectionCount.MultiplierRegularity
import Hilbert16.ProjectionCount.MultiplierSystem
import Hilbert16.ProjectionCount.MultiplierTilts
import Hilbert16.ProjectionCount.SurjectiveCharts
/-!
# Regular multiplier tilts on rectangular fibers

For each fixed parameter, the universal multiplier locus is a regular
equation level. Its critical values form a null set of tilts. One tilt can
therefore retain every multiplier solution at countably many parameters.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Hilbert16.Blueprint.OpenSystem Set MeasureTheory
open scoped ContDiff Topology

/-- Almost every tilt makes every multiplier solution regular on a specified
parameter slice of a row-regular rectangular system. -/
theorem ae_regular_rectangular_multiplier_fiber {b r n m : ℕ}
    (S : OpenSystem (b + r) n m) (hreg : S.RowRegular)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (p : Space b) :
    ∀ᵐ ell : Space (r + n) ∂volume, ∀ y : Space ((r + n) + m),
      retainedMultiplierCoordinates b r n m (p, y) ∈
        (multiplierGenerated S directions ell).zeros →
      Function.Bijective (fderiv ℝ (fun v => multiplierEquationMap S directions ell
        (retainedMultiplierCoordinates b r n m (p, v))) y) := by
  let ι := fun y : Space ((r + n) + m) => retainedMultiplierCoordinates b r n m (p, y)
  let Q := S.original m ∘ ι
  let U := Q ⁻¹' S.domain
  let F := S.equation ∘ Q
  let L := multiplierMap S directions ∘ ι
  have hι : ContDiff ℝ ∞ ι :=
    (retainedMultiplierCoordinates b r n m).contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hQ : ContDiff ℝ ∞ Q := (originalLinearMap S m).contDiff.comp hι
  have hU : IsOpen U := S.domain_open.preimage hQ.continuous
  have hF : ContDiffOn ℝ ∞ F U :=
    S.equation_analytic.contDiffOn_of_completeSpace.comp hQ.contDiffOn (fun _ hy => hy)
  have hL : ContDiffOn ℝ ∞ L U :=
    (multiplierMap_contDiffOn S directions).comp hι.contDiffOn (fun _ hy => hy)
  have hsurj : ∀ y ∈ U, F y = 0 → Function.Surjective (fderiv ℝ F y) := by
    intro y hy hyF
    obtain ⟨⟨u, lam⟩, rfl⟩ := (appendCoordinates (r + n) m).surjective y
    obtain ⟨⟨t, x⟩, rfl⟩ := (appendCoordinates r n).surjective u
    let J := fun v : Space n => Fin.append (Fin.append t v) lam
    have hQJ (v : Space n) : Q (J v) = Fin.append (Fin.append p t) v := by
      simp only [Q, Function.comp_apply, ι, J, retainedMultiplierCoordinates_append,
        original_append]
    have hx : x ∈ S.fiber (Fin.append p t) := by
      have hxU : Q (J x) ∈ S.domain := hy
      have hxF : S.equation (Q (J x)) = 0 := hyF
      rw [hQJ] at hxU hxF
      exact ⟨hxU, hxF⟩
    have hJ : DifferentiableAt ℝ J x := by
      change DifferentiableAt ℝ
        (fun v => appendCoordinates (r + n) m (appendCoordinates r n (t, v), lam)) x
      fun_prop
    have hFAt : DifferentiableAt ℝ F (J x) :=
      (hF.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hchain := hFAt.hasFDerivAt.comp x hJ.hasFDerivAt
    have hslice : F ∘ J = fun v => S.equation (Fin.append (Fin.append p t) v) := by
      funext v
      change S.equation (Q (J v)) = _
      rw [hQJ]
    have hcomp : Function.Surjective (fderiv ℝ (F ∘ J) x) := by
      rw [hslice]
      exact hreg.2 (Fin.append p t) x hx
    rw [hchain.fderiv] at hcomp
    exact Function.Surjective.of_comp hcomp
  let bad : Set (Space ((r + n) + m)) :=
    {y | y ∈ U ∧ F y = 0 ∧ ¬ Function.Bijective (fderiv ℝ (fun v => (F v, L v)) y)}
  have hnull : volume (L '' bad) = 0 :=
    surjective_level_critical_values_null hU F hF hsurj L hL bad
      (fun _ hy => ⟨hy.1, hy.2.1⟩) (fun _ hy => hy.2.2)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with ell hell
  intro y hy
  have hz := hy
  rw [multiplierGenerated_zeros] at hz
  have hyU : y ∈ U := hz.1.1
  have hyF : F y = 0 := hz.1.2
  have hLy : L y = ell := hz.2
  have hFAt : DifferentiableAt ℝ F y :=
    (hF.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)
  have hLAt : DifferentiableAt ℝ L y :=
    (hL.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)
  apply (derivative_append_shift_bijective_iff F L ell y hFAt hLAt).mpr
  by_contra hsing
  exact hell ⟨y, ⟨hyU, hyF, hsing⟩, hLy⟩

/-- Almost every tilt retains every unrestricted multiplier solution in the
regular admissible system over a specified parameter. -/
theorem ae_rectangular_regularMultiplierSystem_fiber_eq {b r n m : ℕ}
    (S : OpenSystem (b + r) n m) (hreg : S.RowRegular)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (p : Space b) :
    ∀ᵐ ell : Space (r + n) ∂volume,
      (regularMultiplierSystem S directions ell).fiber p =
        (fun y => retainedMultiplierCoordinates b r n m (p, y)) ⁻¹'
          (multiplierGenerated S directions ell).zeros := by
  filter_upwards [ae_regular_rectangular_multiplier_fiber S hreg directions p] with ell hell
  rw [regularMultiplierSystem_fiber_eq]
  ext y
  change retainedMultiplierCoordinates b r n m (p, y) ∈
    (regularMultiplierGenerated S directions ell).zeros ↔ _
  rw [regularMultiplierGenerated_zero_iff]
  exact ⟨And.left, fun hy => ⟨hy, hell y hy⟩⟩

/-- One tilt retains all multiplier solutions at every parameter in a
countable family, for arbitrary rectangular row-regular equations. -/
theorem exists_rectangular_regularMultiplierSystem_fiber_eq_on_countable
    {b r n m : ℕ} (S : OpenSystem (b + r) n m) (hreg : S.RowRegular)
    (directions : Fin (r + n) → Fin ((b + r) + n))
    {κ : Type*} [Countable κ] (p : κ → Space b) :
    ∃ ell : Space (r + n), ∀ i,
      (regularMultiplierSystem S directions ell).fiber (p i) =
        (fun y => retainedMultiplierCoordinates b r n m (p i, y)) ⁻¹'
          (multiplierGenerated S directions ell).zeros := by
  have h : ∀ᵐ ell : Space (r + n) ∂volume, ∀ i,
      (regularMultiplierSystem S directions ell).fiber (p i) =
        (fun y => retainedMultiplierCoordinates b r n m (p i, y)) ⁻¹'
          (multiplierGenerated S directions ell).zeros :=
    ae_all_iff.mpr fun i => ae_rectangular_regularMultiplierSystem_fiber_eq S hreg directions (p i)
  exact h.exists

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.ae_regular_rectangular_multiplier_fiber
#print axioms Hilbert16.ProjectionCount.ae_rectangular_regularMultiplierSystem_fiber_eq
#print axioms Hilbert16.ProjectionCount.exists_rectangular_regularMultiplierSystem_fiber_eq_on_countable
