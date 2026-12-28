import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.BlockDerivative
import Hilbert16.ProjectionCount.ExpressionAnalytic
import Hilbert16.ProjectionCount.MultiplierDeterminant
import Hilbert16.ProjectionCount.MultiplierExpressions
import Hilbert16.ProjectionCount.MultiplierRegularity
import Hilbert16.ProjectionCount.RetainedProjection
/-!
# Admissible regular multiplier systems

The regular multiplier equations define an open analytic square system with
the retained parameters as its parameter coordinates. Keeping every original
margin together with the determinant square preserves positive-margin
completeness.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Hilbert16.Blueprint.OpenSystem Set Filter MeasureTheory
open scoped ContDiff Topology

/-- Identify standard parameter and unknown coordinates with the full retained
original and multiplier coordinates. -/
def multiplierAmbientCoordinates (b r n m : ℕ) :
    Space (b + ((r + n) + m)) ≃L[ℝ] Space (((b + r) + n) + m) :=
  (appendCoordinates b ((r + n) + m)).symm.trans (retainedMultiplierCoordinates b r n m)

@[simp] theorem multiplierAmbientCoordinates_append {b r n m : ℕ}
    (q : Space b) (y : Space ((r + n) + m)) :
    multiplierAmbientCoordinates b r n m (Fin.append q y) =
      retainedMultiplierCoordinates b r n m (q, y) := by
  change retainedMultiplierCoordinates b r n m
    ((appendCoordinates b ((r + n) + m)).symm (appendCoordinates b ((r + n) + m) (q, y))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- All original margins, followed by the square of the multiplier determinant. -/
def regularMultiplierMargin {b r n m : ℕ} (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n))
    (j : Fin (S.marginCount + 1)) (z : Space (b + ((r + n) + m))) : ℝ :=
  Fin.addCases
    (fun i => S.margin i (S.original m (multiplierAmbientCoordinates b r n m z)))
    (fun _ : Fin 1 => ((multiplierDeterminantExpression S directions ell).eval
      (multiplierAmbientCoordinates b r n m z)) ^ 2) j

/-- The retained regular multiplier domain is complete for positive lower
bounds on the original margins and the determinant-square margin. -/
theorem regularMultiplierDomain_complete {b r n m : ℕ} (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n))
    (u : ℕ → Space (b + ((r + n) + m))) (z : Space (b + ((r + n) + m)))
    (hu : ∀ k, multiplierAmbientCoordinates b r n m (u k) ∈
      (regularMultiplierGenerated S directions ell).domain)
    (huz : Tendsto u atTop (𝓝 z))
    (hbound : ∀ j, ∃ c : ℝ, 0 < c ∧ ∀ k, c ≤ regularMultiplierMargin S directions ell j (u k)) :
    multiplierAmbientCoordinates b r n m z ∈ (regularMultiplierGenerated S directions ell).domain := by
  let e := multiplierAmbientCoordinates b r n m
  let P := (originalLinearMap S m).comp e.toContinuousLinearMap
  have hP : Tendsto (fun k => P (u k)) atTop (𝓝 (P z)) :=
    P.continuous.continuousAt.tendsto.comp huz
  have horig : P z ∈ S.domain :=
    S.positive_margin_complete (fun k => P (u k)) (P z) (fun k => (hu k).1) hP (by
      intro j
      obtain ⟨c, hc, hck⟩ := hbound (Fin.castAdd 1 j)
      refine ⟨c, hc, fun k => ?_⟩
      simpa only [regularMultiplierMargin, Fin.addCases_left, P, e,
        ContinuousLinearMap.comp_apply, originalLinearMap_apply,
        ContinuousLinearEquiv.coe_coe] using hck k)
  let D := fun w => (multiplierDeterminantExpression S directions ell).eval (e w)
  have hD : ContinuousAt D z :=
    (multiplierDeterminantExpression_analytic S directions ell (e z) horig).continuousAt.comp
      e.continuous.continuousAt
  have hDlim : Tendsto (fun k => D (u k) ^ 2) atTop (𝓝 (D z ^ 2)) :=
    (hD.pow 2).tendsto.comp huz
  obtain ⟨c, hc, hck⟩ := hbound (Fin.natAdd S.marginCount (0 : Fin 1))
  have hle : c ≤ D z ^ 2 := ge_of_tendsto hDlim (Eventually.of_forall fun k => by
    simpa only [regularMultiplierMargin, Fin.addCases_right, D, e] using hck k)
  rw [regularMultiplierGenerated_domain]
  exact ⟨horig, sq_pos_iff.mp (hc.trans_le hle)⟩

/-- The admissible square multiplier system with all original margins retained. -/
def regularMultiplierSystem {b r n m : ℕ} (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n)) :
    OpenSystem b ((r + n) + m) ((r + n) + m) where
  domain := (multiplierAmbientCoordinates b r n m) ⁻¹'
    (regularMultiplierGenerated S directions ell).domain
  domain_open := (generated_domain_isOpen _).preimage
    (multiplierAmbientCoordinates b r n m).continuous
  equation := multiplierEquationMap S directions ell ∘ multiplierAmbientCoordinates b r n m
  equation_analytic := by
    intro z hz
    exact (multiplierEquationMap_analytic S directions ell _ hz.1).comp
      ((multiplierAmbientCoordinates b r n m).analyticAt z)
  marginCount := S.marginCount + 1
  margin := regularMultiplierMargin S directions ell
  margin_analytic := by
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro i z hz
      change AnalyticAt ℝ (fun w => regularMultiplierMargin S directions ell (Fin.castAdd 1 i) w) z
      simp only [regularMultiplierMargin, Fin.addCases_left]
      have ho : AnalyticAt ℝ (fun w => S.original m (multiplierAmbientCoordinates b r n m w)) z :=
        ((originalLinearMap S m).analyticAt _).comp
          ((multiplierAmbientCoordinates b r n m).analyticAt z)
      exact AnalyticAt.comp (f := fun w => S.original m (multiplierAmbientCoordinates b r n m w))
        (g := S.margin i) (S.margin_analytic i _ hz.1) ho
    · intro i z hz
      change AnalyticAt ℝ (fun w => regularMultiplierMargin S directions ell
        (Fin.natAdd S.marginCount i) w) z
      simp only [regularMultiplierMargin, Fin.addCases_right]
      have hd : AnalyticAt ℝ (fun w => (multiplierDeterminantExpression S directions ell).eval
          (multiplierAmbientCoordinates b r n m w)) z :=
        (multiplierDeterminantExpression_analytic S directions ell _ hz.1).comp
        ((multiplierAmbientCoordinates b r n m).analyticAt z)
      exact hd.pow 2
  margin_positive := by
    intro z hz j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simpa only [regularMultiplierMargin, Fin.addCases_left] using S.margin_positive _ hz.1 i
    · intro i
      have hz' := hz
      rw [regularMultiplierGenerated_domain] at hz'
      have hd := hz'.2
      simpa only [regularMultiplierMargin, Fin.addCases_right] using sq_pos_iff.mpr hd
  positive_margin_complete := regularMultiplierDomain_complete S directions ell

/-- The square system has exactly the retained generated regular zeros. -/
theorem regularMultiplierSystem_zeros {b r n m : ℕ} (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n)) :
    (regularMultiplierSystem S directions ell).zeros =
      (multiplierAmbientCoordinates b r n m) ⁻¹' (regularMultiplierGenerated S directions ell).zeros := by
  ext z
  change (multiplierAmbientCoordinates b r n m z ∈ (regularMultiplierGenerated S directions ell).domain ∧
      multiplierEquationMap S directions ell (multiplierAmbientCoordinates b r n m z) = 0) ↔
    multiplierAmbientCoordinates b r n m z ∈ (regularMultiplierGenerated S directions ell).zeros
  constructor
  · intro hz
    rw [regularMultiplierGenerated_zeros]
    have hdom := hz.1
    rw [regularMultiplierGenerated_domain] at hdom
    exact ⟨(multiplierEquationMap_zero_iff S directions ell hz.1.1).mp hz.2, hdom.2⟩
  · intro hz
    refine ⟨hz.1, (multiplierEquationMap_zero_iff S directions ell hz.1.1).mpr ?_⟩
    rw [regularMultiplierGenerated_zeros] at hz
    exact hz.1

/-- Every parameter fiber is exactly its corresponding retained regular
multiplier zero slice. -/
theorem regularMultiplierSystem_fiber_eq {b r n m : ℕ} (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n)) (q : Space b) :
    (regularMultiplierSystem S directions ell).fiber q =
      (fun y => retainedMultiplierCoordinates b r n m (q, y)) ⁻¹'
        (regularMultiplierGenerated S directions ell).zeros := by
  ext y
  change Fin.append q y ∈ (regularMultiplierSystem S directions ell).zeros ↔ _
  rw [regularMultiplierSystem_zeros]
  simp only [mem_preimage, multiplierAmbientCoordinates_append]

/-- The unknown Jacobian is bijective throughout the new system's domain. -/
theorem regularMultiplierSystem_derivative_bijective {b r n m : ℕ} (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n))
    (q : Space b) (y : Space ((r + n) + m))
    (hy : Fin.append q y ∈ (regularMultiplierSystem S directions ell).domain) :
    Function.Bijective (fderiv ℝ (fun v =>
      (regularMultiplierSystem S directions ell).equation (Fin.append q v)) y) := by
  have hdom : retainedMultiplierCoordinates b r n m (q, y) ∈
      (regularMultiplierGenerated S directions ell).domain := by
    change multiplierAmbientCoordinates b r n m (Fin.append q y) ∈
      (regularMultiplierGenerated S directions ell).domain at hy
    rwa [multiplierAmbientCoordinates_append] at hy
  have hz := hdom
  rw [regularMultiplierGenerated_domain] at hz
  have hbij := (multiplierDeterminantExpression_sq_pos_iff S directions ell q y hz.1).mp
    (sq_pos_iff.mpr hz.2)
  have hfun : (fun v => (regularMultiplierSystem S directions ell).equation (Fin.append q v)) =
      fun v => multiplierEquationMap S directions ell (retainedMultiplierCoordinates b r n m (q, v)) := by
    funext v
    change multiplierEquationMap S directions ell
      (multiplierAmbientCoordinates b r n m (Fin.append q v)) = _
    rw [multiplierAmbientCoordinates_append]
  rwa [hfun]

/-- The regular multiplier system satisfies the frozen row-regularity condition. -/
theorem regularMultiplierSystem_rowRegular {b r n m : ℕ} (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n)) :
    (regularMultiplierSystem S directions ell).RowRegular :=
  ⟨le_rfl, fun q y hy => (regularMultiplierSystem_derivative_bijective S directions ell q y hy.1).2⟩

/-- For generic tilts and retained parameters, the new admissible system has
every unrestricted multiplier solution in its parameter fiber. -/
theorem ae_regularMultiplierSystem_fiber_eq {b r n : ℕ} (S : OpenSystem (b + r) n n)
    (hreg : S.RowRegular) (directions : Fin (r + n) → Fin ((b + r) + n)) :
    ∀ᵐ ell : Space (r + n) ∂volume, ∀ᵐ q : Space b ∂volume,
      (regularMultiplierSystem S directions ell).fiber q =
        (fun y => retainedMultiplierCoordinates b r n n (q, y)) ⁻¹'
          (multiplierGenerated S directions ell).zeros := by
  filter_upwards [ae_regularMultiplierGenerated_slice_eq S hreg directions] with ell hell
  filter_upwards [hell] with q hq
  exact (regularMultiplierSystem_fiber_eq S directions ell q).trans hq

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.regularMultiplierDomain_complete
#print axioms Hilbert16.ProjectionCount.regularMultiplierSystem
#print axioms Hilbert16.ProjectionCount.regularMultiplierSystem_zeros
#print axioms Hilbert16.ProjectionCount.regularMultiplierSystem_rowRegular
#print axioms Hilbert16.ProjectionCount.ae_regularMultiplierSystem_fiber_eq
