import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.BlockDerivative
import Hilbert16.ProjectionCount.ExpressionAnalytic
import Hilbert16.ProjectionCount.MultiplierExpressions
import Hilbert16.ProjectionCount.MultiplierTilts
import Hilbert16.ProjectionCount.RetainedProjection
import Hilbert16.ProjectionCount.ZeroLevelChart
/-!
# Regular retained multiplier systems

The multiplier equations form a square map in the conventional order
`(t, x, lam)`. A fixed tilt makes this map regular at every zero for almost
every retained parameter.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Hilbert16.Blueprint.OpenSystem MeasureTheory
open scoped ContDiff Topology

/-- Concatenate the original coordinates and multipliers while keeping the
retained parameter separate from the conventional unknown coordinates. -/
def retainedMultiplierCoordinates (b r n m : ℕ) :
    (Space b × Space ((r + n) + m)) ≃L[ℝ] Space (((b + r) + n) + m) :=
  ((((ContinuousLinearEquiv.refl ℝ (Space b)).prodCongr
    (appendCoordinates (r + n) m).symm).trans
    (ContinuousLinearEquiv.prodAssoc ℝ (Space b) (Space (r + n)) (Space m)).symm).trans
    ((regroupCoordinates b r n).prodCongr (ContinuousLinearEquiv.refl ℝ (Space m)))).trans
    (appendCoordinates ((b + r) + n) m)

/-- Reorder the unknown blocks from `(t, lam, x)` to `(t, x, lam)`. -/
def multiplierUnknownCoordinates (r n m : ℕ) :
    Space ((r + m) + n) ≃L[ℝ] Space ((r + n) + m) :=
  (multiplierFiberCoordinates r n m).trans (appendCoordinates (r + n) m)

@[simp] theorem retainedMultiplierCoordinates_reorder {b r n m : ℕ}
    (q : Space b) (y : Space ((r + m) + n)) :
    retainedMultiplierCoordinates b r n m (q, multiplierUnknownCoordinates r n m y) =
      multiplierCoordinates b r n m (q, y) := by
  let u := multiplierFiberCoordinates r n m y
  change Fin.append (regroupCoordinates b r n
    (q, ((appendCoordinates (r + n) m).symm (appendCoordinates (r + n) m u)).1))
      ((appendCoordinates (r + n) m).symm (appendCoordinates (r + n) m u)).2 =
    Fin.append (regroupCoordinates b r n (q, u.1)) u.2
  rw [ContinuousLinearEquiv.symm_apply_apply]

@[simp] theorem retainedMultiplierCoordinates_append {b r n m : ℕ}
    (q : Space b) (t : Space r) (x : Space n) (lam : Space m) :
    retainedMultiplierCoordinates b r n m (q, Fin.append (Fin.append t x) lam) =
      Fin.append (Fin.append (Fin.append q t) x) lam := by
  simp [retainedMultiplierCoordinates, regroupCoordinates]
  congr 3 <;> ext j <;> simp [parameterCoordinates]

/-- Shifting equation values and concatenating output blocks preserves the
bijectivity of the equation and multiplier derivative. -/
theorem derivative_append_shift_bijective_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m k : ℕ}
    (F : E → Space m) (L : E → Space k) (ell : Space k) (x : E)
    (hF : DifferentiableAt ℝ F x) (hL : DifferentiableAt ℝ L x) :
    Function.Bijective (fderiv ℝ (fun y => Fin.append (L y - ell) (F y)) x) ↔
      Function.Bijective (fderiv ℝ (fun y => (F y, L y)) x) := by
  let o := (ContinuousLinearEquiv.prodComm ℝ (Space m) (Space k)).trans
    (appendCoordinates k m)
  have hfun : (fun y => Fin.append (L y - ell) (F y)) =
      fun y => o (F y, L y) - Fin.append ell 0 := by
    funext y
    ext j
    refine Fin.addCases ?_ ?_ j <;> intro i <;> simp [o]
  rw [hfun, fderiv_sub_const]
  exact derivative_postcomp_equiv_bijective_iff o (fun y => (F y, L y)) x (hF.prodMk hL)

/-- The full retained multiplier equations, with multiplier values first and
the original equations last. -/
def multiplierEquationMap {a n m k : ℕ} (S : OpenSystem a n m)
    (directions : Fin k → Fin (a + n)) (ell : Space k)
    (z : Space (a + n + m)) : Space (k + m) :=
  Fin.append (multiplierMap S directions z - ell) (S.equation (S.original m z))

theorem multiplierEquationMap_analytic {a n m k : ℕ} (S : OpenSystem a n m)
    (directions : Fin k → Fin (a + n)) (ell : Space k) :
    AnalyticOnNhd ℝ (multiplierEquationMap S directions ell)
      ((S.original m) ⁻¹' S.domain) := by
  intro z hz
  exact ((appendCoordinates k m).analyticAt _).comp
    (((multiplierMap_analytic S directions z hz).sub analyticAt_const).prod
      ((S.equation_analytic _ hz).comp (original_analytic S m z (Set.mem_univ z))))

/-- On the retained domain, the vector equation is equivalent to the exact
zero locus of the generated multiplier system. -/
theorem multiplierEquationMap_zero_iff {a n m k : ℕ} (S : OpenSystem a n m)
    (directions : Fin k → Fin (a + n)) (ell : Space k)
    {z : Space (a + n + m)} (hz : S.original m z ∈ S.domain) :
    multiplierEquationMap S directions ell z = 0 ↔
      z ∈ (multiplierGenerated S directions ell).zeros := by
  rw [multiplierGenerated_zeros]
  change Fin.append (multiplierMap S directions z - ell)
    (S.equation (S.original m z)) = 0 ↔
      (S.original m z ∈ S.domain ∧ S.equation (S.original m z) = 0) ∧
        multiplierMap S directions z = ell
  constructor
  · intro h
    have hL : multiplierMap S directions z - ell = 0 := by
      ext j
      have hj := congrFun h (Fin.castAdd m j)
      simpa using hj
    have hF : S.equation (S.original m z) = 0 := by
      ext j
      have hj := congrFun h (Fin.natAdd k j)
      simpa using hj
    exact ⟨⟨hz, hF⟩, sub_eq_zero.mp hL⟩
  · rintro ⟨⟨_, hF⟩, hL⟩
    rw [hL, sub_self, hF]
    ext j
    refine Fin.addCases ?_ ?_ j <;> intro i <;> simp

/-- The two unknown-coordinate orders detect exactly the same regular
multiplier solutions. -/
theorem multiplierEquationMap_derivative_bijective_iff {b r n m : ℕ}
    (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n))
    (q : Space b) (y : Space ((r + m) + n))
    (hy : S.original m (multiplierCoordinates b r n m (q, y)) ∈ S.domain) :
    Function.Bijective (fderiv ℝ (fun v => multiplierEquationMap S directions ell
      (retainedMultiplierCoordinates b r n m (q, v)))
        (multiplierUnknownCoordinates r n m y)) ↔
      Function.Bijective (fderiv ℝ (fun v =>
        (S.equation (S.original m (multiplierCoordinates b r n m (q, v))),
          multiplierMap S directions (multiplierCoordinates b r n m (q, v)))) y) := by
  let e := multiplierUnknownCoordinates r n m
  let p := retainedMultiplierCoordinates b r n m
  let f := fun v => multiplierEquationMap S directions ell (p (q, v))
  have hp : DifferentiableAt ℝ (fun v => p (q, v)) (e y) :=
    p.differentiableAt.comp (e y) ((differentiableAt_const q).prodMk differentiableAt_id)
  have hroot : S.original m (p (q, e y)) ∈ S.domain := by
    simpa only [p, e, retainedMultiplierCoordinates_reorder] using hy
  have hfAt : DifferentiableAt ℝ (multiplierEquationMap S directions ell) (p (q, e y)) :=
    (multiplierEquationMap_analytic S directions ell (p (q, e y)) hroot).differentiableAt
  have hf : DifferentiableAt ℝ f (e y) :=
    DifferentiableAt.comp (e y) (f := fun v => p (q, v))
      (g := multiplierEquationMap S directions ell) hfAt hp
  have hfun : f ∘ e = fun v => Fin.append
      (multiplierMap S directions (multiplierCoordinates b r n m (q, v)) - ell)
      (S.equation (S.original m (multiplierCoordinates b r n m (q, v)))) := by
    funext v
    simp only [f, Function.comp_apply, p, e, retainedMultiplierCoordinates_reorder,
      multiplierEquationMap]
  have hslice : DifferentiableAt ℝ (fun v => multiplierCoordinates b r n m (q, v)) y :=
    (multiplierCoordinates b r n m).differentiableAt.comp y
      ((differentiableAt_const q).prodMk differentiableAt_id)
  have hF : DifferentiableAt ℝ (fun v =>
      S.equation (S.original m (multiplierCoordinates b r n m (q, v)))) y :=
    (S.equation_analytic _ hy).differentiableAt.comp y
      ((originalLinearMap S m).differentiableAt.comp y hslice)
  have hLAt : DifferentiableAt ℝ (multiplierMap S directions)
      (multiplierCoordinates b r n m (q, y)) :=
    (multiplierMap_analytic S directions (multiplierCoordinates b r n m (q, y)) hy).differentiableAt
  have hL : DifferentiableAt ℝ (fun v =>
      multiplierMap S directions (multiplierCoordinates b r n m (q, v))) y :=
    DifferentiableAt.comp y (f := fun v => multiplierCoordinates b r n m (q, v))
      (g := multiplierMap S directions) hLAt hslice
  have hin := derivative_precomp_equiv_bijective_iff e f y hf
  rw [hfun] at hin
  exact hin.symm.trans (derivative_append_shift_bijective_iff _ _ ell y hF hL)

/-- Almost every tilt gives a regular square retained multiplier equation at
every generated zero for almost every retained parameter. -/
theorem ae_regular_retained_multiplier_systems {b r n : ℕ}
    (S : OpenSystem (b + r) n n) (hreg : S.RowRegular)
    (directions : Fin (r + n) → Fin ((b + r) + n)) :
    ∀ᵐ ell : Space (r + n) ∂volume, ∀ᵐ q : Space b ∂volume,
      ∀ y : Space ((r + n) + n),
        retainedMultiplierCoordinates b r n n (q, y) ∈
          (multiplierGenerated S directions ell).zeros →
        Function.Bijective (fderiv ℝ (fun v => multiplierEquationMap S directions ell
          (retainedMultiplierCoordinates b r n n (q, v))) y) := by
  filter_upwards [ae_regular_multiplier_tilts S hreg directions] with ell hell
  filter_upwards [hell] with q hq
  intro y hy
  let e := multiplierUnknownCoordinates r n n
  obtain ⟨v, rfl⟩ := e.surjective y
  have hz : S.original n (multiplierCoordinates b r n n (q, v)) ∈ S.zeros ∧
      multiplierMap S directions (multiplierCoordinates b r n n (q, v)) = ell := by
    rw [multiplierGenerated_zeros] at hy
    simpa only [e, retainedMultiplierCoordinates_reorder, Set.mem_ofPred_eq] using hy
  exact (multiplierEquationMap_derivative_bijective_iff S directions ell q v hz.1.1).mpr
    (hq v hz.1 hz.2)

/-- One tilt gives regular retained multiplier equations for almost every
retained parameter. -/
theorem exists_regular_retained_multiplier_system {b r n : ℕ}
    (S : OpenSystem (b + r) n n) (hreg : S.RowRegular) :
    ∃ ell : Space (r + n), ∀ᵐ q : Space b ∂volume,
      ∀ y : Space ((r + n) + n),
        retainedMultiplierCoordinates b r n n (q, y) ∈
          (multiplierGenerated S (multiplierDirections b r n) ell).zeros →
        Function.Bijective (fderiv ℝ (fun v =>
          multiplierEquationMap S (multiplierDirections b r n) ell
            (retainedMultiplierCoordinates b r n n (q, v))) y) :=
  (ae_regular_retained_multiplier_systems S hreg (multiplierDirections b r n)).exists

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.derivative_append_shift_bijective_iff
#print axioms Hilbert16.ProjectionCount.multiplierEquationMap_analytic
#print axioms Hilbert16.ProjectionCount.multiplierEquationMap_zero_iff
#print axioms Hilbert16.ProjectionCount.multiplierEquationMap_derivative_bijective_iff
#print axioms Hilbert16.ProjectionCount.ae_regular_retained_multiplier_systems
#print axioms Hilbert16.ProjectionCount.exists_regular_retained_multiplier_system
