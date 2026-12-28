import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.BlockDerivative
import Hilbert16.ProjectionCount.CommonTilt
import Hilbert16.ProjectionCount.MultiplierExpressions
import Hilbert16.ProjectionCount.RetainedProjection
import Hilbert16.ProjectionCount.ZeroLevelChart
/-!
# Common regular tilts for multiplier equations

Putting the regular equation block last identifies the retained multiplier
system with a smooth parameter-retaining projection. Almost every tilt makes
its square Jacobian invertible at all solutions for almost every parameter.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Hilbert16.Blueprint.OpenSystem MeasureTheory
open scoped ContDiff

/-- Reorder the three blocks `(t, lam, x)` into `(t, x, lam)`. -/
def multiplierFiberCoordinates (r n m : ℕ) :
    Space ((r + m) + n) ≃L[ℝ] (Space (r + n) × Space m) :=
  (((((appendCoordinates (r + m) n).symm.trans
    ((appendCoordinates r m).symm.prodCongr (ContinuousLinearEquiv.refl ℝ (Space n)))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ (Space r) (Space m) (Space n))).trans
    ((ContinuousLinearEquiv.refl ℝ (Space r)).prodCongr
      (ContinuousLinearEquiv.prodComm ℝ (Space m) (Space n)))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ (Space r) (Space n) (Space m)).symm).trans
    ((appendCoordinates r n).prodCongr (ContinuousLinearEquiv.refl ℝ (Space m)))

@[simp] theorem multiplierFiberCoordinates_append {r n m : ℕ}
    (t : Space r) (lam : Space m) (x : Space n) :
    multiplierFiberCoordinates r n m (Fin.append (Fin.append t lam) x) =
      (Fin.append t x, lam) := by
  simp [multiplierFiberCoordinates]
  simp [parameterCoordinates]
  congr 1
  ext i
  simp [parameterCoordinates]

/-- Retain the original coordinate order and append the multiplier block,
starting from coordinates with the regular equation block last. -/
def multiplierCoordinates (b r n m : ℕ) :
    (Space b × Space ((r + m) + n)) ≃L[ℝ] Space (((b + r) + n) + m) :=
  ((((ContinuousLinearEquiv.refl ℝ (Space b)).prodCongr
    (multiplierFiberCoordinates r n m)).trans
    (ContinuousLinearEquiv.prodAssoc ℝ (Space b) (Space (r + n)) (Space m)).symm).trans
    ((regroupCoordinates b r n).prodCongr (ContinuousLinearEquiv.refl ℝ (Space m)))).trans
    (appendCoordinates ((b + r) + n) m)

@[simp] theorem multiplierCoordinates_append {b r n m : ℕ}
    (q : Space b) (t : Space r) (lam : Space m) (x : Space n) :
    multiplierCoordinates b r n m (q, Fin.append (Fin.append t lam) x) =
      Fin.append (Fin.append (Fin.append q t) x) lam := by
  simp [multiplierCoordinates, regroupCoordinates]
  congr 3
  ext i
  simp [parameterCoordinates]

@[simp] theorem original_append {b n m : ℕ} (S : OpenSystem b n m) (extra : ℕ)
    (z : Space (b + n)) (w : Space extra) :
    S.original extra (Fin.append z w) = z := by
  ext j
  simp [original]

/-- The varying original directions, in the order `(t, x)`, omitting the
retained parameter block. -/
def multiplierDirections (b r n : ℕ) : Fin (r + n) → Fin ((b + r) + n) :=
  Fin.addCases (fun j => Fin.castAdd n (Fin.natAdd b j)) (Fin.natAdd (b + r))

/-- Almost every fixed multiplier-map value has a regular square Jacobian at
every solution for almost every retained parameter. -/
theorem ae_regular_multiplier_tilts {b r n : ℕ} (S : OpenSystem (b + r) n n)
    (hreg : S.RowRegular) (directions : Fin (r + n) → Fin ((b + r) + n)) :
    ∀ᵐ ell : Space (r + n) ∂volume, ∀ᵐ q : Space b ∂volume,
      ∀ y : Space ((r + n) + n),
        S.original n (multiplierCoordinates b r n n (q, y)) ∈ S.zeros →
        multiplierMap S directions (multiplierCoordinates b r n n (q, y)) = ell →
        Function.Bijective (fderiv ℝ (fun v =>
          (S.equation (S.original n (multiplierCoordinates b r n n (q, v))),
            multiplierMap S directions (multiplierCoordinates b r n n (q, v)))) y) := by
  let e := multiplierCoordinates b r n n
  let Q : (Space b × Space ((r + n) + n)) →L[ℝ] Space ((b + r) + n) :=
    (originalLinearMap S n).comp e.toContinuousLinearMap
  let U := Q ⁻¹' S.domain
  let F := S.equation ∘ Q
  let L := multiplierMap S directions ∘ e
  have hU : IsOpen U := S.domain_open.preimage Q.continuous
  have hF : ContDiffOn ℝ ∞ F U :=
    S.equation_analytic.contDiffOn_of_completeSpace.comp Q.contDiff.contDiffOn (fun z hz => hz)
  have hL : ContDiffOn ℝ ∞ L U :=
    (multiplierMap_contDiffOn S directions).comp e.contDiff.contDiffOn (fun z hz => hz)
  have hblock : ∀ (q : Space b) (u : Space (r + n)) (x : Space n),
      (q, Fin.append u x) ∈ U → F (q, Fin.append u x) = 0 →
      Function.Surjective (fderiv ℝ (fun v => F (q, Fin.append u v)) x) := by
    intro q u x hx hFx
    obtain ⟨⟨t, lam⟩, hu⟩ := (appendCoordinates r n).surjective u
    change Fin.append t lam = u at hu
    subst u
    have hQ (v : Space n) : Q (q, Fin.append (Fin.append t lam) v) =
        Fin.append (Fin.append q t) v := by
      simp only [Q, ContinuousLinearMap.comp_apply, originalLinearMap_apply,
        ContinuousLinearEquiv.coe_coe, e, multiplierCoordinates_append, original_append]
    have hfun : (fun v => F (q, Fin.append (Fin.append t lam) v)) =
        fun v => S.equation (Fin.append (Fin.append q t) v) := by
      funext v
      simp only [F, Function.comp_apply, hQ]
    rw [hfun]
    apply hreg.2 (Fin.append q t) x
    change Fin.append (Fin.append q t) x ∈ S.domain ∧
      S.equation (Fin.append (Fin.append q t) x) = 0
    exact ⟨by simpa only [U, Set.mem_preimage, hQ] using hx,
      by simpa only [F, Function.comp_apply, hQ] using hFx⟩
  have hae := ae_common_regular_tilts hU F hF hblock L hL
  filter_upwards [hae] with ell hell
  filter_upwards [hell] with q hq
  intro y hy hLy
  exact hq y hy.1 hy.2 hLy

/-- A single tilt gives regular multiplier equations for almost every retained
parameter, simultaneously at every solution. -/
theorem exists_regular_multiplier_tilt {b r n : ℕ} (S : OpenSystem (b + r) n n)
    (hreg : S.RowRegular) :
    ∃ ell : Space (r + n), ∀ᵐ q : Space b ∂volume,
      ∀ y : Space ((r + n) + n),
        S.original n (multiplierCoordinates b r n n (q, y)) ∈ S.zeros →
        multiplierMap S (multiplierDirections b r n)
          (multiplierCoordinates b r n n (q, y)) = ell →
        Function.Bijective (fderiv ℝ (fun v =>
          (S.equation (S.original n (multiplierCoordinates b r n n (q, v))),
            multiplierMap S (multiplierDirections b r n)
              (multiplierCoordinates b r n n (q, v)))) y) :=
  (ae_regular_multiplier_tilts S hreg (multiplierDirections b r n)).exists

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.ae_regular_multiplier_tilts
#print axioms Hilbert16.ProjectionCount.exists_regular_multiplier_tilt
