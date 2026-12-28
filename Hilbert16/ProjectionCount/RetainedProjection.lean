import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.BlockDerivative
import Hilbert16.ProjectionCount.LevelDerivative
import Hilbert16.ProjectionCount.ZeroLevelChart
/-!
# Regular values of projections retaining parameters

For a regular equation locus, the bad values of a projection that retains a
parameter block are detected by a square Jacobian with that block fixed.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open scoped ContDiff Topology
open Hilbert16.Blueprint MeasureTheory

/-- A linear change of source coordinates preserves derivative bijectivity. -/
theorem derivative_precomp_equiv_bijective_iff
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : E ≃L[ℝ] F) (f : F → G) (x : E) (hf : DifferentiableAt ℝ f (e x)) :
    Function.Bijective (fderiv ℝ (f ∘ e) x) ↔
      Function.Bijective (fderiv ℝ f (e x)) := by
  rw [(hf.hasFDerivAt.comp x e.hasFDerivAt).fderiv]
  change Function.Bijective ((fderiv ℝ f (e x)) ∘ e) ↔ _
  exact Function.Bijective.of_comp_iff _ e.bijective

/-- A linear change of target coordinates preserves derivative bijectivity. -/
theorem derivative_postcomp_equiv_bijective_iff
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : F ≃L[ℝ] G) (f : E → F) (x : E) (hf : DifferentiableAt ℝ f x) :
    Function.Bijective (fderiv ℝ (e ∘ f) x) ↔
      Function.Bijective (fderiv ℝ f x) := by
  rw [(e.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  change Function.Bijective (e ∘ fderiv ℝ f x) ↔ _
  exact Function.Bijective.of_comp_iff' e.bijective _

/-- The Jacobian of equations together with a parameter-retaining projection is
bijective exactly when the equation and tilt Jacobian at fixed parameters is. -/
theorem retained_parameter_derivative_bijective_iff
    {B Y Q K : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (F : B × Y → Q) (L : B × Y → K) (b : B) (y : Y)
    (hF : DifferentiableAt ℝ F (b, y)) (hL : DifferentiableAt ℝ L (b, y)) :
    Function.Bijective (fderiv ℝ (fun z => (F z, (z.1, L z))) (b, y)) ↔
      Function.Bijective (fderiv ℝ (fun v => (F (b, v), L (b, v))) y) := by
  let e : (Q × (B × K)) ≃L[ℝ] (B × (Q × K)) :=
    ((ContinuousLinearEquiv.prodAssoc ℝ Q B K).symm.trans
      ((ContinuousLinearEquiv.prodComm ℝ Q B).prodCongr
        (ContinuousLinearEquiv.refl ℝ K))).trans
      (ContinuousLinearEquiv.prodAssoc ℝ B Q K)
  let H : B × Y → Q × (B × K) := fun z => (F z, (z.1, L z))
  have hH : DifferentiableAt ℝ H (b, y) :=
    hF.prodMk (differentiableAt_fst.prodMk hL)
  have heH : e ∘ H = fun z => (z.1, (F z, L z)) := rfl
  have hbij := derivative_postcomp_equiv_bijective_iff e H (b, y) hH
  rw [heH] at hbij
  exact hbij.symm.trans
    (product_augmented_derivative_bijective_iff (fun z => (F z, L z)) b y
      (hF.prodMk hL))

@[simp] theorem appendCoordinates_apply {r n : ℕ} (z : Space r × Space n) :
    appendCoordinates r n z = Fin.append z.1 z.2 := rfl

@[simp] theorem appendCoordinates_symm_apply {r n : ℕ} (z : Space (r + n)) :
    (appendCoordinates r n).symm z =
      (parameterCoordinates z, fun i => z (Fin.natAdd r i)) := rfl

/-- Group the last two blocks while retaining the same concatenated coordinates. -/
def regroupCoordinates (b k n : ℕ) :
    (Space b × Space (k + n)) ≃L[ℝ] Space ((b + k) + n) :=
  ((((ContinuousLinearEquiv.refl ℝ (Space b)).prodCongr (appendCoordinates k n).symm).trans
      (ContinuousLinearEquiv.prodAssoc ℝ (Space b) (Space k) (Space n)).symm).trans
      ((appendCoordinates b k).prodCongr (ContinuousLinearEquiv.refl ℝ (Space n)))).trans
      (appendCoordinates (b + k) n)

@[simp] theorem regroupCoordinates_symm_append {b k n : ℕ}
    (q : Space (b + k)) (x : Space n) :
    (regroupCoordinates b k n).symm (Fin.append q x) =
      (parameterCoordinates q, Fin.append (fun i => q (Fin.natAdd b i)) x) := by
  simp [regroupCoordinates, parameterCoordinates]
  ext i
  simp [parameterCoordinates]

/-- For a smooth parameter-retaining projection on a regular equation locus,
the values arising from singular square systems at fixed parameters are null. -/
theorem retained_projection_bad_values_null {b k n : ℕ}
    {U : Set (Space b × Space (k + n))} (hU : IsOpen U)
    (F : Space b × Space (k + n) → Space n) (hF : ContDiffOn ℝ ∞ F U)
    (hreg : ∀ (b₀ : Space b) (t : Space k) (x : Space n),
      (b₀, Fin.append t x) ∈ U → F (b₀, Fin.append t x) = 0 →
      Function.Surjective (fderiv ℝ (fun v => F (b₀, Fin.append t v)) x))
    (L : Space b × Space (k + n) → Space k) (hL : ContDiffOn ℝ ∞ L U)
    (s : Set (Space b × Space (k + n))) (hs : ∀ z ∈ s, z ∈ U ∧ F z = 0)
    (hsing : ∀ z ∈ s, ¬ Function.Bijective
      (fderiv ℝ (fun v => (F (z.1, v), L (z.1, v))) z.2)) :
    volume ((fun z => Fin.append z.1 (L z)) '' s) = 0 := by
  let e := regroupCoordinates b k n
  let P : Space b × Space (k + n) → Space (b + k) := fun z => Fin.append z.1 (L z)
  have hpair : ContDiffOn ℝ ∞ (fun z => (z.1, L z)) U :=
    contDiffOn_fst.prodMk hL
  have hP : ContDiffOn ℝ ∞ P U :=
    (appendCoordinates b k).contDiff.comp_contDiffOn hpair
  let U' : Set (Space ((b + k) + n)) := e.symm ⁻¹' U
  let s' : Set (Space ((b + k) + n)) := e.symm ⁻¹' s
  let F' : Space ((b + k) + n) → Space n := fun z => F (e.symm z)
  let P' : Space ((b + k) + n) → Space (b + k) := fun z => P (e.symm z)
  have hU' : IsOpen U' := hU.preimage e.symm.continuous
  have hF' : ContDiffOn ℝ ∞ F' U' :=
    hF.comp e.symm.contDiff.contDiffOn (fun z hz => hz)
  have hP' : ContDiffOn ℝ ∞ P' U' :=
    hP.comp e.symm.contDiff.contDiffOn (fun z hz => hz)
  have hreg' : ∀ (q : Space (b + k)) (x : Space n),
      Fin.append q x ∈ U' → F' (Fin.append q x) = 0 →
      Function.Surjective (fderiv ℝ (fun v => F' (Fin.append q v)) x) := by
    intro q x hroot hzero
    have hroot' : (parameterCoordinates q, Fin.append (fun i => q (Fin.natAdd b i)) x) ∈ U := by
      simpa only [U', Set.mem_preimage, e, regroupCoordinates_symm_append] using hroot
    have hzero' : F (parameterCoordinates q,
        Fin.append (fun i => q (Fin.natAdd b i)) x) = 0 := by
      simpa only [F', e, regroupCoordinates_symm_append] using hzero
    have hfun : (fun v => F' (Fin.append q v)) =
        fun v => F (parameterCoordinates q, Fin.append (fun i => q (Fin.natAdd b i)) v) := by
      funext v
      simp only [F', e, regroupCoordinates_symm_append]
    rw [hfun]
    exact hreg _ _ _ hroot' hzero'
  have hs' : ∀ z ∈ s', z ∈ U' ∧ F' z = 0 := by
    intro z hz
    exact hs (e.symm z) hz
  have hsing' : ∀ z ∈ s', ¬ Function.Bijective
      (fderiv ℝ (fun v => (F' v, P' v)) z) := by
    intro z hz
    have hzU : e.symm z ∈ U := (hs (e.symm z) hz).1
    have hFAt : DifferentiableAt ℝ F (e.symm z) :=
      (hF.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
    have hLAt : DifferentiableAt ℝ L (e.symm z) :=
      (hL.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
    have hPAt : DifferentiableAt ℝ P (e.symm z) :=
      (hP.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
    let H : Space b × Space (k + n) → Space n × (Space b × Space k) :=
      fun v => (F v, (v.1, L v))
    let o := (ContinuousLinearEquiv.refl ℝ (Space n)).prodCongr (appendCoordinates b k)
    have hH : DifferentiableAt ℝ H (e.symm z) :=
      hFAt.prodMk (differentiableAt_fst.prodMk hLAt)
    have hoH : o ∘ H = fun v => (F v, P v) := rfl
    have hout := derivative_postcomp_equiv_bijective_iff o H (e.symm z) hH
    rw [hoH] at hout
    have hin := derivative_precomp_equiv_bijective_iff e.symm
      (fun v => (F v, P v)) z (hFAt.prodMk hPAt)
    intro hbij
    have hretained := hout.mp (hin.mp hbij)
    exact hsing (e.symm z) hz
      ((retained_parameter_derivative_bijective_iff F L (e.symm z).1 (e.symm z).2
        hFAt hLAt).mp hretained)
  have hnull := regular_level_critical_values_null hU' F' hF' hreg' P' hP' s' hs' hsing'
  have himage : P' '' s' = P '' s := by
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e.symm z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨e z, ?_, ?_⟩
      · change e.symm (e z) ∈ s
        simpa using hz
      · change P (e.symm (e z)) = P z
        simp
  rwa [himage] at hnull

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.derivative_precomp_equiv_bijective_iff
#print axioms Hilbert16.ProjectionCount.derivative_postcomp_equiv_bijective_iff
#print axioms Hilbert16.ProjectionCount.retained_parameter_derivative_bijective_iff
#print axioms Hilbert16.ProjectionCount.retained_projection_bad_values_null
