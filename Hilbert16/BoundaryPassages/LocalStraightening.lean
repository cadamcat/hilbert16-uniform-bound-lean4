import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Hilbert16.Blueprint.Subdivision.Boundary.PlanarDeterminant
import Hilbert16.BoundaryPassages.OrientedSides
import Hilbert16.Challenge
/-! # Local transverse coordinates for regular planar curves -/

noncomputable section

namespace Hilbert16.BoundaryPassages

open Set Filter Hilbert16.Blueprint
open scoped Topology

def normalVector (v : Plane) : Plane := (-v.2, v.1)

def tangentSquare (v : Plane) : ℝ := v.1 ^ 2 + v.2 ^ 2

theorem tangentSquare_pos {v : Plane} (hv : v ≠ 0) : 0 < tangentSquare v := by
  have h : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra! hn
    exact hv (Prod.ext hn.1 hn.2)
  rcases h with h | h <;> dsimp [tangentSquare]
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg v.2]
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg v.1]

@[simp] theorem determinant_normalVector (v : Plane) :
    planarDeterminant v (normalVector v) = tangentSquare v := by
  simp [planarDeterminant, normalVector, tangentSquare, pow_two]

/-- Coordinates with columns the tangent and its counterclockwise normal. -/
def tangentFrame (v : Plane) (hv : v ≠ 0) : Plane ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => p.1 • v + p.2 • normalVector v
      invFun := fun w => ((v.1 * w.1 + v.2 * w.2) / tangentSquare v,
        planarDeterminant v w / tangentSquare v)
      map_add' := by intro p q; ext <;> simp [normalVector] <;> ring
      map_smul' := by intro c p; ext <;> simp [normalVector] <;> ring
      left_inv := by
        intro p
        have hD : v.1 ^ 2 + v.2 ^ 2 ≠ 0 := (tangentSquare_pos hv).ne'
        ext <;> simp [normalVector, planarDeterminant, tangentSquare] <;>
          field_simp <;> ring
      right_inv := by
        intro w
        have hD : v.1 ^ 2 + v.2 ^ 2 ≠ 0 := (tangentSquare_pos hv).ne'
        ext <;> simp [normalVector, planarDeterminant, tangentSquare] <;>
          field_simp <;> ring }

@[simp] theorem tangentFrame_apply (v : Plane) (hv : v ≠ 0) (p : Plane) :
    tangentFrame v hv p = p.1 • v + p.2 • normalVector v := rfl

@[simp] theorem tangentFrame_symm_snd (v : Plane) (hv : v ≠ 0) (w : Plane) :
    ((tangentFrame v hv).symm w).2 = planarDeterminant v w / tangentSquare v := rfl

/-- The map straightening a curve by translating it along one fixed normal. -/
def curveNormalMap (z : ℝ → Plane) (v : Plane) (p : Plane) : Plane :=
  z p.1 + p.2 • normalVector v

theorem curveNormalMap_contDiff {z : ℝ → Plane} (hz : ContDiff ℝ 1 z) (v : Plane) :
    ContDiff ℝ 1 (curveNormalMap z v) :=
  (hz.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)

theorem curveNormalMap_hasFDerivAt {z : ℝ → Plane} {s : ℝ}
    (hz : DifferentiableAt ℝ z s) (hv : deriv z s ≠ 0) :
    HasFDerivAt (curveNormalMap z (deriv z s))
      (tangentFrame (deriv z s) hv : Plane →L[ℝ] Plane) (s, 0) := by
  convert (hz.hasDerivAt.hasFDerivAt.comp (s, (0 : ℝ)) hasFDerivAt_fst).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (s, (0 : ℝ)))).smul_const (normalVector (deriv z s))) using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro p
    simp [tangentFrame_apply, ContinuousLinearMap.comp_apply]

/-- A regular C¹ curve has local transverse coordinates whose second inverse
coordinate has the expected normal derivative. -/
theorem regular_curve_local_straightening {z : ℝ → Plane} (hz : ContDiff ℝ 1 z)
    (s : ℝ) (hv : deriv z s ≠ 0) :
    ∃ e : OpenPartialHomeomorph Plane Plane,
      (e : Plane → Plane) = curveNormalMap z (deriv z s) ∧
      (s, 0) ∈ e.source ∧ z s ∈ e.target ∧ e.symm (z s) = (s, 0) ∧
      ContDiffAt ℝ 1 (e.symm : Plane → Plane) (z s) ∧
      HasFDerivAt (fun w => tangentSquare (deriv z s) * (e.symm w).2)
        (determinantFunctional (deriv z s)) (z s) := by
  have hF := curveNormalMap_contDiff hz (deriv z s)
  have hd := curveNormalMap_hasFDerivAt (hz.differentiable (by norm_num) s) hv
  have hstrict := hF.contDiffAt.hasStrictFDerivAt' hd (by norm_num)
  let e := hstrict.toOpenPartialHomeomorph _
  have he : (e : Plane → Plane) = curveNormalMap z (deriv z s) := rfl
  have hsource : (s, 0) ∈ e.source :=
    hstrict.mem_toOpenPartialHomeomorph_source
  have hbase : e (s, 0) = z s := by simp [he, curveNormalMap]
  have htarget : z s ∈ e.target := hbase ▸ e.map_source hsource
  have hinv : e.symm (z s) = (s, 0) := by rw [← hbase, e.left_inv hsource]
  refine ⟨e, he, hsource, htarget, hinv, ?_, ?_⟩
  · apply e.contDiffAt_symm htarget
    · simpa only [hinv, he] using hd
    · simpa only [hinv, he] using hF.contDiffAt
  · have hi := hstrict.to_localInverse.hasFDerivAt
    have hi' : HasFDerivAt (e.symm : Plane → Plane)
        ((tangentFrame (deriv z s) hv).symm : Plane →L[ℝ] Plane) (z s) := by
      change HasFDerivAt (e.symm : Plane → Plane) _ _ at hi
      simpa only [curveNormalMap, zero_smul, add_zero] using hi
    convert (hi'.snd.const_mul (tangentSquare (deriv z s))) using 1
    apply ContinuousLinearMap.ext
    intro w
    change planarDeterminant (deriv z s) w =
      tangentSquare (deriv z s) * (planarDeterminant (deriv z s) w / tangentSquare (deriv z s))
    exact (mul_div_cancel₀ _ (tangentSquare_pos hv).ne').symm

#print axioms regular_curve_local_straightening

end Hilbert16.BoundaryPassages
