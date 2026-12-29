import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.PackageProofs.PathEstimates.Construction.AffineSum
import Hilbert16.PackageProofs.PathEstimates.Construction.EntireCap
import Hilbert16.PackageProofs.PathEstimates.Construction.RealPaths
import Hilbert16.PackageProofs.PathEstimates.Construction.TowerCompare
import Hilbert16.PackageProofs.PathEstimates.Construction.TaylorPoly
/-!
# Consequences of vertical jet bounds

A function on a symmetric interval with real value `a` and derivative `I b`
at `0` and with second derivatives bounded by `M` has real part within
`M w²` of `a`, imaginary part within `M w²` of `w b`, and derivative within
`M |w|` of `I b`.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimates

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

theorem uIcc_subset_Ioo {ρ w : ℝ} (hw : w ∈ Ioo (-ρ) ρ) : uIcc 0 w ⊆ Ioo (-ρ) ρ := by
  intro t ht
  rw [mem_uIcc] at ht
  obtain ⟨h1, h2⟩ := hw
  constructor <;> rcases ht with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith

theorem taylor_consequences {g : ℝ → ℂ} {ρ M : ℝ} {S : ℕ} (hS : 2 ≤ S)
    (hg : VSm g (Ioo (-ρ) ρ)) (hM : VJ S M g (Ioo (-ρ) ρ)) {a b : ℝ} (h0 : g 0 = a)
    (h1 : deriv g 0 = Complex.I * b) {w : ℝ} (hw : w ∈ Ioo (-ρ) ρ) :
    |(g w).re - a| ≤ M * w ^ 2 ∧ |(g w).im - w * b| ≤ M * w ^ 2 ∧
      ‖deriv g w - Complex.I * b‖ ≤ M * |w| := by
  have hT := taylor_two_bounds isOpen_Ioo (uIcc_subset_Ioo hw) (hg 2)
    (fun t ht => hM t (uIcc_subset_Ioo hw ht) 2 (by norm_num) hS)
  rw [h0, h1] at hT
  obtain ⟨t1, t2⟩ := hT
  have e : g w - (a : ℂ) - (w : ℂ) * (Complex.I * b) =
      ((g w).re - a : ℝ) + ((g w).im - w * b : ℝ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [e] at t1
  set Z : ℂ := ((g w).re - a : ℝ) + ((g w).im - w * b : ℝ) * Complex.I with hZ
  have hre : Z.re = (g w).re - a := by simp [hZ]
  have him : Z.im = (g w).im - w * b := by simp [hZ]
  refine ⟨?_, ?_, t2⟩
  · have := Complex.abs_re_le_norm Z
    rw [hre] at this; linarith
  · have := Complex.abs_im_le_norm Z
    rw [him] at this; linarith

theorem mvt_first {g : ℝ → ℂ} {ρ M : ℝ} {S : ℕ} (hS : 1 ≤ S) (hg : VSm g (Ioo (-ρ) ρ))
    (hM : VJ S M g (Ioo (-ρ) ρ)) {w : ℝ} (hw : w ∈ Ioo (-ρ) ρ) (h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ) :
    ‖g w - g 0‖ ≤ M * |w| := by
  have hd : ∀ x ∈ Ioo (-ρ) ρ, DifferentiableAt ℝ g x := fun x hx =>
    (((hg 1).contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by norm_num))
  have hb : ∀ x ∈ Ioo (-ρ) ρ, ‖deriv g x‖ ≤ M := fun x hx => by
    have := hM x hx 1 le_rfl hS
    rwa [iteratedDeriv_one] at this
  have := Convex.norm_image_sub_le_of_norm_deriv_le hd hb (convex_Ioo _ _) h0 hw
  simpa [Real.norm_eq_abs] using this

end Hilbert16.PackageProofs.PathEstimates
