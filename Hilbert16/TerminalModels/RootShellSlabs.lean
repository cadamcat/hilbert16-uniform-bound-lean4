import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableComplexProducts
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.TerminalModels.AffineStatePieces
/-! # State slabs as affine-chart domains

A shell about a parameter-only center is cut by a strict inequality on the
state offset, so each slab keeps open fibers and a definable region. In the
affine chart the slab `|(z - c p) - t| < δ` is the chart ball about `t / σ`.
Source: 09-subdivision.tex:115–145,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Triangle inequality for `|·|` on `ℝ`, via `dist`. -/
theorem abs_triangle (a b c : ℝ) : |a - c| ≤ |a - b| + |b - c| := by
  have h := dist_triangle a b c
  rwa [dist_eq_norm, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs] at h

/-- The region of an affine-chart domain cut by a strict state slab about an
offset `t` of the center. -/
def slabRegion {P : ScalarIdentityPiece A} {c : Space a → ℝ}
    (D : AffineStateDomain P c) (t δ : ℝ) : Set (Space (a + 2)) :=
  {x | x ∈ D.region ∧
    |(P.coordinate x).2 - c (fun i => x (Fin.castAdd 2 i)) - t| < δ}

theorem mem_slabRegion {P : ScalarIdentityPiece A} {c : Space a → ℝ}
    (D : AffineStateDomain P c) (t δ : ℝ) (x : Space (a + 2)) :
    x ∈ slabRegion D t δ ↔ x ∈ D.region ∧
      |(P.coordinate x).2 - c (fun i => x (Fin.castAdd 2 i)) - t| < δ := by
  rfl

theorem slabRegion_definable {P : ScalarIdentityPiece A} {c : Space a → ℝ}
    (D : AffineStateDomain P c) (t δ : ℝ) :
    GloballySubanalytic (slabRegion D t δ) := by
  have hstate : GloballySubanalyticOn D.region
      (fun x => (P.coordinate x).2) := by
    have h := P.coordinate_definable 1
    simp only [one_ne_zero, ↓reduceIte] at h
    exact globallySubanalyticOn_mono h D.definable D.subset
  have hF : GloballySubanalyticOn D.region
      (fun x => (P.coordinate x).2 - c (fun i => x (Fin.castAdd 2 i)) - t) :=
    Hilbert16.ScalarSubdivision.globallySubanalyticOn_sub
      (Hilbert16.ScalarSubdivision.globallySubanalyticOn_sub
        hstate D.center_definable)
      (Hilbert16.Preparation.GloballySubanalyticOn.const D.definable t)
  have h := globallySubanalytic_lt (globallySubanalyticOn_abs hF)
    (Hilbert16.Preparation.GloballySubanalyticOn.const D.definable δ)
  convert h using 1
  ext x
  rfl

theorem slabRegion_fiber_open {P : ScalarIdentityPiece A} {c : Space a → ℝ}
    (D : AffineStateDomain P c) (t δ : ℝ) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ slabRegion D t δ} := by
  have hc : ContinuousOn
      (fun z : Plane => (P.coordinate (Fin.append p (planeCoordinates z))).2 -
        c p - t)
      {z | Fin.append p (planeCoordinates z) ∈ D.region} := by
    intro z hz
    have hQ : Fin.append p (planeCoordinates z) ∈ P.region := D.subset hz
    have han := (P.coordinate_analytic p z hQ).continuousAt
    exact (((han.snd).sub continuousAt_const).sub
      continuousAt_const).continuousWithinAt
  have h := hc.isOpen_inter_preimage (D.fiber_open p) (isOpen_Ioo (a := -δ) (b := δ))
  convert h using 1
  ext z
  simp only [slabRegion, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioo]
  constructor
  · intro hxz
    refine ⟨hxz.1, ?_, ?_⟩
    · have h2 := hxz.2
      simp only [Fin.append_left] at h2 ⊢
      linarith [abs_lt.mp h2]
    · have h2 := hxz.2
      simp only [Fin.append_left] at h2 ⊢
      linarith [abs_lt.mp h2]
  · intro hxz
    refine ⟨hxz.1, ?_⟩
    have h1 : -(δ) < (P.coordinate (Fin.append p (planeCoordinates z))).2 -
        c p - t := by
      simpa only [Fin.append_left] using hxz.2.1
    have h2 : (P.coordinate (Fin.append p (planeCoordinates z))).2 -
        c p - t < δ := by
      simpa only [Fin.append_left] using hxz.2.2
    have habs := abs_lt.mpr ⟨h1, h2⟩
    simpa only [Fin.append_left] using habs

/-- A strict state slab of an affine-chart domain is again such a domain. -/
def slabDomain {P : ScalarIdentityPiece A} {c : Space a → ℝ}
    (D : AffineStateDomain P c) (t δ : ℝ) : AffineStateDomain P c where
  region := slabRegion D t δ
  subset := fun _ hx => D.subset hx.1
  fiber_open := slabRegion_fiber_open D t δ
  definable := slabRegion_definable D t δ
  center_definable := globallySubanalyticOn_mono D.center_definable
    (slabRegion_definable D t δ) (fun _ hx => hx.1)

/-- In the affine chart of scale `σ`, the slab about `σ * w0` of radius
`σ * η` is the chart ball about `w0`. -/
theorem slabDomain_chart_mem {P : ScalarIdentityPiece A} {c : Space a → ℝ}
    (D : AffineStateDomain P c) {σ : ℝ} (hσ : 0 < σ) (w0 : ℝ) {η : ℝ}
    (x : Space (a + 2))
    (hx : x ∈ (slabDomain D (σ * w0) (σ * η)).region) :
    |((P.coordinate x).2 - c (fun i => x (Fin.castAdd 2 i))) / σ - w0| < η := by
  have h := hx.2
  have hσ0 : σ ≠ 0 := hσ.ne'
  have e : ∀ (A : ℝ), A / σ - w0 = (A - σ * w0) / σ := fun A => by
    field_simp
  rw [abs_lt] at h ⊢
  rw [e ((P.coordinate x).2 - c (fun i => x (Fin.castAdd 2 i)))]
  constructor
  · rw [lt_div_iff₀ hσ]
    linarith [h.1]
  · rw [div_lt_iff₀ hσ]
    linarith [h.2]

/-- The slab gives two-sided bounds on the distance from the center. -/
theorem slabDomain_dist_bounds {P : ScalarIdentityPiece A} {c : Space a → ℝ}
    (D : AffineStateDomain P c) {σ : ℝ} (hσ : 0 < σ) (w0 : ℝ) {η : ℝ}
    (x : Space (a + 2))
    (hx : x ∈ (slabDomain D (σ * w0) (σ * η)).region) :
    σ * (|w0| - η) ≤ |(P.coordinate x).2 - c (fun i => x (Fin.castAdd 2 i))| ∧
      |(P.coordinate x).2 - c (fun i => x (Fin.castAdd 2 i))| ≤ σ * (|w0| + η) := by
  have h := hx.2
  have habs : |(P.coordinate x).2 - c (fun i => x (Fin.castAdd 2 i)) - σ * w0| <
      σ * η := h
  have hw : |σ * w0| = σ * |w0| := by
    rw [abs_mul, abs_of_pos hσ]
  have htri1 : |(P.coordinate x).2 - c (fun i => x (Fin.castAdd 2 i))| ≤
      |(P.coordinate x).2 - c (fun i => x (Fin.castAdd 2 i)) - σ * w0| + |σ * w0| := by
    have hh := abs_triangle ((P.coordinate x).2 - c (fun i => x (Fin.castAdd 2 i)))
      (σ * w0) 0
    rwa [sub_zero, sub_zero] at hh
  have htri2 : |σ * w0| ≤
      |(P.coordinate x).2 - c (fun i => x (Fin.castAdd 2 i)) - σ * w0| +
      |(P.coordinate x).2 - c (fun i => x (Fin.castAdd 2 i))| := by
    have hh := abs_triangle (σ * w0)
      ((P.coordinate x).2 - c (fun i => x (Fin.castAdd 2 i))) 0
    rwa [sub_zero, sub_zero, abs_sub_comm (σ * w0)] at hh
  rw [hw] at htri1 htri2
  constructor <;> linarith

end Hilbert16.TerminalModels
