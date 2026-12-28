import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableImages
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.ScalarSubdivision.StateTranslation
/-! # Finite centered state bins and their actual projected bases -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

theorem exists_finite_real_bins (lo hi : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℕ, ∃ center : Fin q → ℝ, ∀ z ∈ Icc lo hi, ∃ k, |z - center k| < δ := by
  classical
  have hcover : Icc lo hi ⊆ ⋃ x : Icc lo hi, Metric.ball (x : ℝ) δ := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self hδ⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
    (fun x : Icc lo hi => Metric.ball (x : ℝ) δ) (fun _ => Metric.isOpen_ball) hcover
  let I := {x : Icc lo hi // x ∈ s}
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, fun k => (e.symm k).val.val, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := mem_iUnion.mp (hs hz)
  obtain ⟨hxs, hx⟩ := mem_iUnion.mp hx
  refine ⟨e ⟨x, hxs⟩, ?_⟩
  simpa only [e.symm_apply_apply, Metric.mem_ball, Real.dist_eq] using hx

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

def stateBinRegion (P : ScalarIdentityPiece A) (center δ : ℝ) : Set (Space (a + 2)) :=
  {x | x ∈ P.region ∧ center - δ < (P.coordinate x).2 ∧ (P.coordinate x).2 < center + δ}

theorem stateBinRegion_definable (P : ScalarIdentityPiece A) (center δ : ℝ) :
    GloballySubanalytic (stateBinRegion P center δ) := by
  have hstate : GloballySubanalyticOn P.region (fun x => (P.coordinate x).2) := by
    simpa using P.coordinate_definable 1
  have hc (c : ℝ) : GloballySubanalyticOn P.region (fun _ => c) := by
    simpa using globallySubanalytic_polynomialGraphOn P.region_definable (MvPolynomial.C c)
  have h := (globallySubanalytic_lt (hc (center - δ)) hstate).inter
    (globallySubanalytic_lt hstate (hc (center + δ)))
  convert h using 1
  ext x
  simp only [stateBinRegion, mem_setOf_eq, mem_inter_iff]
  tauto

theorem stateBinRegion_fiber_open (P : ScalarIdentityPiece A) (center δ : ℝ) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ stateBinRegion P center δ} := by
  have hc : ContinuousOn (fun z : Plane => (P.coordinate (Fin.append p (planeCoordinates z))).2)
      {z | Fin.append p (planeCoordinates z) ∈ P.region} :=
    fun z hz => (P.coordinate_analytic p z hz).continuousAt.snd.continuousWithinAt
  have h := hc.isOpen_inter_preimage (P.region_fiber_open p)
    (isOpen_Ioo (a := center - δ) (b := center + δ))
  convert h using 1
  ext z
  simp only [stateBinRegion, mem_inter_iff, mem_preimage, mem_Ioo, mem_setOf_eq]

def stateBinPiece (P : ScalarIdentityPiece A) (center δ : ℝ) : ScalarIdentityPiece A :=
  restrictScalarPiece P (stateBinRegion P center δ) (fun _ hx => hx.1)
    (stateBinRegion_fiber_open P center δ) (stateBinRegion_definable P center δ)

def centeredStateBinPiece (P : ScalarIdentityPiece A) (center δ : ℝ) : ScalarIdentityPiece A :=
  stateTranslationPiece (stateBinPiece P center δ) center

theorem stateBinRegion_abs (P : ScalarIdentityPiece A) (center δ : ℝ)
    {x : Space (a + 2)} (hx : x ∈ stateBinRegion P center δ) :
    |(P.coordinate x).2 - center| < δ := by
  exact abs_lt.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩

theorem centeredStateBinPiece_state_small (P : ScalarIdentityPiece A) (center δ : ℝ)
    {x : Space (a + 2)} (hx : x ∈ (centeredStateBinPiece P center δ).region) :
    |((centeredStateBinPiece P center δ).coordinate x).2| < δ := by
  unfold centeredStateBinPiece
  rw [stateTranslationPiece_coordinate]
  exact stateBinRegion_abs P center δ hx

/-- Bins cover the entire bounded actual state interval. Their recentered
charts retain exact fields, physical openness and actual frontiers.
Source: 09-subdivision.tex:276–289. -/
theorem exists_centeredStateBinSubdivision (P : ScalarIdentityPiece A) (lo hi : ℝ)
    (hstate : ∀ x ∈ P.region, (P.coordinate x).2 ∈ Icc lo hi)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : ScalarPieceSubdivision P, ∀ k, ∃ center : ℝ,
      D.piece k = centeredStateBinPiece P center δ := by
  obtain ⟨q, center, hcover⟩ := exists_finite_real_bins lo hi hδ
  refine ⟨{
    count := q
    piece k := centeredStateBinPiece P (center k) δ
    subset := fun _ _ hx => hx.1
    dense := ?_ }, fun k => ⟨center k, rfl⟩⟩
  intro p z hz
  obtain ⟨k, hk⟩ := hcover _ (hstate _ hz)
  refine mem_iUnion.mpr ⟨k, subset_closure ⟨hz, ?_, ?_⟩⟩ <;>
    linarith [(abs_lt.mp hk).1, (abs_lt.mp hk).2]

def stateBinMeetingBase (P : ScalarIdentityPiece A) (center δ : ℝ) : Set (Space (a + 1)) :=
  clockBasePoint P '' stateBinRegion P center δ

theorem stateBinMeetingBase_definable (P : ScalarIdentityPiece A) (center δ : ℝ) :
    GloballySubanalytic (stateBinMeetingBase P center δ) :=
  globallySubanalytic_definable_image (stateBinRegion_definable P center δ) (clockBasePoint P)
    (fun j => globallySubanalyticOn_mono (clockInput_definable P j)
      (stateBinRegion_definable P center δ) (fun _ hx => hx.1))

/-- The pole bound on a larger complex disk is supplied by an actual
point meeting this bin on the same projected base.
Source: 09-subdivision.tex:278–289. -/
theorem stateBinMeetingBase_pole_free {q : ℕ} (P : ScalarIdentityPiece A)
    (pole : Fin q → Space (a + 1) → ℂ) {r δ : ℝ} (hr : 0 < r) (hδ : δ < r / 8)
    (hsep : ∀ x ∈ P.region, ∀ k, r ≤ ‖((P.coordinate x).2 : ℂ) - pole k (clockBasePoint P x)‖)
    (center : ℝ) {v : Space (a + 1)} (hv : v ∈ stateBinMeetingBase P center δ)
    (k : Fin q) {z : ℂ} (hz : ‖z - (center : ℂ)‖ < 2 * δ) :
    r / 2 < ‖z - pole k v‖ := by
  obtain ⟨x, hx, rfl⟩ := hv
  have hxc : ‖((P.coordinate x).2 : ℂ) - (center : ℂ)‖ < δ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact stateBinRegion_abs P center δ hx
  exact pole_free_larger_disk hr hδ hxc (hsep x hx.1 k) hz

#print axioms exists_centeredStateBinSubdivision
#print axioms stateBinMeetingBase_definable
#print axioms stateBinMeetingBase_pole_free

end Hilbert16.ScalarSubdivision
