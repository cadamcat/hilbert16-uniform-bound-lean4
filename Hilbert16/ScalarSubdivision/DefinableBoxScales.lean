import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableFiberSuprema
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.ScalarCoordinateDomains
import Hilbert16.ScalarSubdivision.ScalarJetBounds
/-! # Definable replacement scales for arbitrary scalar boxes -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

def scalarClockDomain (P : ScalarIdentityPiece A) : Set (Space (a + 1)) :=
  {q | ∃ t : ℝ, Fin.snoc q t ∈ scalarCoordinateDomain P}

theorem scalarClockDomain_definable (P : ScalarIdentityPiece A) :
    GloballySubanalytic (scalarClockDomain P) :=
  (scalarCoordinateDomain_definable P).projection

theorem scalarClockDomain_actual (P : ScalarIdentityPiece A)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    Fin.snoc (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 ∈ scalarClockDomain P := by
  refine ⟨(P.coordinate x).2, ?_⟩
  rw [← scalarCoordinateTuple_eq_snoc]
  exact ⟨x, hx, rfl⟩

theorem scalarJetFiber_bounded (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    (q : Space (a + 1)) :
    BddAbove ((fun t => scalarJetSum P B.order (Fin.snoc q t)) ''
      {t | Fin.snoc q t ∈ scalarCoordinateDomain P}) := by
  refine ⟨boxJetSumConstant B * B.scale (Fin.init q) (q (Fin.last a)), ?_⟩
  rintro v ⟨t, ht, rfl⟩
  simpa only [Fin.init_snoc, Fin.snoc_last] using
    (scalarJetSum_bounds_onDomain P B ht).2

theorem scalarJetSupremum_bounds (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    {q : Space (a + 1)} (hq : q ∈ scalarClockDomain P) :
    B.scale (Fin.init q) (q (Fin.last a)) ≤
      fiberSupremum (scalarCoordinateDomain P) (scalarJetSum P B.order) q ∧
    fiberSupremum (scalarCoordinateDomain P) (scalarJetSum P B.order) q ≤
      boxJetSumConstant B * B.scale (Fin.init q) (q (Fin.last a)) := by
  obtain ⟨t, ht⟩ := hq
  have hmem : scalarJetSum P B.order (Fin.snoc q t) ∈
      (fun t => scalarJetSum P B.order (Fin.snoc q t)) ''
        {t | Fin.snoc q t ∈ scalarCoordinateDomain P} := ⟨t, ht, rfl⟩
  constructor
  · have hlower := (scalarJetSum_bounds_onDomain P B ht).1
    simp only [Fin.init_snoc, Fin.snoc_last] at hlower
    exact hlower.trans (le_csSup (scalarJetFiber_bounded P B q) hmem)
  · apply csSup_le ⟨_, hmem⟩
    rintro v ⟨s, hs, rfl⟩
    simpa only [Fin.init_snoc, Fin.snoc_last] using
      (scalarJetSum_bounds_onDomain P B hs).2

def scalarBoxScale (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    (p : Space a) (τ : ℝ) : ℝ :=
  fiberSupremum (scalarCoordinateDomain P) (scalarJetSum P B.order) (Fin.snoc p τ) /
    boxJetSumConstant B

theorem scalarBoxScale_definable (P : ScalarIdentityPiece A) (B : UniformBoxForm P) :
    GloballySubanalyticOn (scalarClockDomain P)
      (fun q => scalarBoxScale P B (Fin.init q) (q (Fin.last a))) := by
  have hsup := fiberSupremum_definable (scalarJetSum_definable P B B.order)
    (fun q _ => scalarJetFiber_bounded P B q)
  have hconstant := globallySubanalytic_polynomialGraphOn (scalarClockDomain_definable P)
    (MvPolynomial.C (boxJetSumConstant B))
  simpa only [scalarClockDomain, scalarBoxScale, Fin.snoc_init_self, MvPolynomial.eval_C] using
    globallySubanalyticOn_div hsup hconstant

theorem scalarBoxScale_comparison (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    scalarBoxScale P B (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 ≤
      B.scale (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 ∧
    B.scale (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 ≤
      boxJetSumConstant B * scalarBoxScale P B (fun j => x (Fin.castAdd 2 j))
        (P.coordinate x).1 := by
  have hbounds := scalarJetSupremum_bounds P B (scalarClockDomain_actual P hx)
  simp only [Fin.init_snoc, Fin.snoc_last] at hbounds
  constructor
  · apply (div_le_iff₀ (boxJetSumConstant_positive B)).mpr
    simpa only [mul_comm] using hbounds.2
  · unfold scalarBoxScale
    rw [mul_div_cancel₀ _ (ne_of_gt (boxJetSumConstant_positive B))]
    exact hbounds.1

theorem scalarBoxScale_positive (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    0 < scalarBoxScale P B (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 := by
  apply div_pos _ (boxJetSumConstant_positive B)
  have hbounds := scalarJetSupremum_bounds P B (scalarClockDomain_actual P hx)
  simp only [Fin.init_snoc, Fin.snoc_last] at hbounds
  exact (B.scale_positive x hx).trans_le hbounds.1

/-- Every actual uniform box admits a definable scale on its actual clock
base, with the same scalar extension, jet order and physical region.
Source: 09-subdivision.tex:355–395. -/
def definablyScaledBox (P : ScalarIdentityPiece A) (B : UniformBoxForm P) : UniformBoxForm P where
  order := B.order
  radius := B.radius
  constant := B.constant * boxJetSumConstant B
  radius_positive := B.radius_positive
  constant_positive := mul_pos B.constant_positive (boxJetSumConstant_positive B)
  scale := scalarBoxScale P B
  scale_positive x hx := scalarBoxScale_positive P B hx
  extension := B.extension
  analytic := B.analytic
  actual := B.actual
  estimates x hx := by
    refine ⟨(B.estimates x hx).1, ?_, ?_⟩
    · intro z hz
      apply ((B.estimates x hx).2.1 z hz).trans
      calc
        _ ≤ B.constant * (boxJetSumConstant B *
            scalarBoxScale P B (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1) :=
          mul_le_mul_of_nonneg_left (scalarBoxScale_comparison P B hx).2
            (le_of_lt B.constant_positive)
        _ = _ := by ring
    · exact (scalarBoxScale_comparison P B hx).1.trans (B.estimates x hx).2.2

theorem definablyScaledBox_scale_definable (P : ScalarIdentityPiece A) (B : UniformBoxForm P) :
    GloballySubanalyticOn (scalarClockDomain P)
      (fun q => (definablyScaledBox P B).scale (Fin.init q) (q (Fin.last a))) :=
  scalarBoxScale_definable P B

#print axioms scalarJetSupremum_bounds
#print axioms scalarBoxScale_definable
#print axioms scalarBoxScale_comparison
#print axioms scalarBoxScale_positive
#print axioms definablyScaledBox
#print axioms definablyScaledBox_scale_definable

end Hilbert16.ScalarSubdivision
