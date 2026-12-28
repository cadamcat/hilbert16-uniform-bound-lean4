import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.JetSelection
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientClockSubdivision
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PhysicalScalarJets
import Hilbert16.ScalarSubdivision.PreparedBoxScaleRegularity
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.ScalarRestrictions
/-! # Open selectors for generic actual scalar box jets -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn PreparedFamily)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

def preparedBoxJetSelectorRegion_reg (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    (C : Set (Space (a + 1))) (ε : ℕ → ℝ) (i : ℕ) : Set (Space (a + 2)) :=
  {x | x ∈ preparedClockRegion P C ∧ ε i / 2 * physicalBoxScale P B x < |physicalScalarJet P i x| ∧
    ∀ j : Fin i, |physicalScalarJet P j.val x| < ε j.val * physicalBoxScale P B x}

theorem preparedBoxJetSelectorRegion_definable_reg (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    {C : Set (Space (a + 1))} (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (ε : ℕ → ℝ) (i : ℕ) : GloballySubanalytic (preparedBoxJetSelectorRegion_reg P B C ε i) := by
  let T := clockCellRestriction P C hC hopen
  have hjet (k : ℕ) := globallySubanalyticOn_mono
    (globallySubanalyticOn_abs (physicalScalarJet_definable P B k)) T.region_definable
    (fun _ hx => hx.1)
  have hscale := globallySubanalyticOn_mono (physicalBoxScale_definable P B)
    T.region_definable (fun _ hx => hx.1)
  have hlarge := globallySubanalytic_lt (globallySubanalyticOn_const_mul hscale (ε i / 2)) (hjet i)
  have hsmall := globallySubanalytic_forall_fin
    (fun j : Fin i => {x | x ∈ T.region ∧
      |physicalScalarJet P j.val x| < ε j.val * physicalBoxScale P B x})
    (fun j => globallySubanalytic_lt (hjet j.val) (globallySubanalyticOn_const_mul hscale (ε j.val)))
  convert hlarge.inter hsmall using 1
  ext x
  change (x ∈ T.region ∧ _ ∧ _) ↔ (x ∈ T.region ∧ _) ∧ ∀ j : Fin i, x ∈ T.region ∧ _
  exact ⟨fun hx => ⟨⟨hx.1, hx.2.1⟩, fun j => ⟨hx.1, hx.2.2 j⟩⟩,
    fun hx => ⟨hx.1.1, hx.1.2, fun j => (hx.2 j).2⟩⟩

theorem preparedBoxJetSelectorRegion_fiber_open_reg (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    {C : Set (Space (a + 1))} (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C (boxScalePreparationData P B)) (ε : ℕ → ℝ) (i : ℕ) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ preparedBoxJetSelectorRegion_reg P B C ε i} := by
  let T := clockCellRestriction P C hC hopen
  have hjet (k : ℕ) (p : Space a) : ContinuousOn
      (fun z : Plane => |physicalScalarJet P k (Fin.append p (planeCoordinates z))|)
      {z | Fin.append p (planeCoordinates z) ∈ T.region} :=
    ((physicalScalarJet_continuousOn P k p).mono (fun _ hx => hx.1)).abs
  have hscale (p : Space a) := preparedBoxScale_continuousOn P B hC hopen Q p
  have hlarge := scalarComparison_fiber_open T
    (fun x => ε i / 2 * physicalBoxScale P B x) (fun x => |physicalScalarJet P i x|)
    (fun p => continuousOn_const.mul (hscale p)) (hjet i) p
  let cuts (j : Fin i) : Set Plane := {z | Fin.append p (planeCoordinates z) ∈ T.region ∧
    |physicalScalarJet P j.val (Fin.append p (planeCoordinates z))| <
      ε j.val * physicalBoxScale P B (Fin.append p (planeCoordinates z))}
  have hcuts (j : Fin i) : IsOpen (cuts j) :=
    scalarComparison_fiber_open T (fun x => |physicalScalarJet P j.val x|)
      (fun x => ε j.val * physicalBoxScale P B x) (hjet j.val)
      (fun p => continuousOn_const.mul (hscale p)) p
  convert hlarge.inter (isOpen_iInter_of_finite hcuts) using 1
  ext z
  simp only [preparedBoxJetSelectorRegion_reg, cuts, mem_setOf_eq, mem_inter_iff, mem_iInter]
  exact ⟨fun hz => ⟨⟨hz.1, hz.2.1⟩, fun j => ⟨hz.1, hz.2.2 j⟩⟩,
    fun hz => ⟨hz.1.1, hz.1.2, fun j => (hz.2 j).2⟩⟩

def preparedBoxJetSelectorPiece_reg (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    {C : Set (Space (a + 1))} (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C (boxScalePreparationData P B)) (ε : ℕ → ℝ) (i : ℕ) :
    ScalarIdentityPiece A :=
  restrictScalarPiece P (preparedBoxJetSelectorRegion_reg P B C ε i) (fun _ hx => hx.1.1)
    (preparedBoxJetSelectorRegion_fiber_open_reg P B hC hopen Q ε i)
    (preparedBoxJetSelectorRegion_definable_reg P B hC hopen ε i)

/-- Half-margin overlaps give actual open selectors covering every
point of the prepared physical region, including threshold equalities.
Source: 09-subdivision.tex:355–363. -/
theorem preparedBoxJetSelectorRegions_cover_reg (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    {C : Set (Space (a + 1))} {ε : ℕ → ℝ}
    (hpositive : ∀ j ≤ B.order, 0 < ε j)
    (hε : ∑ j ∈ Finset.range (B.order + 1), ε j < 1)
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P C) :
    ∃ i : Fin (B.order + 1), x ∈ preparedBoxJetSelectorRegion_reg P B C ε i.val := by
  have hL := physicalBoxScale_positive P B hx.1
  obtain ⟨i, hi, hlarge, hsmall⟩ := exists_first_large_jet_reg ε
    (fun k => |physicalScalarJet P k x|) hL hε (physicalBoxScale_le_jetSum P B hx.1)
  refine ⟨⟨i, by omega⟩, hx, ?_, fun j => hsmall j.val j.isLt⟩
  exact (mul_lt_mul_of_pos_right (half_lt_self (hpositive i hi)) hL).trans_le hlarge

/-- The original coordinates and scalar are retained on every member
of this finite open selector cover. Source: 09-subdivision.tex:355–419. -/
def preparedBoxJetSelectorSubdivision_reg (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    {C : Set (Space (a + 1))} (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C (boxScalePreparationData P B)) {ε : ℕ → ℝ}
    (hpositive : ∀ j ≤ B.order, 0 < ε j)
    (hε : ∑ j ∈ Finset.range (B.order + 1), ε j < 1) :
    ScalarPieceSubdivision (clockCellRestriction P C hC hopen) where
  count := B.order + 1
  piece i := preparedBoxJetSelectorPiece_reg P B hC hopen Q ε i.val
  subset _ _ hx := hx.1
  dense p z hz := by
    obtain ⟨i, hi⟩ := preparedBoxJetSelectorRegions_cover_reg P B hpositive hε hz
    exact mem_iUnion.mpr ⟨i, subset_closure hi⟩

#print axioms preparedBoxJetSelectorRegion_definable_reg
#print axioms preparedBoxJetSelectorRegion_fiber_open_reg
#print axioms preparedBoxJetSelectorRegions_cover_reg
#print axioms preparedBoxJetSelectorSubdivision_reg

end Hilbert16.ScalarSubdivision
