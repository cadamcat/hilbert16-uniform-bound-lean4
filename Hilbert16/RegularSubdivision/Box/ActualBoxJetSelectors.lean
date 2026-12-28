import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.GlobalBoxJetSelectors
import Hilbert16.RegularSubdivision.Box.PreparedBoxJetSelectors
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.PhysicalScalarJets
import Hilbert16.ScalarSubdivision.PreparedBoxScaleRegularity
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.UniformBoxRestriction
/-! # Exact actual jet margins on generic open box selectors -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic PreparedFamily)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The selector bounds are the actual extension-jet bounds with the
definable replacement scale, so the nearby-root thresholds apply with
no rational-scale comparison. Source: 09-subdivision.tex:355–419. -/
theorem preparedBoxJetSelectorPiece_margins_reg (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    {C : Set (Space (a + 1))} (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C (boxScalePreparationData P B)) (ε : ℕ → ℝ) (i : ℕ)
    {x : Space (a + 2)} (hx : x ∈ (preparedBoxJetSelectorPiece_reg P B hC hopen Q ε i).region) :
    ε i / 2 * (definablyScaledBox P B).scale
        (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 ≤
      ‖iteratedDeriv i (B.extension (fun j => x (Fin.castAdd 2 j))
        (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖ ∧
    ∀ j : Fin i,
      ‖iteratedDeriv j.val (B.extension (fun k => x (Fin.castAdd 2 k))
        (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖ <
        ε j.val * (definablyScaledBox P B).scale
          (fun k => x (Fin.castAdd 2 k)) (P.coordinate x).1 := by
  constructor
  · rw [← physicalScalarJet_abs_eq_norm P B hx.1.1 i]
    exact hx.2.1.le
  · intro j
    rw [← physicalScalarJet_abs_eq_norm P B hx.1.1 j.val]
    exact hx.2.2 j

/-- Generic selectors preserve the same actual box extension, order,
larger disk and scalar coordinates. Source: 09-subdivision.tex:355–419. -/
def preparedBoxJetSelectorBox_reg (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    {C : Set (Space (a + 1))} (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C (boxScalePreparationData P B)) (ε : ℕ → ℝ) (i : ℕ) :
    UniformBoxForm (preparedBoxJetSelectorPiece_reg P B hC hopen Q ε i) :=
  UniformBoxForm.restrictTo (definablyScaledBox P B) (fun _ hx => hx.1.1) rfl rfl

theorem preparedBoxJetSelectorBox_order_reg (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    {C : Set (Space (a + 1))} (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C (boxScalePreparationData P B)) (ε : ℕ → ℝ) (i : ℕ) :
    (preparedBoxJetSelectorBox_reg P B hC hopen Q ε i).order = B.order := rfl

#print axioms preparedBoxJetSelectorPiece_margins_reg
#print axioms preparedBoxJetSelectorBox_reg
#print axioms preparedBoxJetSelectorBox_order_reg

end Hilbert16.ScalarSubdivision
