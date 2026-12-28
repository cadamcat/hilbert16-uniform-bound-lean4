import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.CompactNozeroTerminalCut
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.RationalCoefficientFields
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.TerminalStateProfiles
import Hilbert16.ScalarSubdivision.TimeProfileSmallCuts
/-! # Terminal nozero cuts from analytic rational coefficient data -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

/-- An actual analytic rational coefficient representation with nonzero
numerator on a compact regular baseline gives a finite physical terminal
subdivision on an actual open definable profile cut. The field, margin
and rooms precede the cut.
Source: 09-subdivision.tex:384–401,433–450. -/
theorem exists_rationalNozeroTerminalCut_reg {d a n : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (X : ScalarProfiles a) (hpure : ∀ j, X.statePower j = 0)
    (M q : ℕ) {U : Set (ComplexSpace (n + X.count + 1))} (hU : IsOpen U)
    (f : ComplexSpace (n + X.count + 1) → ComplexSpace ((M + 1) + (q + 1) + 1))
    (hf : AnalyticOnNhd ℂ f U)
    (realMap : Space (n + X.count + 1) → Space ((M + 1) + (q + 1) + 1))
    (hreal : ∀ x, complexify x ∈ U → f (complexify x) = complexify (realMap x))
    {K : Set (Space n × ℝ)} (hK : IsCompact K)
    (hKU : ∀ v ∈ K, complexify (stateProfileArguments v.1 (0 : Space X.count) v.2) ∈ U)
    (hden : ∀ v ∈ K, rationalStateDenominator M q
      (f (complexify (stateProfileArguments v.1 (0 : Space X.count) v.2))) ≠ 0)
    (hnum : ∀ v ∈ K, rationalStateNumerator M q
      (f (complexify (stateProfileArguments v.1 (0 : Space X.count) v.2))) ≠ 0)
    (ordinary : Space a → Space n)
    (hordinary : ∀ k, GloballySubanalyticOn P.region (fun x => ordinary (fun j => x (Fin.castAdd 2 j)) k))
    (hcoefficient : ∀ k, GloballySubanalyticOn P.region (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))))
    (hbaseline : ∀ x ∈ P.region,
      (ordinary (fun j => x (Fin.castAdd 2 j)), (P.coordinate x).2) ∈ K)
    (amplitude : Space a → ℝ) (hamp : ∀ x ∈ P.region, 0 < amplitude (fun j => x (Fin.castAdd 2 j)))
    (power : ℚ)
    (hidentity : ∀ x ∈ P.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      P.scalar p (P.coordinate x) = amplitude p * Real.rpow (P.coordinate x).1 (power : ℝ) *
        (rationalStateFunction M q (f (complexify (terminalStateArguments P ordinary X x)))).re)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ, δ ≤ ε ∧
      ∃ D : ScalarPieceSubdivision (timeProfileSmallPiece P X hcoefficient δ hδ),
        ∀ j, RegBox (D.piece j) ε := by
  let J : Space n × ℝ → Space (n + X.count + 1) :=
    fun v => stateProfileArguments v.1 (0 : Space X.count) v.2
  have hJK : IsCompact (J '' K) := hK.image (zeroStateProfileArguments_continuous n X.count)
  obtain ⟨E, hE, _hEU, hKE, _hvalue⟩ := exists_rationalCoefficientField M q hU f hf realMap hreal hJK
    (by rintro _ ⟨v, hv, rfl⟩; exact hKU v hv)
    (by rintro _ ⟨v, hv, rfl⟩; exact hden v hv)
  have hKD (v : Space n × ℝ) (hv : v ∈ K) : complexify (J v) ∈ E.domain :=
    hKE _ ⟨v, hv, rfl⟩
  have hnonzero (v : Space n × ℝ) (hv : v ∈ K) : stateFieldValue E v.1 0 v.2 ≠ 0 := by
    intro hz
    have hne : E.value (complexify (J v)) ≠ 0 := by
      rw [hE]
      exact div_ne_zero (hnum v hv) (hden v hv)
    apply hne
    apply Complex.ext
    · exact hz
    · exact E.real_values _ (hKD v hv)
  apply exists_compactNozeroTerminalCut_reg P X hpure E hK hKD hnonzero ordinary
    hordinary hcoefficient hbaseline amplitude hamp power _ hε
  intro x hx
  change P.scalar _ (P.coordinate x) = _ * _ * (E.value (complexify (terminalStateArguments P ordinary X x))).re
  rw [hE]
  exact hidentity x hx

#print axioms exists_rationalNozeroTerminalCut_reg

end Hilbert16.ScalarSubdivision
