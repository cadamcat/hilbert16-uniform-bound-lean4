import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockContinuity
import Hilbert16.ScalarSubdivision.PreparedPureScales
import Hilbert16.ScalarSubdivision.PreparedSlopeData
import Hilbert16.ScalarSubdivision.PreparedSlopeSubdivision
import Hilbert16.ScalarSubdivision.PreparedStateScaling
import Hilbert16.ScalarSubdivision.RestrictedSubdivision
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.ScalarSubdivision.SlopeRegimeSubdivision
import Hilbert16.ScalarSubdivision.StateScaling
/-! # A common open scale and state domain for all inner slope regimes -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn PreparedFamily parameterBase)

variable {d a N : ℕ} {A : PolynomialFieldFamily d a}
  {V : Set (Space (a + 1))} {f : Fin N → Space (a + 1) → ℝ}

variable (P : ScalarIdentityPiece A) (hV : GloballySubanalytic V)
  (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
  (Q : PreparedFamily V f) (i : Fin N)
  (hne : ∀ p ∈ parameterBase V, Q.coefficient i p ≠ 0)

def preparedInnerCoreRegion (δ H : ℝ) : Set (Space (a + 2)) :=
  {x | x ∈ preparedClockRegion P V ∧
    0 < preparedScaleValue P Q i x ∧ preparedScaleValue P Q i x < δ ∧
    |((preparedStatePiece P hV hopen Q i hne).coordinate x).2| < H}

theorem preparedInnerCoreRegion_definable (δ H : ℝ) :
    GloballySubanalytic (preparedInnerCoreRegion P hV hopen Q i hne δ H) := by
  let R := preparedStatePiece P hV hopen Q i hne
  have hc (c : ℝ) : GloballySubanalyticOn R.region (fun _ => c) := by
    simpa using globallySubanalytic_polynomialGraphOn R.region_definable (MvPolynomial.C c)
  have hs : GloballySubanalyticOn R.region (preparedScaleValue P Q i) :=
    (preparedStateScalingDomain P hV hopen Q i hne).scale_definable
  have hu : GloballySubanalyticOn R.region (fun x => |(R.coordinate x).2|) :=
    globallySubanalyticOn_abs (by simpa using R.coordinate_definable 1)
  have h := ((globallySubanalytic_lt (hc 0) hs).inter
    (globallySubanalytic_lt hs (hc δ))).inter (globallySubanalytic_lt hu (hc H))
  convert h using 1
  ext x
  change (_ ∧ _ ∧ _ ∧ _) ↔ ((_ ∧ _) ∧ (_ ∧ _)) ∧ (_ ∧ _)
  tauto

theorem preparedInnerCoreRegion_fiber_open (δ H : ℝ) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈
      preparedInnerCoreRegion P hV hopen Q i hne δ H} := by
  let R := preparedStatePiece P hV hopen Q i hne
  have hc (c : ℝ) (p : Space a) : ContinuousOn (fun _ : Plane => c)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ R.region} := continuousOn_const
  have hs (p : Space a) : ContinuousOn
      (fun z : Plane => preparedScaleValue P Q i (Fin.append p (planeCoordinates z)))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ R.region} := by
    apply (preparedClockScale_continuous P hV hopen Q i p).congr
    intro z _
    simp only [preparedScaleValue, Fin.append_left]
  have hu (p : Space a) : ContinuousOn
      (fun z : Plane => |(R.coordinate (Fin.append p (planeCoordinates z))).2|)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ R.region} :=
    fun z hz => (R.coordinate_analytic p z hz).continuousAt.snd.abs.continuousWithinAt
  have h := ((scalarComparison_fiber_open R (fun _ => 0) (preparedScaleValue P Q i)
    (hc 0) hs p).inter (scalarComparison_fiber_open R (preparedScaleValue P Q i)
      (fun _ => δ) hs (hc δ) p)).inter
    (scalarComparison_fiber_open R (fun x => |(R.coordinate x).2|) (fun _ => H) hu (hc H) p)
  convert h using 1
  ext z
  change (_ ∧ _ ∧ _ ∧ _) ↔ ((_ ∧ _) ∧ (_ ∧ _)) ∧ (_ ∧ _)
  tauto

def preparedInnerCorePiece (δ H : ℝ) : ScalarIdentityPiece A :=
  restrictScalarPiece (preparedStatePiece P hV hopen Q i hne)
    (preparedInnerCoreRegion P hV hopen Q i hne δ H) (fun _ hx => hx.1)
    (preparedInnerCoreRegion_fiber_open P hV hopen Q i hne δ H)
    (preparedInnerCoreRegion_definable P hV hopen Q i hne δ H)

/-- Every inner point is retained by the finite physical slope cover,
up to its actual frontiers, with the common scale cutoff already fixed.
Source: 09-subdivision.tex:479–550. -/
theorem exists_preparedInnerCoreSubdivision (k : Fin N) (n : ℕ)
    (hf : GloballySubanalyticOn V (f k)) (hk : ∀ q ∈ V, f k q ≠ 0)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (δ H : ℝ) :
    ∃ D : ScalarPieceSubdivision (preparedInnerCorePiece P hV hopen Q i hne δ H),
      ∀ j, SlopeRegimeProperty (preparedStatePiece P hV hopen Q i hne)
        (preparedSlopeValue P Q i k n) α β (D.piece j) := by
  obtain ⟨D, hD⟩ := exists_preparedSlopeSubdivision P hV hopen Q i k n hne hf hk hα hαβ
  obtain ⟨E, hE⟩ := D.exists_restrict (preparedInnerCorePiece P hV hopen Q i hne δ H)
    (fun _ hx => hx.1)
  refine ⟨E, fun j => ?_⟩
  obtain ⟨l, hl⟩ := hE j
  rw [hl]
  obtain ⟨hc, hs, hcases⟩ := hD l
  refine ⟨hc, hs, ?_⟩
  rcases hcases with hsmall | hlarge | hbounded
  · exact Or.inl (fun x hx => hsmall x hx.2)
  · exact Or.inr (Or.inl (fun x hx => hlarge x hx.2))
  · exact Or.inr (Or.inr (fun x hx => hbounded x hx.2))

#print axioms preparedInnerCoreRegion_definable
#print axioms preparedInnerCoreRegion_fiber_open
#print axioms preparedInnerCorePiece
#print axioms exists_preparedInnerCoreSubdivision

end Hilbert16.ScalarSubdivision
