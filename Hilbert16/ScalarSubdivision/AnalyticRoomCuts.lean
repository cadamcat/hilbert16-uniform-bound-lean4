import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.ScalarSubdivision.StateIndependentFactor
/-! # Open definable physical cuts for fixed complex argument rooms -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

/-- A fixed complex ball on real argument tuples is semialgebraic, even
when the ambient analytic field domain is not definable.
Source: 09-subdivision.tex:69–76,233–269. -/
theorem globallySubanalytic_complexBall {n : ℕ} (center : ComplexSpace n)
    {radius : ℝ} (hradius : 0 < radius) :
    GloballySubanalytic {y : Space n | complexify y ∈ Metric.ball center radius} := by
  let S (j : Fin n) : Set (Space n) := {y |
    0 < MvPolynomial.eval y (MvPolynomial.C (radius ^ 2) -
      ((MvPolynomial.X j - MvPolynomial.C (center j).re) ^ 2 +
        MvPolynomial.C ((center j).im ^ 2)))}
  have hS (j : Fin n) : GloballySubanalytic (S j) := GloballySubanalytic.polynomial _
  convert globallySubanalytic_forall_fin S hS using 1
  ext y
  simp only [mem_setOf_eq, Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hradius,
    S, map_sub, map_add, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.sub_apply]
  apply forall_congr'
  intro j
  have hsq : ‖complexify y j - center j‖ ^ 2 =
      (y j - (center j).re) ^ 2 + (center j).im ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      complexify, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hn := norm_nonneg (complexify y j - center j)
  constructor <;> intro h <;> nlinarith

variable {d a n : ℕ} {A : PolynomialFieldFamily d a}

def argumentRoomRegion (P : ScalarIdentityPiece A) (arguments : Space (a + 2) → Space n)
    (center : ComplexSpace n) (radius : ℝ) : Set (Space (a + 2)) :=
  {x | x ∈ P.region ∧ complexify (arguments x) ∈ Metric.ball center radius}

theorem argumentRoomRegion_definable (P : ScalarIdentityPiece A)
    (arguments : Space (a + 2) → Space n)
    (harguments : ∀ k, GloballySubanalyticOn P.region (fun x => arguments x k))
    (center : ComplexSpace n) {radius : ℝ} (hradius : 0 < radius) :
    GloballySubanalytic (argumentRoomRegion P arguments center radius) :=
  globallySubanalytic_definable_preimage P.region_definable
    (fun k x => arguments x k) harguments (globallySubanalytic_complexBall center hradius)

theorem argumentRoomRegion_fiber_open (P : ScalarIdentityPiece A)
    (arguments : Space (a + 2) → Space n)
    (harguments : ∀ p, ContinuousOn (fun z : Plane => arguments (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region})
    (center : ComplexSpace n) (radius : ℝ) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈
      argumentRoomRegion P arguments center radius} := by
  exact ((complexify_continuous n).comp_continuousOn (harguments p)).isOpen_inter_preimage
    (P.region_fiber_open p) Metric.isOpen_ball

def argumentRoomPiece (P : ScalarIdentityPiece A) (arguments : Space (a + 2) → Space n)
    (hdef : ∀ k, GloballySubanalyticOn P.region (fun x => arguments x k))
    (hcont : ∀ p, ContinuousOn (fun z : Plane => arguments (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region})
    (center : ComplexSpace n) (radius : ℝ) (hradius : 0 < radius) : ScalarIdentityPiece A :=
  restrictScalarPiece P (argumentRoomRegion P arguments center radius) (fun _ hx => hx.1)
    (argumentRoomRegion_fiber_open P arguments hcont center radius)
    (argumentRoomRegion_definable P arguments hdef center hradius)

theorem argumentRoomSubdivision (P : ScalarIdentityPiece A)
    (arguments : Space (a + 2) → Space n)
    (hdef : ∀ k, GloballySubanalyticOn P.region (fun x => arguments x k))
    (hcont : ∀ p, ContinuousOn (fun z : Plane => arguments (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region})
    {q : ℕ} (center : Fin q → ComplexSpace n) (radius : Fin q → ℝ)
    (hradius : ∀ k, 0 < radius k)
    (hcover : ∀ x ∈ P.region, ∃ k, complexify (arguments x) ∈ Metric.ball (center k) (radius k)) :
    ∃ D : ScalarPieceSubdivision P,
      ∀ k, ∃ l : Fin q,
        D.piece k = argumentRoomPiece P arguments hdef hcont (center l) (radius l) (hradius l) := by
  refine ⟨{
    count := q
    piece := fun k => argumentRoomPiece P arguments hdef hcont (center k) (radius k) (hradius k)
    subset := fun _ _ hx => hx.1
    dense := ?_ }, fun k => ⟨k, rfl⟩⟩
  intro p z hz
  obtain ⟨k, hk⟩ := hcover (Fin.append p (planeCoordinates z)) hz
  exact mem_iUnion.mpr ⟨k, subset_closure ⟨hz, hk⟩⟩

theorem stateIndependentFactor_room_iff {a n r : ℕ} (E : BoundedAnalyticField (n + r))
    (ordinary : Space a → Space n) (center : ComplexSpace (n + r))
    (radius : ℝ) (hradius : 0 < radius)
    (hroom : Metric.ball center (2 * radius) ⊆ E.domain) (p : Space a) (X : Space r) :
    complexify ((stateIndependentFactor E ordinary center radius hradius hroom).arguments p X 0) ∈
      Metric.ball (stateIndependentFactor E ordinary center radius hradius hroom).center radius ↔
        complexify (Fin.append (ordinary p) X) ∈ Metric.ball center radius := by
  change complexify (Fin.append (Fin.append (ordinary p) X) (fun _ : Fin 1 => (0 : ℝ))) ∈
    Metric.ball (Fin.append center (0 : ComplexSpace 1)) radius ↔ _
  simp only [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hradius]
  constructor
  · intro h k
    simpa only [Pi.sub_apply, complexify, Fin.append_left] using h (Fin.castAdd 1 k)
  · intro h k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simpa only [Pi.sub_apply, complexify, Fin.append_left] using h k
    · simpa only [Pi.sub_apply, complexify, Fin.append_right, Pi.zero_apply,
        Complex.ofReal_zero, sub_self, norm_zero] using hradius

#print axioms globallySubanalytic_complexBall
#print axioms argumentRoomRegion_definable
#print axioms argumentRoomRegion_fiber_open
#print axioms argumentRoomSubdivision
#print axioms stateIndependentFactor_room_iff

end Hilbert16.ScalarSubdivision
