import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinableComposition
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ActualScalarDefinability
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ProfileRegularity
import Hilbert16.TerminalModels.BoxDataChoice
import Hilbert16.TerminalModels.ContactChartPieces
import Hilbert16.TerminalModels.RootHolomorphicCenter
/-! # Definability of the factor arguments and values of a terminal box

With globally subanalytic ordinary inputs and profile coefficients, the
factor arguments at the realized profiles and state, the factor value there,
and the real slice of a holomorphic function of the ordinary and profile
arguments are globally subanalytic on the piece.
Source: 09-subdivision.tex:50–67.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The realized ordinary and profile arguments, as one tuple. -/
def boxBaseArgs {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (x : Space (a + 2)) : Space (N.factor.ordinaryCount + N.profiles.count) :=
  Fin.append (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)))
    (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)

/-- The realized base arguments are globally subanalytic on the piece
(profiles are coefficient times a rational power of the positive clock:
`scalarParameterFunction_definable`, `globallySubanalyticOn_rpow_rat`,
`globallySubanalyticOn_mul`). -/
theorem boxBaseArgs_definable {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (hord : ∀ k, GloballySubanalyticOn univ (fun p => N.factor.ordinary p k))
    (hcoef : ∀ j, GloballySubanalyticOn univ (fun p => N.profiles.coefficient j p))
    (k : Fin (N.factor.ordinaryCount + N.profiles.count)) :
    GloballySubanalyticOn P.region (fun x => boxBaseArgs N x k) := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [boxBaseArgs, Fin.append_left]
    exact scalarParameterFunction_definable P (hord i) (fun x _ => Set.mem_univ _)
  · have ht : GloballySubanalyticOn P.region (fun x => (P.coordinate x).1) := by
      simpa using P.coordinate_definable 0
    have htpos : ∀ x ∈ P.region, 0 ≤ (P.coordinate x).1 :=
      fun x hx => (P.positive_clock x hx).le
    have h1 := scalarParameterFunction_definable P (hcoef j) (fun x _ => Set.mem_univ _)
    have h2 := globallySubanalyticOn_rpow_rat ht htpos (N.profiles.clockPower j)
    have hprod := globallySubanalyticOn_mul h1 h2
    refine globallySubanalyticOn_eqOn hprod ?_
    intro x _
    simp only [boxBaseArgs, Fin.append_right, ScalarProfiles.value, Real.rpow_eq_pow,
      Real.one_rpow, mul_one]

/-- The realized factor value is globally subanalytic on the piece
(`realValue_definable_on_ball` on the room ball, composed with the
arguments, which lie in that ball by `N.room`). -/
theorem boxFactorValue_definable {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (hord : ∀ k, GloballySubanalyticOn univ (fun p => N.factor.ordinary p k))
    (hcoef : ∀ j, GloballySubanalyticOn univ (fun p => N.profiles.coefficient j p)) :
    GloballySubanalyticOn P.region (fun x => N.factor.value (fun i => x (Fin.castAdd 2 i))
      (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)
      (P.coordinate x).2) := by
  have hg := realValue_definable_on_ball N.factor.field N.factor.center
    N.factor.radius_positive N.factor.larger_room
  have hτ : GloballySubanalyticOn P.region (fun x => (P.coordinate x).1) := by
    simpa using P.coordinate_definable 0
  have hz : GloballySubanalyticOn P.region (fun x => (P.coordinate x).2) := by
    simpa using P.coordinate_definable 1
  have hτpos : ∀ x ∈ P.region, 0 ≤ (P.coordinate x).1 := fun x hx => (P.positive_clock x hx).le
  let F : Space (a + 2) → Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
    fun x => N.factor.arguments (fun i => x (Fin.castAdd 2 i))
      (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)
      (P.coordinate x).2
  have hF (i : Fin (N.factor.ordinaryCount + N.profiles.count + 1)) :
      GloballySubanalyticOn P.region (fun x => F x i) := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simpa only [F, ScalarFactor.arguments, Fin.append_left] using
          scalarParameterFunction_definable P (hord i) (fun x _ => mem_univ _)
      · simpa only [F, ScalarFactor.arguments, Fin.append_left, Fin.append_right,
          ScalarProfiles.value, Real.rpow_eq_pow, Real.one_rpow, mul_one] using
          globallySubanalyticOn_mul
            (scalarParameterFunction_definable P (hcoef j) (fun x _ => mem_univ _))
            (globallySubanalyticOn_rpow_rat hτ hτpos (N.profiles.clockPower j))
    · simpa only [F, ScalarFactor.arguments, Fin.append_right] using hz
  have hFD : MapsTo F P.region {y | complexify y ∈ Metric.ball N.factor.center N.factor.radius} :=
    fun x hx => N.room x hx
  exact hg.comp P.region_definable F hF hFD

private theorem boxFactorArgs_fiber_continuousAt {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) (z : Plane)
    (hz : Fin.append p (planeCoordinates z) ∈ P.region) :
    ContinuousAt (fun w : Plane =>
      N.factor.arguments p
        (N.profiles.value p (P.coordinate (Fin.append p (planeCoordinates w))).1 1)
        (P.coordinate (Fin.append p (planeCoordinates w))).2) z := by
  apply continuousAt_pi.mpr
  intro k
  have hc : ContinuousAt (fun w : Plane =>
      P.coordinate (Fin.append p (planeCoordinates w))) z :=
    (P.coordinate_analytic p z hz).continuousAt
  have ht : ContinuousAt (fun w : Plane =>
      (P.coordinate (Fin.append p (planeCoordinates w))).1) z := hc.fst
  have hu : ContinuousAt (fun w : Plane =>
      (P.coordinate (Fin.append p (planeCoordinates w))).2) z := hc.snd
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simpa only [ScalarFactor.arguments, Fin.append_left] using continuousAt_const
    · have htp := ht.rpow_const (p := (N.profiles.clockPower k : ℝ))
        (Or.inl (ne_of_gt (P.positive_clock _ hz)))
      simp only [ScalarFactor.arguments, Fin.append_left, Fin.append_right,
        ScalarProfiles.value, Real.rpow_eq_pow]
      apply ContinuousAt.mul
      · apply ContinuousAt.mul
        · exact continuousAt_const
        · exact htp
      · exact continuousAt_const
  · simpa only [ScalarFactor.arguments, Fin.append_right] using hu

/-- The realized factor value is continuous along each parameter fiber
(chart analytic, profiles continuous for positive clock, factor analytic on
its domain, which contains the arguments by `N.room`). -/
theorem boxFactorValue_fiber_continuousOn {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) :
    ContinuousOn (fun z : Plane =>
      N.factor.value p (N.profiles.value p (P.coordinate (Fin.append p (planeCoordinates z))).1 1)
        (P.coordinate (Fin.append p (planeCoordinates z))).2)
      {z | Fin.append p (planeCoordinates z) ∈ P.region} := by
  intro z hz
  have hargs := boxFactorArgs_fiber_continuousAt N p z hz
  have hp : (fun j : Fin a => (Fin.append p (planeCoordinates z)) (Fin.castAdd 2 j)) = p := by
    funext j
    exact Fin.append_left p (planeCoordinates z) j
  have hroom := N.room (Fin.append p (planeCoordinates z)) hz
  rw [hp] at hroom
  have hsub : Metric.ball N.factor.center N.factor.radius ⊆ N.factor.field.domain := by
    refine Set.Subset.trans (Metric.ball_subset_ball ?_) N.factor.larger_room
    linarith [N.factor.radius_positive]
  have hdom : complexify (N.factor.arguments p
      (N.profiles.value p (P.coordinate (Fin.append p (planeCoordinates z))).1 1)
      (P.coordinate (Fin.append p (planeCoordinates z))).2) ∈ N.factor.field.domain :=
    hsub hroom
  have hval : ContinuousAt N.factor.field.realValue
      (N.factor.arguments p
        (N.profiles.value p (P.coordinate (Fin.append p (planeCoordinates z))).1 1)
        (P.coordinate (Fin.append p (planeCoordinates z))).2) :=
    (boundedField_realValue_analytic N.factor.field _ hdom).continuousAt
  exact (ContinuousAt.comp_of_eq hval hargs rfl).continuousWithinAt

/-- The realized base arguments are continuous along each parameter fiber. -/
theorem boxBaseArgs_fiber_continuousOn {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) :
    ContinuousOn (fun z : Plane => boxBaseArgs N (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region} := by
  intro z hz
  apply continuousWithinAt_pi.mpr
  intro k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simpa only [boxBaseArgs, Fin.append_left] using
      (continuousWithinAt_const : ContinuousWithinAt (fun _ : Plane => N.factor.ordinary p i) _ z)
  · have ht : ContinuousAt (fun w : Plane =>
        (P.coordinate (Fin.append p (planeCoordinates w))).1) z :=
      (P.coordinate_analytic p z hz).continuousAt.fst
    have htp := ht.rpow_const (p := (N.profiles.clockPower j : ℝ))
      (Or.inl (ne_of_gt (P.positive_clock _ hz)))
    simp only [boxBaseArgs, Fin.append_right, Fin.append_left, ScalarProfiles.value, Real.rpow_eq_pow]
    exact ((continuousAt_const.mul htp).mul continuousAt_const).continuousWithinAt

/-- The real slice of a holomorphic function of the base arguments is
globally subanalytic where the realized base arguments lie in its half ball
(`holomorphic_real_definable` composed with `boxBaseArgs_definable`). -/
theorem boxChart_definable {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (hord : ∀ k, GloballySubanalyticOn univ (fun p => N.factor.ordinary p k))
    (hcoef : ∀ j, GloballySubanalyticOn univ (fun p => N.profiles.coefficient j p))
    (R : ComplexSpace (N.factor.ordinaryCount + N.profiles.count) → ℂ)
    (γ : ComplexSpace (N.factor.ordinaryCount + N.profiles.count)) {r : ℝ} (hr : 0 < r)
    (hR : AnalyticOnNhd ℂ R (ball γ (2 * r))) :
    GloballySubanalyticOn {x | x ∈ P.region ∧ complexify (boxBaseArgs N x) ∈ ball γ r}
      (fun x => (R (complexify (boxBaseArgs N x))).re) := by
  let D : Set (Space (a + 2)) :=
    {x | x ∈ P.region ∧ complexify (boxBaseArgs N x) ∈ ball γ r}
  have hargs : ∀ k, GloballySubanalyticOn P.region (fun x => boxBaseArgs N x k) :=
    boxBaseArgs_definable N hord hcoef
  have hD : GloballySubanalytic D := by
    convert globallySubanalytic_complex_ball P.region_definable
      (fun k x => boxBaseArgs N x k) hargs γ hr using 1
    ext x
    simp only [D, mem_ofPred_eq, Metric.mem_ball]
    have hcomplex : complexify (boxBaseArgs N x) =
        (fun k => (boxBaseArgs N x k : ℂ)) := by
      funext k
      rfl
    rw [hcomplex]
  have hargsD : ∀ k, GloballySubanalyticOn D (fun x => boxBaseArgs N x k) := by
    intro k
    exact globallySubanalyticOn_mono (hargs k) hD (fun x hx => hx.1)
  have houter := holomorphic_real_definable R γ hr hR
  unfold GloballySubanalyticOn
  exact houter.comp hD (fun x => boxBaseArgs N x) hargsD (by
    intro x hx
    exact hx.2)

end Hilbert16.TerminalModels
