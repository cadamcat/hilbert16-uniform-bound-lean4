import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.Covers.Regular2
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ResonantRedo.LinearAnnulusChoice
import Hilbert16.ResonantRedo.RegularRedo
import Hilbert16.ResonantRedo.SwapChart
import Hilbert16.ResonantRedo.SwapFactor
import Hilbert16.ScalarSubdivision.AnalyticRoomCuts
import Hilbert16.ScalarSubdivision.AnnulusRoomSubdivision
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.StateIndependentFactor
/-! # A linear annulus of large amplitude with clock and state exchanged

On a linear zero-time annulus `E = A₀ u F(X)` the state is a new clock and the
old clock a new state. The new scalar is `(1 / A₀) τ / F(X)`: a linear
zero-time annulus of amplitude `1 / A₀`, with the time and state exponents of
every generator exchanged, and factor `1 / F` on finitely many rooms. Its
correction and its logarithmic derivative in the new state are controlled by
those of `F`, so the new annulus lives at four times the old tolerance.
Source: 09-subdivision.tex:233–261,597–650.
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Set Metric Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a n q : ℕ} {A : PolynomialFieldFamily d a}

/-- A finite family of normalized factors covering the actual argument tuple
gives a finite physical annulus subdivision; each child keeps the chart, the
profiles, the amplitude, the powers and the ordinary data.
Source: 09-subdivision.tex:233–269. -/
theorem exists_annulusRoom_subdivision_exact (P : ScalarIdentityPiece A) (ε : ℝ)
    (ordinary : Space a → Space n) (X : ScalarProfiles a)
    (hstate : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hordinary : ∀ k, GloballySubanalyticOn P.region
      (fun x => ordinary (fun i => x (Fin.castAdd 2 i)) k))
    (hcoeff : ∀ k, GloballySubanalyticOn P.region
      (fun x => X.coefficient k (fun i => x (Fin.castAdd 2 i))))
    (factors : Fin q → ScalarFactor a X.count)
    (hfactor : ∀ k, ∃ B : BoundedAnalyticField (n + X.count), ∃ center, ∃ radius : ℝ,
      ∃ hradius : 0 < radius, ∃ hroom : Metric.ball center (2 * radius) ⊆ B.domain,
        factors k = stateIndependentFactor B ordinary center radius hradius hroom)
    (amplitude : Space a → ℝ) (clockPower : ℚ) (statePower : ℤ)
    (hamplitude : ∀ x ∈ P.region, amplitude (fun i => x (Fin.castAdd 2 i)) ≠ 0)
    (hnormalized : ∀ k p, (factors k).value p 0 0 = 1)
    (hprofile : ∀ k p Y z, (factors k).value p Y z = (factors k).value p Y 0)
    (hidentity : ∀ k x, x ∈ P.region →
      let p := fun i => x (Fin.castAdd 2 i)
      let τ := (P.coordinate x).1
      let z := (P.coordinate x).2
      P.scalar p (τ, z) = amplitude p * Real.rpow τ (clockPower : ℝ) *
        z ^ statePower * (factors k).value p (X.value p τ z) 0)
    (hsmall : ∀ x ∈ P.region,
      let p := fun i => x (Fin.castAdd 2 i)
      let Y := X.value p (P.coordinate x).1 (P.coordinate x).2
      (∀ j, |Y j| < ε) ∧
        (∃ k, complexify ((factors k).arguments p Y 0) ∈
          Metric.ball (factors k).center (factors k).radius) ∧
        ∀ k, |(factors k).value p Y 0 - 1| +
          |∑ j, (X.statePower j : ℝ) * Y j *
            fderiv ℝ (fun Z => (factors k).value p Z 0) Y (Pi.single j 1)| < ε) :
    ∃ D : ScalarPieceSubdivision P, ∀ k, (D.piece k).coordinate = P.coordinate ∧
      ∃ N : AnnulusForm (D.piece k) ε,
      N.amplitude = amplitude ∧ N.clockPower = clockPower ∧ N.statePower = statePower ∧
      (∀ L : Set (ℚ × ℚ), (∀ j, (X.clockPower j, X.statePower j) ∈ L) →
        ∀ j, (N.profiles.clockPower j, N.profiles.statePower j) ∈ L) ∧
      (∀ i, GloballySubanalyticOn (D.piece k).region
        (fun x => N.factor.ordinary (fun j => x (Fin.castAdd 2 j)) i)) ∧
      (∀ j, GloballySubanalyticOn (D.piece k).region
        (fun x => N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i)))) := by
  obtain ⟨D, hD⟩ := finite_factorRoom_subdivision P ordinary X hstate hordinary hcoeff factors
    hfactor (fun x hx => (hsmall x hx).2.1)
  refine ⟨D, fun k => ?_⟩
  obtain ⟨l, hc, hs, hr⟩ := hD k
  obtain ⟨B, center, radius, hradius, hroom, hl⟩ := hfactor l
  refine ⟨hc, {
    profiles := X
    factor := factors l
    amplitude := amplitude
    clockPower := clockPower
    statePower := statePower
    amplitude_nonzero := fun x hx => hamplitude x (D.subset k hx)
    positive_state := ?_
    normalized := hnormalized l
    profile_only := hprofile l
    bounds := ?_
    identity := ?_ }, rfl, rfl, rfl, fun L hL j => hL j, ?_, ?_⟩
  · intro x hx
    simpa only [hc] using hstate x (D.subset k hx)
  · intro x hx
    simpa only [hc] using
      And.intro (hsmall x (D.subset k hx)).1 (And.intro (hr x hx) ((hsmall x (D.subset k hx)).2.2 l))
  · intro x hx
    simpa only [hc, hs] using hidentity l x (D.subset k hx)
  · change ∀ i : Fin (factors l).ordinaryCount, GloballySubanalyticOn (D.piece k).region
      (fun x => (factors l).ordinary (fun j => x (Fin.castAdd 2 j)) i)
    rw [hl]
    intro i
    exact globallySubanalyticOn_mono (hordinary i) (D.piece k).region_definable
      (D.subset k)
  · intro j
    exact globallySubanalyticOn_mono (hcoeff j) (D.piece k).region_definable
      (D.subset k)

/-- The reciprocal of a function near one keeps a small correction and a small
weighted logarithmic derivative. -/
theorem inv_log_bound {r : ℕ} {G Fz : Space r → ℝ} {Y : Space r} {L : Space r →L[ℝ] ℝ}
    {s : Fin r → ℝ} {ε : ℝ} (hε16 : ε ≤ 1 / 16)
    (hG : G =ᶠ[𝓝 Y] fun Z => (Fz Z)⁻¹) (hFz : HasFDerivAt Fz L Y) (h1 : |Fz Y - 1| < ε)
    (hsum : |∑ j, s j * Y j * L (Pi.single j 1)| < ε) :
    |G Y - 1| + |∑ j, s j * Y j * fderiv ℝ G Y (Pi.single j 1)| < 4 * ε := by
  have hF : 15 / 16 ≤ Fz Y := by
    have := (abs_lt.mp h1).1
    linarith
  have hF0 : Fz Y ≠ 0 := by linarith
  have hGY : G Y = (Fz Y)⁻¹ := hG.eq_of_nhds
  have hder : HasFDerivAt (fun Z => (Fz Z)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(Fz Y ^ 2)⁻¹)).comp L) Y :=
    (hasFDerivAt_inv hF0).comp Y hFz
  have hfd : fderiv ℝ G Y = (ContinuousLinearMap.toSpanSingleton ℝ (-(Fz Y ^ 2)⁻¹)).comp L :=
    hG.fderiv_eq.trans hder.fderiv
  have hterm : ∀ j, fderiv ℝ G Y (Pi.single j 1) = L (Pi.single j 1) * (-(Fz Y ^ 2)⁻¹) := by
    intro j
    rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul]
  have hsum' : ∑ j, s j * Y j * fderiv ℝ G Y (Pi.single j 1) =
      -(Fz Y ^ 2)⁻¹ * ∑ j, s j * Y j * L (Pi.single j 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hterm j]
    ring
  have hsq : 1 / 2 ≤ Fz Y ^ 2 := by nlinarith
  have hinv2 : (Fz Y ^ 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by positivity) two_pos]
    linarith
  have hA : |(Fz Y)⁻¹ - 1| ≤ 2 * ε := by
    have heq : (Fz Y)⁻¹ - 1 = (1 - Fz Y) / Fz Y := by field_simp
    rw [heq, abs_div, abs_sub_comm, abs_of_pos (by linarith : 0 < Fz Y)]
    rw [div_le_iff₀ (by linarith : 0 < Fz Y)]
    nlinarith [abs_nonneg (Fz Y - 1)]
  have hB : |∑ j, s j * Y j * fderiv ℝ G Y (Pi.single j 1)| < 2 * ε := by
    rw [hsum', abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (Fz Y ^ 2)⁻¹)]
    have hn := abs_nonneg (∑ j, s j * Y j * L (Pi.single j 1))
    calc (Fz Y ^ 2)⁻¹ * |∑ j, s j * Y j * L (Pi.single j 1)|
        ≤ 2 * |∑ j, s j * Y j * L (Pi.single j 1)| := mul_le_mul_of_nonneg_right hinv2 hn
      _ < 2 * ε := by linarith
  rw [hGY]
  linarith

private theorem complexify_real_analytic' (n : ℕ) (x : Space n) :
    AnalyticAt ℝ (@complexify n) x := by
  apply AnalyticAt.pi
  intro k
  exact (Complex.ofRealCLM.analyticAt _).comp
    ((ContinuousLinearMap.proj (R := ℝ) k).analyticAt x)

/-- The factor of an annulus is differentiable in the profiles at an argument
in its analytic room. -/
theorem annulusFactor_hasFDerivAt' {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : AnnulusForm P ε) (p : Space a) {X : Space N.profiles.count}
    (hmem : complexify (N.factor.arguments p X 0) ∈ N.factor.field.domain) :
    HasFDerivAt (fun Y => N.factor.value p Y 0)
      (fderiv ℝ (fun Y => N.factor.value p Y 0) X) X := by
  have hreal : DifferentiableAt ℝ N.factor.field.realValue (N.factor.arguments p X 0) :=
    ((Complex.reCLM.analyticAt _).comp ((N.factor.field.analytic _ hmem).restrictScalars.comp
      (complexify_real_analytic' _ _))).differentiableAt
  have harg : DifferentiableAt ℝ (fun Z => N.factor.arguments p Z 0) X := by
    rw [differentiableAt_pi]
    intro k
    refine Fin.addCases (fun k1 => ?_) (fun k2 => ?_) k
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) k1
      · simp only [ScalarFactor.arguments, Fin.append_left]
        exact differentiableAt_const _
      · simp only [ScalarFactor.arguments, Fin.append_left, Fin.append_right]
        change DifferentiableAt ℝ (fun Z : Space N.profiles.count => Z j) X
        exact (ContinuousLinearMap.proj (φ := fun _ : Fin N.profiles.count => ℝ) j).differentiableAt
    · simp only [ScalarFactor.arguments, Fin.append_right]
      exact differentiableAt_const _
  have hcomp : DifferentiableAt ℝ (fun Y => N.factor.value p Y 0) X := by
    have hraw := DifferentiableAt.fun_comp'
      (f := fun Z => N.factor.arguments p Z 0)
      (g := N.factor.field.realValue) (x := X) hreal harg
    simpa only [ScalarFactor.value] using hraw
  exact hcomp.hasFDerivAt

/-- The profiles with time and state exponents exchanged. -/
def swapProfiles (X : ScalarProfiles a) : ScalarProfiles a where
  count := X.count
  coefficient := X.coefficient
  clockPower := X.statePower
  statePower := X.clockPower
  nonconstant j := (X.nonconstant j).symm

theorem swapProfiles_value (X : ScalarProfiles a) (p : Space a) (τ z : ℝ) :
    (swapProfiles X).value p z τ = X.value p τ z := by
  funext j
  simp only [ScalarProfiles.value, swapProfiles]
  ring

/-- Exchanging clock and state on a linear zero-time annulus of large
amplitude: the new chart is `(u, τ)`, the new scalar is `u'/(A₀ F)`, a linear
zero-time annulus of amplitude `1 / A₀` whose generators have the exchanged
exponents, and the factor `1 / F` keeps its smallness at four times the
tolerance. Source: 09-subdivision.tex:233–254,597–650. -/
theorem linearAnnulus_swap {Q : ScalarIdentityPiece A} {ε K : ℝ} (hε : 0 < ε)
    (hε16 : ε ≤ 1 / 16) (N : AnnulusForm Q ε) (hs : N.statePower = 1) (ht : N.clockPower = 0)
    (ho : ∀ k, GloballySubanalyticOn Q.region
      (fun x => N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) k))
    (hc : ∀ j, GloballySubanalyticOn Q.region
      (fun x => N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i))))
    (hclock : ∀ x ∈ Q.region,
      let p := fun i : Fin a => x (Fin.castAdd 2 i)
      let X := N.profiles.value p (Q.coordinate x).1 (Q.coordinate x).2
      |∑ j, (N.profiles.clockPower j : ℝ) * X j *
        fderiv ℝ (fun Y => N.factor.value p Y 0) X (Pi.single j 1)| < ε)
    (hK : 0 < K) (hbig : ∀ x ∈ Q.region, K ≤ |N.amplitude (fun i => x (Fin.castAdd 2 i))|)
    (hQat : Q.HasLiteralChartAtlas) :
    ∃ D : ScalarPieceSubdivision Q, ∀ l, (D.piece l).HasLiteralChartAtlas ∧
      ∃ N' : AnnulusForm (D.piece l) (4 * ε), N'.Regular ∧
      N'.statePower = 1 ∧ N'.clockPower = 0 ∧
      (∀ j, ∃ i, N'.profiles.clockPower j = N.profiles.statePower i ∧
        N'.profiles.statePower j = N.profiles.clockPower i) ∧
      ∀ x ∈ (D.piece l).region, |N'.amplitude (fun i => x (Fin.castAdd 2 i))| ≤ 1 / K := by
  classical
  -- the factor and the scalar on the piece
  have hF : ∀ x ∈ Q.region,
      |N.factor.value (fun i => x (Fin.castAdd 2 i))
        (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1
          (Q.coordinate x).2) 0 - 1| < ε := by
    intro x hx
    have h := (N.bounds x hx).2.2
    exact lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) h
  have hid : ∀ x ∈ Q.region,
      Q.scalar (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x) =
        N.amplitude (fun i => x (Fin.castAdd 2 i)) * (Q.coordinate x).2 *
          N.factor.value (fun i => x (Fin.castAdd 2 i))
            (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1
              (Q.coordinate x).2) 0 := by
    intro x hx
    have h := N.identity x hx
    simp only [ht, hs, Rat.cast_zero, zpow_one, Real.rpow_eq_pow, Real.rpow_zero, mul_one,
      Prod.mk.eta] at h
    exact h
  have hE : ∀ x ∈ Q.region, Q.scalar (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x) ≠ 0 := by
    intro x hx
    rw [hid x hx]
    have hF0 : N.factor.value (fun i => x (Fin.castAdd 2 i))
        (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1
          (Q.coordinate x).2) 0 ≠ 0 := by
      have := (abs_lt.mp (hF x hx)).1
      intro h0
      rw [h0] at this
      linarith
    exact mul_ne_zero (mul_ne_zero (N.amplitude_nonzero x hx) (N.positive_state x hx).ne') hF0
  let Qs := swapPiece Q N.positive_state hE
  let X' := swapProfiles N.profiles
  -- the finite rooms of the reciprocal factor
  let S : Set (Space (N.factor.ordinaryCount + N.profiles.count)) :=
    {y | ∃ x ∈ Q.region, y = Fin.append (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)))
      (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 (Q.coordinate x).2)}
  have hS : ∀ y ∈ S, complexify (Fin.append y (0 : Space 1)) ∈
      ball N.factor.center N.factor.radius ∧
      |N.factor.field.realValue (Fin.append y (0 : Space 1)) - 1| ≤ ε := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(N.bounds x hx).2.1, (hF x hx).le⟩
  obtain ⟨q, center, ρ, hρ, hballs, hcover⟩ :=
    exists_invSlice_cover N.factor.field N.factor.larger_room (by linarith) S hS
  have hmemD : ∀ x ∈ Q.region, complexify (Fin.append (N.factor.ordinary
      (fun i => x (Fin.castAdd 2 i))) (N.profiles.value (fun i => x (Fin.castAdd 2 i))
        (Q.coordinate x).1 (Q.coordinate x).2)) ∈ invSliceDomain N.factor.field := by
    intro x hx
    obtain ⟨k, hk⟩ := hcover _ ⟨x, hx, rfl⟩
    exact hballs k (ball_subset_ball (by linarith) hk)
  let factors : Fin q → ScalarFactor a N.profiles.count := fun l =>
    stateIndependentFactor (invSliceField N.factor.field) N.factor.ordinary (center l) ρ hρ
      (hballs l)
  have hvalZ : ∀ l p (Z : Space N.profiles.count),
      complexify (Fin.append (N.factor.ordinary p) Z) ∈ invSliceDomain N.factor.field →
      (factors l).value p Z 0 = (N.factor.value p Z 0)⁻¹ := by
    intro l p Z hZ
    dsimp only [factors]
    refine (stateIndependentFactor_value _ _ _ _ _ _ _ _ _).trans ?_
    rw [invSliceField_realValue _ _ hZ]
    rfl
  have hval : ∀ l x, x ∈ Q.region →
      (factors l).value (fun i => x (Fin.castAdd 2 i))
        (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1
          (Q.coordinate x).2) 0 =
      (N.factor.value (fun i => x (Fin.castAdd 2 i))
        (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1
          (Q.coordinate x).2) 0)⁻¹ := by
    intro l x hx
    dsimp only [factors]
    refine (stateIndependentFactor_value _ _ _ _ _ _ _ _ _).trans ?_
    rw [invSliceField_realValue _ _ (hmemD x hx)]
    rfl
  have hnorm : ∀ l p, (factors l).value p 0 0 = 1 := by
    intro l p
    by_cases hm : complexify (Fin.append (N.factor.ordinary p) (0 : Space N.profiles.count)) ∈
        invSliceDomain N.factor.field
    · rw [hvalZ l p 0 hm, N.normalized p, inv_one]
    · dsimp only [factors]
      refine (stateIndependentFactor_value _ _ _ _ _ _ _ _ _).trans ?_
      exact invSliceField_realValue_of_not_mem _ _ hm
  have hprof : ∀ l p (Y : Space N.profiles.count) z,
      (factors l).value p Y z = (factors l).value p Y 0 := by
    intro l p Y z
    dsimp only [factors]
    exact (stateIndependentFactor_value _ _ _ _ _ _ _ _ _).trans
      (stateIndependentFactor_value _ _ _ _ _ _ _ _ _).symm
  have hargcont : ∀ p, Continuous fun Z : Space N.profiles.count =>
      complexify (Fin.append (N.factor.ordinary p) Z) := by
    intro p
    apply continuous_pi
    intro k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [complexify, Fin.append_left]
      exact continuous_const
    · simp only [complexify, Fin.append_right]
      exact Complex.continuous_ofReal.comp (continuous_apply i)
  have hidn : ∀ l x, x ∈ Qs.region →
      let p := fun i => x (Fin.castAdd 2 i)
      let τ := (Qs.coordinate x).1
      let z := (Qs.coordinate x).2
      Qs.scalar p (τ, z) = (fun p => (N.amplitude p)⁻¹) p * Real.rpow τ ((0 : ℚ) : ℝ) *
        z ^ (1 : ℤ) * (factors l).value p (X'.value p τ z) 0 := by
    intro l x hx
    show swapScalar Q (fun i => x (Fin.castAdd 2 i)) ((Q.coordinate x).2, (Q.coordinate x).1) =
      (N.amplitude (fun i => x (Fin.castAdd 2 i)))⁻¹ * Real.rpow (Q.coordinate x).2 ((0 : ℚ) : ℝ) *
        (Q.coordinate x).1 ^ (1 : ℤ) * (factors l).value (fun i => x (Fin.castAdd 2 i))
          (X'.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).2 (Q.coordinate x).1) 0
    rw [swapProfiles_value, hval l x hx]
    unfold swapScalar
    simp only [Prod.mk.eta, Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero, zpow_one]
    rw [hid x hx]
    have hu := (N.positive_state x hx).ne'
    have hA := N.amplitude_nonzero x hx
    have hF0 : N.factor.value (fun i => x (Fin.castAdd 2 i))
        (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1
          (Q.coordinate x).2) 0 ≠ 0 := by
      have := (abs_lt.mp (hF x hx)).1
      intro h0
      rw [h0] at this
      linarith
    field_simp
  have hsml : ∀ x ∈ Qs.region,
      let p := fun i => x (Fin.castAdd 2 i)
      let Y := X'.value p (Qs.coordinate x).1 (Qs.coordinate x).2
      (∀ j, |Y j| < 4 * ε) ∧
        (∃ k, complexify ((factors k).arguments p Y 0) ∈
          Metric.ball (factors k).center (factors k).radius) ∧
        ∀ k, |(factors k).value p Y 0 - 1| +
          |∑ j, (X'.statePower j : ℝ) * Y j *
            fderiv ℝ (fun Z => (factors k).value p Z 0) Y (Pi.single j 1)| < 4 * ε := by
    intro x hx
    show (∀ j, |X'.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).2 (Q.coordinate x).1 j| <
        4 * ε) ∧
      (∃ k, complexify ((factors k).arguments (fun i => x (Fin.castAdd 2 i))
        (X'.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).2 (Q.coordinate x).1) 0) ∈
          Metric.ball (factors k).center (factors k).radius) ∧
      ∀ k, |(factors k).value (fun i => x (Fin.castAdd 2 i))
          (X'.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).2 (Q.coordinate x).1) 0 - 1| +
        |∑ j, (X'.statePower j : ℝ) *
          X'.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).2 (Q.coordinate x).1 j *
          fderiv ℝ (fun Z => (factors k).value (fun i => x (Fin.castAdd 2 i)) Z 0)
            (X'.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).2 (Q.coordinate x).1)
            (Pi.single j 1)| < 4 * ε
    rw [swapProfiles_value]
    refine ⟨fun j => ((N.bounds x hx).1 j).trans (by linarith), ?_, fun l => ?_⟩
    · obtain ⟨k, hk⟩ := hcover _ ⟨x, hx, rfl⟩
      exact ⟨k, (stateIndependentFactor_room_iff (invSliceField N.factor.field) N.factor.ordinary
        (center k) ρ hρ (hballs k) _ _).mpr hk⟩
    · have hmem : complexify (N.factor.arguments (fun i => x (Fin.castAdd 2 i))
          (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1
            (Q.coordinate x).2) 0) ∈ N.factor.field.domain :=
        N.factor.larger_room (ball_subset_ball (by linarith [N.factor.radius_positive])
          (N.bounds x hx).2.1)
      have hU : IsOpen {Z : Space N.profiles.count |
          complexify (Fin.append (N.factor.ordinary (fun i => x (Fin.castAdd 2 i))) Z) ∈
            invSliceDomain N.factor.field} :=
        (invSliceDomain_open _).preimage (hargcont _)
      refine inv_log_bound (G := fun Z => (factors l).value (fun i => x (Fin.castAdd 2 i)) Z 0) hε16 ?_ (annulusFactor_hasFDerivAt' N _ hmem) (hF x hx)
        (hclock x hx)
      filter_upwards [hU.mem_nhds (hmemD x hx)] with Z hZ
      exact hvalZ l _ Z hZ
  obtain ⟨D, hD⟩ := exists_annulusRoom_subdivision_exact Qs (4 * ε) N.factor.ordinary X'
    (fun x hx => Q.positive_clock x hx) ho hc factors
    (fun l => ⟨invSliceField N.factor.field, center l, ρ, hρ, hballs l, rfl⟩)
    (fun p => (N.amplitude p)⁻¹) 0 1
    (fun x hx => inv_ne_zero (N.amplitude_nonzero x hx)) hnorm hprof hidn hsml
  refine ⟨ScalarPieceSubdivision.ofRegionEq D rfl, fun l => ?_⟩
  obtain ⟨hcoordl, N1, hamp1, hcp1, hsp1, hexp1, ho1, hc1⟩ := hD l
  obtain ⟨N2, hN2, hs2, ht2, hexp2, hamp2⟩ :=
    exists_regular_linearAnnulus (by linarith) N1 ho1 hc1
  have hat : (D.piece l).HasLiteralChartAtlas :=
    ScalarIdentityPiece.HasLiteralChartAtlas.of_swap (P := Q) (D.subset l)
      (fun x _ => by rw [hcoordl]; rfl) hQat
  refine ⟨hat, N2, hN2, hs2.trans hsp1, ht2.trans hcp1, fun j => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi⟩ := hexp2 {qq | ∃ i, qq = (N.profiles.statePower i, N.profiles.clockPower i)}
      (hexp1 _ (fun j => ⟨j, rfl⟩)) j
    exact ⟨i, (Prod.ext_iff.mp hi).1, (Prod.ext_iff.mp hi).2⟩
  · have hxQ : x ∈ Q.region := D.subset l hx
    rw [hamp2 x hx, hamp1, abs_inv, one_div]
    exact inv_anti₀ hK (hbig x hxQ)

end Hilbert16.ResonantRedo
