import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.AnnulusCellBin
import Hilbert16.TerminalModels.AnnulusDefs
import Hilbert16.TerminalModels.AnnulusMasterField
import Hilbert16.TerminalModels.AnnulusZoneChart
import Hilbert16.TerminalModels.AnnulusZoneField
import Hilbert16.TerminalModels.AnnulusZonePoint
import Hilbert16.TerminalModels.AnnulusZoneSlope
import Hilbert16.TerminalModels.RpowLipschitz
import Hilbert16.TerminalModels.SeedRootBox
/-! # A compact set of box arguments for the resonance zone

The realized box arguments of the resonance zone, the ordinary arguments, the
pinned and profile generators and the rescaled weighted state, stay in one
compact subset of the domain of the box field. Its finitely many center balls
of uniform room give the box factors.
Source: 09-subdivision.tex:69–76,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

section data

variable {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)

/-- The state exponents of the generators. -/
def zEs : Fin N.profiles.count → ℝ := fun j => (N.profiles.statePower j : ℝ)

/-- The box field of the resonance zone of an annulus. -/
def zField : BoundedAnalyticField (N.factor.ordinaryCount + N.profiles.count +
    N.profiles.count + 1) :=
  boxField N.factor.field (N.statePower : ℝ) (fun _ => 0) (zEs N) (zSigma N)

/-- The profile values in the box layout. -/
def zY (p : Space a) (τ : ℝ) : Space N.profiles.count := (zProfiles N).value p τ 1

/-- The sum of the generator weights `2 ^ |s_j|`. -/
def zS2 : ℝ := ∑ j, (2 : ℝ) ^ |zEs N j|

/-- The norm bound of the realized box arguments. -/
def zM : ℝ := ‖N.factor.center‖ + N.factor.radius + zS2 N + 2

/-- The compact set of box arguments. -/
def zK : Set (ComplexSpace (N.factor.ordinaryCount + N.profiles.count +
    N.profiles.count + 1)) :=
  {y | ‖y‖ ≤ zM N ∧ ‖bV y - 1‖ ≤ 5 / 12 ∧
    mArg (fun _ => 0) (zEs N) (boxL ((zSigma N : ℝ) : ℂ) y) ∈
      closedBall N.factor.center (3 / 2 * N.factor.radius)}

end data

theorem zS2_nonneg {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) : 0 ≤ zS2 N :=
  Finset.sum_nonneg fun j _ => by positivity

theorem two_pow_le_zS2 {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (j : Fin N.profiles.count) : (2 : ℝ) ^ |zEs N j| ≤ zS2 N :=
  Finset.single_le_sum (f := fun j => (2 : ℝ) ^ |zEs N j|) (fun j _ => by positivity)
    (Finset.mem_univ j)

theorem boxL_mRoom {k r : ℕ} {σ : ℝ} (hσ : |σ| = 1) {y : ComplexSpace (k + r + r + 1)}
    (hy : ‖bV y - 1‖ < 1 / 2) : boxL (σ : ℂ) y ∈ mRoom := by
  have hσc : ‖(σ : ℂ)‖ = 1 := by rw [Complex.norm_real, Real.norm_eq_abs, hσ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [boxL]
  · simpa [boxL] using hy
  · simp [boxL, hσ]
  · simp [boxL, hσ]

theorem zK_compact {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) :
    IsCompact (zK N) := by
  have hσ : |zSigma N| = 1 := zSigma_abs N
  set s : Set (ComplexSpace (N.factor.ordinaryCount + N.profiles.count +
      N.profiles.count + 1)) := {y | ‖y‖ ≤ zM N ∧ ‖bV y - 1‖ ≤ 5 / 12} with hs
  have hsc : IsClosed s := by
    rw [show s = {y | ‖y‖ ≤ zM N} ∩ {y | ‖bV y - 1‖ ≤ 5 / 12} from rfl]
    refine (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le ?_ continuous_const)
    exact ((continuous_apply _).sub continuous_const).norm
  have hcont : ContinuousOn (fun y => mArg (fun _ => 0) (zEs N) (boxL ((zSigma N : ℝ) : ℂ) y))
      s := by
    intro y hy
    have hroom := boxL_mRoom hσ (y := y) (by linarith [hy.2])
    exact ((mArg_analyticAt _ _ hroom).continuousAt.comp
      (boxL_analytic _ y).continuousAt).continuousWithinAt
  have hK : zK N = s ∩ (fun y => mArg (fun _ => 0) (zEs N) (boxL ((zSigma N : ℝ) : ℂ) y)) ⁻¹'
      closedBall N.factor.center (3 / 2 * N.factor.radius) := by
    ext y; simp only [zK, hs, mem_inter_iff, mem_preimage, mem_ofPred_eq]; tauto
  rw [hK]
  refine Metric.isCompact_of_isClosed_isBounded
    (hcont.preimage_isClosed_of_isClosed hsc isClosed_closedBall) ?_
  refine (Metric.isBounded_closedBall (x := 0) (r := zM N)).subset fun y hy => ?_
  rw [mem_closedBall, dist_zero_right]; exact hy.1.1

theorem zK_subset_domain {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) :
    zK N ⊆ (zField N).domain := by
  intro y hy
  have hσ : |zSigma N| = 1 := zSigma_abs N
  refine ⟨boxL_mRoom hσ (by linarith [hy.2.1]), ?_⟩
  apply N.factor.larger_room
  have h := hy.2.2
  rw [mem_closedBall] at h
  rw [mem_ball]
  linarith [N.factor.radius_positive]

/-- At a realized point near one, the pinned and profile generators are the
actual generators divided by a power of the rescaled weighted state. -/
theorem zone_cY_bound {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (hR : annulusResonantRate N ≠ 0) {x : Space (a + 2)} (hx : x ∈ P.region)
    (hv : |zoneV N x - 1| ≤ 5 / 12) (j : Fin N.profiles.count) :
    |zC N (fun i => x (Fin.castAdd 2 i)) j| +
      |(zProfiles N).value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 j| ≤
      |annulusGen N x j| * (2 : ℝ) ^ |zEs N j| ∧
    (zExp N j = 0 → (zProfiles N).value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 j = 0) := by
  have hτ := P.positive_clock x hx
  set v := zoneV N x
  have hv0 : 0 < v := by have := (abs_le.mp hv).1; linarith
  have hg := zone_gen_eq N hR hx j
  have hzero : zExp N j = 0 →
      (zProfiles N).value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 j = 0 := by
    intro h; rw [zProfiles_value N _ hτ, ite_eq_left_iff.mpr (fun h' => absurd h h')]
  have hsum : |zC N (fun i => x (Fin.castAdd 2 i)) j| +
      |(zProfiles N).value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 j| =
      |zC N (fun i => x (Fin.castAdd 2 i)) j +
        (zProfiles N).value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 j| := by
    by_cases h : zExp N j = 0
    · rw [hzero h]; simp
    · have hc : zC N (fun i => x (Fin.castAdd 2 i)) j = 0 := by simp [zC, h]
      rw [hc]; simp
  refine ⟨?_, hzero⟩
  rw [hsum]
  have hpow : 0 < v ^ (zEs N j) := Real.rpow_pos_of_pos hv0 _
  have hcy : zC N (fun i => x (Fin.castAdd 2 i)) j +
      (zProfiles N).value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 j =
      annulusGen N x j * v ^ (-(zEs N j)) := by
    rw [hg, Real.rpow_neg hv0.le]
    have : v ^ ((N.profiles.statePower j : ℚ) : ℝ) = v ^ (zEs N j) := rfl
    rw [this]; field_simp
  rw [hcy, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hv0 _)]
  have h2 : v ^ (-(zEs N j)) ≤ (2 : ℝ) ^ |zEs N j| := by
    have h := one_add_rpow_le_two_pow (-(zEs N j)) (u := v - 1)
      ⟨by linarith [(abs_le.mp hv).1], by linarith [(abs_le.mp hv).2]⟩
    rwa [add_sub_cancel, abs_neg] at h
  exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)

/-- The realized box arguments lie in the compact set. -/
theorem zone_args_mem_zK {P : ScalarIdentityPiece A} {ε : ℝ} (hε4 : ε ≤ 1 / 4)
    (N : AnnulusForm P ε) (hR : annulusResonantRate N ≠ 0) {x : Space (a + 2)}
    (hx : x ∈ P.region) (hv : |zoneV N x - 1| ≤ 5 / 12) :
    complexify (seedArgs (zOrd N) (fun i => x (Fin.castAdd 2 i))
      (zY N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1) (zoneV N x)) ∈ zK N := by
  set p : Space a := fun i => x (Fin.castAdd 2 i)
  set v := zoneV N x
  set c : Space N.profiles.count := zC N p
  set Y : Space N.profiles.count := zY N p (P.coordinate x).1
  set X : Space N.profiles.count := N.profiles.value p (P.coordinate x).1 (P.coordinate x).2
  obtain ⟨hXs, hball, -⟩ := N.bounds x hx
  have hv0 : 0 < v := by have := (abs_le.mp hv).1; linarith
  have hgenj : ∀ j, (c j + Y j) * v ^ (zEs N j) = X j := fun j => (zone_gen_eq N hR hx j).symm
  have hS2 := zS2_nonneg N
  have hR0 := N.factor.radius_positive
  have hcY : ∀ j, |c j| + |Y j| ≤ zS2 N := by
    intro j
    have h1 := (zone_cY_bound N hR hx hv j).1
    have h2 := two_pow_le_zS2 N j
    have h3 : |annulusGen N x j| < 1 / 4 := lt_of_lt_of_le (hXs j) hε4
    have h4 : (0 : ℝ) ≤ 2 ^ |zEs N j| := by positivity
    calc |c j| + |Y j| ≤ |annulusGen N x j| * 2 ^ |zEs N j| := h1
      _ ≤ 1 * zS2 N := mul_le_mul (by linarith) h2 h4 (by norm_num)
      _ = zS2 N := one_mul _
  have hseed : seedArgs (zOrd N) p Y v =
      Fin.append (Fin.append (Fin.append (N.factor.ordinary p) c) Y) (fun _ : Fin 1 => v) := rfl
  rw [hseed]
  refine ⟨?_, ?_, ?_⟩
  · -- the norm bound
    unfold zM
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun k => ?_) (fun j => ?_) i
        · simp only [complexify, Fin.append_left, Complex.norm_real, Real.norm_eq_abs]
          have hk : dist (complexify (N.factor.arguments p X 0)
              (Fin.castAdd 1 (Fin.castAdd N.profiles.count k))) (N.factor.center
              (Fin.castAdd 1 (Fin.castAdd N.profiles.count k))) < N.factor.radius :=
            (dist_le_pi_dist _ _ _).trans_lt hball
          have hCk := norm_le_pi_norm N.factor.center (Fin.castAdd 1 (Fin.castAdd _ k))
          simp only [ScalarFactor.arguments, complexify, Fin.append_left, dist_eq_norm] at hk
          have := norm_le_norm_sub_add ((N.factor.ordinary p k : ℝ) : ℂ)
            (N.factor.center (Fin.castAdd 1 (Fin.castAdd N.profiles.count k)))
          rw [Complex.norm_real, Real.norm_eq_abs] at this
          linarith
        · simp only [complexify, Fin.append_left, Fin.append_right, Complex.norm_real,
            Real.norm_eq_abs]
          have := hcY j; have := abs_nonneg (Y j); have := norm_nonneg N.factor.center
          linarith
      · simp only [complexify, Fin.append_left, Fin.append_right, Complex.norm_real,
          Real.norm_eq_abs]
        have := hcY j; have := abs_nonneg (c j); have := norm_nonneg N.factor.center
        linarith
    · simp only [complexify, Fin.append_right, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos hv0]
      have := norm_nonneg N.factor.center
      linarith [(abs_le.mp hv).2]
  · -- the rescaled state
    simp only [bV, complexify, Fin.append_right]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hv
  · -- the factor arguments
    have hσ : boxL ((zSigma N : ℝ) : ℂ) (complexify (Fin.append (Fin.append (Fin.append
        (N.factor.ordinary p) c) Y) (fun _ : Fin 1 => v))) =
        complexify (boxL (zSigma N) (Fin.append (Fin.append (Fin.append
          (N.factor.ordinary p) c) Y) (fun _ : Fin 1 => v))) := boxL_complexify _ _
    rw [hσ, mArg_complexify _ _ _ (by simp [boxL]) (by simpa [boxL] using hv0)]
    have harg : mRealArg (fun _ => 0) (zEs N) (boxL (zSigma N) (Fin.append (Fin.append
        (Fin.append (N.factor.ordinary p) c) Y) (fun _ : Fin 1 => v))) =
        N.factor.arguments p X 0 := by
      simp only [boxL, bO_mk, bC_mk, bY_mk, bV_mk]
      rw [mRealArg_mk]
      simp only [ScalarFactor.arguments]
      congr 2
      funext j
      rw [← hgenj j]
      simp
    rw [harg]
    exact ball_subset_closedBall (ball_subset_ball (by linarith) hball)

#print axioms zone_args_mem_zK

end Hilbert16.TerminalModels
