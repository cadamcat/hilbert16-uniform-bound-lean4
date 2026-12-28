import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.Covers.Regular2
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.AnnulusDefs
import Hilbert16.TerminalModels.AnnulusRootZone
import Hilbert16.TerminalModels.AnnulusStrips
import Hilbert16.TerminalModels.AnnulusWeightBin
import Hilbert16.TerminalModels.AnnulusZoneChart
import Hilbert16.TerminalModels.AnnulusZoneField
import Hilbert16.TerminalModels.AnnulusZoneSeed
import Hilbert16.TerminalModels.AnnulusZoneSlope
import Hilbert16.TerminalModels.SeedRootBox
/-! # The resonance zone at one realized point

Near the state-rate resonance the rescaled weighted state is near one, the
scalar of the resonant weighted chart is `|q|` times the box field, the box
field is small, and its state slope is at least `1/4`: up to the logarithmic
state derivative of the factor it is `-(m - 1)` times the sign of `q`.
Source: 09-subdivision.tex:370–378,583–650.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The profile slice of a bounded analytic field is differentiable at a real
point of its domain. -/
theorem profile_slice_differentiableAt {k n : ℕ} (F : BoundedAnalyticField (k + n + 1))
    (β : Space k) (z : ℝ) {Y : Space n}
    (hY : complexify (Fin.append (Fin.append β Y) (fun _ : Fin 1 => z)) ∈ F.domain) :
    DifferentiableAt ℝ (fun Y => F.realValue (Fin.append (Fin.append β Y)
      (fun _ : Fin 1 => z))) Y := by
  have hline : DifferentiableAt ℝ
      (fun Y : Space n => complexify (Fin.append (Fin.append β Y)
        (fun _ : Fin 1 => z))) Y := by
    refine differentiableAt_pi.mpr fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [complexify, Fin.append_left]
        exact differentiableAt_const _
      · simp only [complexify, Fin.append_left, Fin.append_right]
        have hproj : DifferentiableAt ℝ (fun x : Space n => x j) Y :=
          (ContinuousLinearMap.proj (R := ℝ) j : Space n →L[ℝ] ℝ).differentiableAt
        exact (Complex.ofRealCLM.differentiableAt).comp Y hproj
    · have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simp only [complexify, Fin.append_right]
      exact differentiableAt_const _
  have hval : DifferentiableAt ℂ F.value (complexify (Fin.append (Fin.append β Y)
      (fun _ : Fin 1 => z))) := (F.analytic _ hY).differentiableAt
  have hre : DifferentiableAt ℝ (fun z : ℂ => z.re) (F.value (complexify
      (Fin.append (Fin.append β Y) (fun _ : Fin 1 => z)))) :=
    Complex.reCLM.differentiableAt
  exact hre.comp Y ((hval.restrictScalars ℝ).comp Y hline)

theorem one_le_abs_int_sub_one {m : ℤ} (hm : m ≠ 1) : 1 ≤ |(m : ℝ) - 1| := by
  have h : m - 1 ≠ 0 := sub_ne_zero.mpr hm
  have h1 : (1 : ℤ) ≤ |m - 1| := Int.one_le_abs h
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|m - 1| : ℤ) : ℝ) := by exact_mod_cast h1
  simpa using h2

theorem zSigma_mul_abs {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (hR : annulusResonantRate N ≠ 0) :
    |((annulusResonantWeight N : ℚ) : ℝ)| * zSigma N = ((annulusResonantWeight N : ℚ) : ℝ) := by
  have hq : ((annulusResonantWeight N : ℚ) : ℝ) ≠ 0 := by
    intro h; apply hR; rw [resonantRate_eq_neg_weight, h, neg_zero]
  unfold zSigma
  split_ifs with h
  · rw [abs_of_pos (by exact_mod_cast h), mul_one]
  · have hle : ((annulusResonantWeight N : ℚ) : ℝ) ≤ 0 := by
      push Not at h; exact_mod_cast h
    rw [abs_of_nonpos hle]; ring

theorem zSigma_abs {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) :
    |zSigma N| = 1 := by
  unfold zSigma; split_ifs <;> simp

/-- The resonance zone at one realized point. -/
theorem zone_point {P : ScalarIdentityPiece A} {ε : ℝ} (hε4 : ε ≤ 1 / 4)
    (N : AnnulusForm P ε) (hN : N.Regular) (hm : N.statePower ≠ 1)
    (hR : annulusResonantRate N ≠ 0) {κ : ℝ} (hκ1 : κ ≤ |annulusResonantRate N| / 16)
    (hκ2 : |(N.statePower : ℝ)| * κ ≤ |annulusResonantRate N| / 4)
    {x : Space (a + 2)} (hx : x ∈ P.region)
    (hrate : |annulusStateRate N x - annulusResonantRate N| < κ) :
    0 < N.amplitude (fun i => x (Fin.castAdd 2 i)) * annulusResonantRate N ∧
    |zoneV N x - 1| ≤ 5 / 12 ∧
    (zonePiece N hN hR).scalar (fun i => x (Fin.castAdd 2 i)) ((zonePiece N hN hR).coordinate x) =
      |((annulusResonantWeight N : ℚ) : ℝ)| *
        (boxField N.factor.field (N.statePower : ℝ) (fun _ => 0)
          (fun j => (N.profiles.statePower j : ℝ)) (zSigma N)).realValue
          (seedArgs (zOrd N) (fun i => x (Fin.castAdd 2 i))
            ((zProfiles N).value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 :
              Space N.profiles.count)
            (zoneV N x)) ∧
    |(boxField N.factor.field (N.statePower : ℝ) (fun _ => 0)
          (fun j => (N.profiles.statePower j : ℝ)) (zSigma N)).realValue
          (seedArgs (zOrd N) (fun i => x (Fin.castAdd 2 i))
            ((zProfiles N).value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 :
              Space N.profiles.count)
            (zoneV N x))| ≤ 2 * κ / |annulusResonantRate N| ∧
    1 / 4 ≤ |deriv (fun w => (boxField N.factor.field (N.statePower : ℝ) (fun _ => 0)
          (fun j => (N.profiles.statePower j : ℝ)) (zSigma N)).realValue
          (seedArgs (zOrd N) (fun i => x (Fin.castAdd 2 i))
            ((zProfiles N).value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 :
              Space N.profiles.count) w))
          (zoneV N x)| := by
  have hs0 := fun h => zone_scalar N hN hm hR hx h
  have hrate0 := fun h => zone_rate N hm hR hx h
  have hτ := P.positive_clock x hx
  have hz := N.positive_state x hx
  have hu := zoneU_pos N hR hx
  obtain ⟨-, hball, hGLF⟩ := N.bounds x hx
  set p : Space a := fun i => x (Fin.castAdd 2 i) with hp
  set F0 := N.factor.field
  set m : ℝ := (N.statePower : ℝ) with hmdef
  set es : Fin N.profiles.count → ℝ := fun j => (N.profiles.statePower j : ℝ) with hes
  set σ := zSigma N
  set E := boxField F0 m (fun _ => 0) es σ
  set Rr := annulusResonantRate N with hRr
  set q : ℝ := ((annulusResonantWeight N : ℚ) : ℝ) with hqdef
  set v := zoneV N x with hvdef
  set c : Space N.profiles.count := zC N p
  set Y : Space N.profiles.count := (zProfiles N).value p (P.coordinate x).1 1
  set X : Space N.profiles.count := N.profiles.value p (P.coordinate x).1 (P.coordinate x).2
    with hXdef
  set G := N.factor.value p X 0 with hGdef
  set LF := ∑ j, es j * X j * fderiv ℝ (fun Y' : Space N.profiles.count =>
      F0.realValue (Fin.append (Fin.append (N.factor.ordinary p) Y')
        (fun _ : Fin 1 => (0 : ℝ)))) X (Pi.single j 1) with hLF
  have hGLF' : |G - 1| + |LF| < ε := hGLF
  have hRpos : 0 < |Rr| := abs_pos.mpr hR
  have hG1 : |G - 1| < 1 / 4 := by have := abs_nonneg LF; linarith
  have hLF1 : |LF| < 1 / 4 := by have := abs_nonneg (G - 1); linarith
  have hGpos : 0 < G := by have := (abs_lt.mp hG1).1; linarith
  -- the sign of the amplitude
  have hsign : 0 < N.amplitude p * Rr := by
    have hRR : 0 < annulusStateRate N x * Rr := by
      have h1 := abs_lt.mp hrate
      rcases lt_or_gt_of_ne hR with hneg | hpos
      · rw [abs_of_neg hneg] at hκ1
        have : annulusStateRate N x < 0 := by linarith
        nlinarith
      · rw [abs_of_pos hpos] at hκ1
        have : 0 < annulusStateRate N x := by linarith
        nlinarith
    have hpos : 0 < Real.rpow (P.coordinate x).1 (N.clockPower : ℝ) *
        (P.coordinate x).2 ^ (N.statePower - 1) * G :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos hτ _) (zpow_pos hz _)) hGpos
    have heq : annulusStateRate N x * Rr = (N.amplitude p * Rr) *
        (Real.rpow (P.coordinate x).1 (N.clockPower : ℝ) *
          (P.coordinate x).2 ^ (N.statePower - 1) * G) := by
      simp only [annulusStateRate, hGdef, hXdef]; ring
    rw [heq] at hRR
    exact pos_of_mul_pos_left hRR hpos.le
  -- the rate in the chart
  have hrate_eq : annulusStateRate N x = Rr * v ^ (m - 1) * G := hrate0 hsign
  set ρ := v ^ (m - 1) * G with hρdef
  have hρ1 : |ρ - 1| < κ / |Rr| := by
    rw [lt_div_iff₀ hRpos]
    have : annulusStateRate N x - Rr = Rr * (ρ - 1) := by rw [hrate_eq, hρdef]; ring
    rw [this, abs_mul] at hrate; linarith
  have hκ' : κ / |Rr| ≤ 1 / 16 := by rw [div_le_iff₀ hRpos]; linarith
  have hκm : |m| * (κ / |Rr|) ≤ 1 / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ hRpos]; linarith
  have hv0 : 0 < v := by
    rw [hvdef, zoneV, annulusWeightedState]
    exact div_pos (mul_pos hz (Real.rpow_pos_of_pos hτ _)) hu
  have hpowv : v ^ (m - 1) = ρ / G := by rw [hρdef]; field_simp
  have hρlo : 15 / 16 ≤ ρ := by have := (abs_lt.mp hρ1).1; linarith
  have hρhi : ρ ≤ 17 / 16 := by have := (abs_lt.mp hρ1).2; linarith
  have hGlo : 3 / 4 < G := by have := (abs_lt.mp hG1).1; linarith
  have hGhi : G < 5 / 4 := by have := (abs_lt.mp hG1).2; linarith
  have hP1 : 3 / 4 ≤ v ^ (m - 1) := by
    rw [hpowv, le_div_iff₀ hGpos]; nlinarith
  have hP2 : v ^ (m - 1) ≤ 17 / 12 := by
    rw [hpowv, div_le_iff₀ hGpos]; nlinarith
  have hm1 : 1 ≤ |m - 1| := one_le_abs_int_sub_one hm
  have hvnear := near_one_of_pow hv0 hm1 hP1 hP2
  have hv1 : |v - 1| ≤ 5 / 12 := by
    rw [abs_le]; constructor <;> linarith [hvnear.1, hvnear.2]
  -- the generators in the box layout
  have hgen : (fun j => (c j + Y j) * v ^ (es j)) = X :=
    funext fun j => (zone_gen_eq N hR hx j).symm
  have hgenj : ∀ j, (c j + Y j) * v ^ (es j) = X j := fun j => congrFun hgen j
  have hdomX : complexify (Fin.append (Fin.append (N.factor.ordinary p) X)
      (fun _ : Fin 1 => (0 : ℝ))) ∈ F0.domain :=
    N.factor.larger_room (ball_subset_ball (by linarith [N.factor.radius_positive]) hball)
  have hseed : ∀ w, seedArgs (zOrd N) p Y w =
      Fin.append (Fin.append (Fin.append (N.factor.ordinary p) c) Y) (fun _ : Fin 1 => w) :=
    fun w => rfl
  have hvalue : E.realValue (seedArgs (zOrd N) p Y v) = σ * v * (1 - ρ) := by
    rw [hseed, boxField_realValue F0 m _ es σ _ c Y v (by linarith) (by rw [hgen]; exact hdomX),
      hgen]
    rfl
  refine ⟨hsign, hv1, ?_, ?_, ?_⟩
  · -- the identity
    have hs : (zonePiece N hN hR).scalar p ((zonePiece N hN hR).coordinate x) =
        q * v * (1 - v ^ (m - 1) * G) := hs0 hsign
    have hq : |q| * σ = q := zSigma_mul_abs N hR
    rw [hs, hvalue]
    linear_combination (-(v * (1 - ρ))) * hq + (q * v) * hρdef
  · -- the value is small
    rw [hvalue, abs_mul, abs_mul, zSigma_abs, abs_of_pos hv0, one_mul, abs_sub_comm]
    have h2 : v ≤ 2 := by linarith [hvnear.2]
    calc v * |ρ - 1| ≤ 2 * (κ / |Rr|) := by
          apply mul_le_mul h2 hρ1.le (abs_nonneg _) (by norm_num)
      _ = 2 * κ / |Rr| := by ring
  · -- the slope
    set Gf : ℝ → ℝ := fun w => F0.realValue (Fin.append (Fin.append (N.factor.ordinary p)
      (fun j => (c j + Y j) * w ^ (es j))) (fun _ : Fin 1 => (0 : ℝ))) with hGf
    have hGd : HasDerivAt Gf ((1 / v) * LF) v := by
      have hdiff := profile_slice_differentiableAt F0 (N.factor.ordinary p) 0 (Y := X) hdomX
      have h := slice_hasDerivAt F0 (N.factor.ordinary p) c Y es hv0 (by rw [hgen]; exact hdiff)
      simp only [hgenj] at h
      exact h
    have hGv : Gf v = G := by
      show F0.realValue (Fin.append (Fin.append (N.factor.ordinary p)
        (fun j => (c j + Y j) * v ^ (es j))) (fun _ : Fin 1 => (0 : ℝ))) = G
      rw [hgen]; rfl
    set D := σ * 1 * (1 - v ^ (m - 1) * G) +
      σ * v * (0 - ((m - 1) * v ^ (m - 1 - 1) * G + v ^ (m - 1) * ((1 / v) * LF))) with hDdef
    have hh : HasDerivAt (fun w => σ * w * (1 - w ^ (m - 1) * Gf w)) D v := by
      have h1 : HasDerivAt (fun w : ℝ => σ * w) (σ * 1) v := (hasDerivAt_id v).const_mul σ
      have h2 : HasDerivAt (fun w : ℝ => w ^ (m - 1)) ((m - 1) * v ^ (m - 1 - 1)) v :=
        Real.hasDerivAt_rpow_const (Or.inl hv0.ne')
      have h3 := (hasDerivAt_const v (1 : ℝ)).sub (h2.mul hGd)
      have h4 := h1.mul h3
      rw [hDdef, ← hGv]
      exact h4
    -- the slice agrees with the explicit formula near `v`
    have hev : (fun w => E.realValue (seedArgs (zOrd N) p Y w)) =ᶠ[nhds v]
        (fun w => σ * w * (1 - w ^ (m - 1) * Gf w)) := by
      have hφ : ContinuousAt (fun w : ℝ => complexify (Fin.append (Fin.append
          (N.factor.ordinary p) (fun j => (c j + Y j) * w ^ (es j)))
          (fun _ : Fin 1 => (0 : ℝ)))) v := by
        refine continuousAt_pi.mpr fun i => ?_
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
          · simp only [complexify, Fin.append_left]; exact continuousAt_const
          · simp only [complexify, Fin.append_left, Fin.append_right]
            exact Complex.continuous_ofReal.continuousAt.comp
              (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hv0.ne')))
        · simp only [complexify, Fin.append_right]; exact continuousAt_const
      have hdomv : complexify (Fin.append (Fin.append (N.factor.ordinary p)
          (fun j => (c j + Y j) * v ^ (es j))) (fun _ : Fin 1 => (0 : ℝ))) ∈ F0.domain := by
        rw [hgen]; exact hdomX
      have hn1 := hφ.preimage_mem_nhds (F0.domain_open.mem_nhds hdomv)
      have hn2 : {w : ℝ | |w - 1| < 1 / 2} ∈ nhds v :=
        (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
          continuous_const).mem_nhds (by show |v - 1| < 1 / 2; linarith)
      filter_upwards [hn1, hn2] with w hw1 hw2
      rw [hseed, boxField_realValue F0 m _ es σ _ c Y w hw2 hw1]
    rw [hev.deriv_eq, hh.deriv]
    -- the slope estimate
    have hvv : v * v ^ (m - 1 - 1) = v ^ (m - 1) := by
      have : v ^ (m - 1) = v ^ ((1 : ℝ) + (m - 1 - 1)) := by congr 1; ring
      rw [this, Real.rpow_add hv0, Real.rpow_one]
    have hvinv : v * (1 / v) = 1 := by field_simp
    have hD : D = σ * ((1 - m * ρ) - v ^ (m - 1) * LF) := by
      rw [hDdef, hρdef]
      linear_combination (-σ * (m - 1) * G) * hvv + (-σ * v ^ (m - 1) * LF) * hvinv
    rw [hD, abs_mul, zSigma_abs, one_mul]
    have hsplit : (1 - m * ρ) - v ^ (m - 1) * LF =
        (1 - m) - (m * (ρ - 1) + v ^ (m - 1) * LF) := by ring
    rw [hsplit]
    have hmρ : |m * (ρ - 1)| ≤ 1 / 4 := by
      rw [abs_mul]
      calc |m| * |ρ - 1| ≤ |m| * (κ / |Rr|) :=
            mul_le_mul_of_nonneg_left hρ1.le (abs_nonneg _)
        _ ≤ 1 / 4 := hκm
    have hPL : |v ^ (m - 1) * LF| ≤ 17 / 48 := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < v ^ (m - 1))]
      calc v ^ (m - 1) * |LF| ≤ 17 / 12 * (1 / 4) :=
            mul_le_mul hP2 hLF1.le (abs_nonneg _) (by norm_num)
        _ = 17 / 48 := by norm_num
    have h1m : |1 - m| = |m - 1| := abs_sub_comm _ _
    have := abs_sub_abs_le_abs_sub (1 - m) (m * (ρ - 1) + v ^ (m - 1) * LF)
    have := abs_add_le (m * (ρ - 1)) (v ^ (m - 1) * LF)
    linarith

#print axioms zone_point

end Hilbert16.TerminalModels
