import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Common polynomial and exponential thresholds

Source: 03-separation.tex:379–433; 02-flags.tex:581–597,636–697.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators

/-- A fixed polylogarithmic speed is small compared with the quadratic
logarithmic denominator, uniformly after one numerical threshold. -/
theorem exists_polylog_speed_quadratic_threshold (D c : ℝ) (N : ℕ)
    (hD : 0 < D) (hc : 0 < c) :
    ∃ T : ℝ, 4 ≤ T ∧ ∀ f r : ℝ, T ≤ f →
      r ≤ D * f * (1 + Real.log f) ^ N →
      16 * (1 + r) ≤ c * (f - 2) ^ 2 := by
  let δ := c / (128 * D * (2 : ℝ) ^ N)
  have hδ : 0 < δ := div_pos hc (by positivity)
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    ((Real.isLittleO_pow_log_id_atTop (n := N)).bound hδ)
  refine ⟨max 4 (max (Real.exp 1) (max (128 / c) U)), le_max_left _ _, ?_⟩
  intro f r hf hr
  have hf4 : 4 ≤ f := (le_max_left _ _).trans hf
  have hfe : Real.exp 1 ≤ f := (le_max_left _ _).trans ((le_max_right _ _).trans hf)
  have hfc : 128 / c ≤ f :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hf))
  have hfU : U ≤ f :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hf))
  have hlog1 : 1 ≤ Real.log f := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hfe
  have hbound := hU f hfU
  simp only [id_eq] at hbound
  rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _), Real.norm_of_nonneg (by linarith)] at hbound
  have hpow : (1 + Real.log f) ^ N ≤ (2 : ℝ) ^ N * Real.log f ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hcoeff : D * (2 : ℝ) ^ N * δ = c / 128 := by
    dsimp only [δ]
    field_simp
  have hrate : r ≤ (c / 128) * f ^ 2 := by
    calc
      _ ≤ D * f * (1 + Real.log f) ^ N := hr
      _ ≤ D * f * ((2 : ℝ) ^ N * Real.log f ^ N) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (D * (2 : ℝ) ^ N) * f * Real.log f ^ N := by ring
      _ ≤ (D * (2 : ℝ) ^ N) * f * (δ * f) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (D * (2 : ℝ) ^ N * δ) * f ^ 2 := by ring
      _ = (c / 128) * f ^ 2 := by rw [hcoeff]
  have hcf : 128 ≤ c * f := by
    simpa only [mul_comm] using (div_le_iff₀ hc).mp hfc
  have hcf2 : 128 ≤ c * f ^ 2 := by
    nlinarith [mul_nonneg hc.le (show 0 ≤ f * (f - 1) from mul_nonneg (by linarith) (by linarith))]
  have hquadratic : f ^ 2 ≤ 4 * (f - 2) ^ 2 := by nlinarith
  have hscaled := mul_le_mul_of_nonneg_left hquadratic hc.le
  nlinarith

/-- A fixed polylogarithmic rate bound is absorbed by half an exponential,
uniformly over the rate variable and any fixed positive cost prefactor. -/
theorem exists_exp_half_le_scaled_exp_div_of_polylog (D a : ℝ) (N : ℕ)
    (hD : 0 < D) (ha : 0 < a) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ f L : ℝ, T ≤ f → 0 < L →
      L ≤ D * f * (1 + Real.log f) ^ N → Real.exp (f / 2) ≤ a * (Real.exp f / L) := by
  have hpoly := ((isLittleO_pow_exp_pos_mul_atTop (N + 1)
    (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul_left D).bound ha
  obtain ⟨T, hT⟩ := eventually_atTop.mp hpoly
  refine ⟨max 1 T, le_max_left _ _, ?_⟩
  intro f L hf hL hrate
  have hf1 : 1 ≤ f := (le_max_left _ _).trans hf
  have hf0 : 0 ≤ f := zero_le_one.trans hf1
  have hlog0 := Real.log_nonneg hf1
  have hlogle := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hf1)
  have hpow : (1 + Real.log f) ^ N ≤ f ^ N :=
    pow_le_pow_left₀ (by linarith) (by linarith) N
  have hb := hT f ((le_max_right _ _).trans hf)
  rw [Real.norm_of_nonneg (mul_nonneg hD.le (pow_nonneg hf0 _)),
    Real.norm_of_nonneg (Real.exp_pos _).le] at hb
  rw [show (1 / 2 : ℝ) * f = f / 2 by ring] at hb
  have hupper : L ≤ a * Real.exp (f / 2) := by
    calc
      L ≤ D * f * (1 + Real.log f) ^ N := hrate
      _ ≤ D * f * f ^ N := mul_le_mul_of_nonneg_left hpow (mul_nonneg hD.le hf0)
      _ = D * f ^ (N + 1) := by rw [pow_succ]; ring
      _ ≤ a * Real.exp (f / 2) := hb
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hL).mpr
  calc
    Real.exp (f / 2) * L ≤ Real.exp (f / 2) * (a * Real.exp (f / 2)) :=
      mul_le_mul_of_nonneg_left hupper (Real.exp_pos _).le
    _ = a * (Real.exp (f / 2) * Real.exp (f / 2)) := by ring
    _ = a * Real.exp f := by rw [← Real.exp_add]; congr 2; ring

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Original rate bounds use one common constant and polylogarithmic
power throughout the finite controlled family. -/
theorem rate_le_common_polylog (Q : CoupledQuantitativeControl G)
    {i : ι} (j : Fin m) {u : ℝ} (hstart : (A.test i).geometry.commonStart < u)
    (hf : 1 ≤ (A.test i).path.referenceLog j u) :
    (A.test i).path.rate j u ≤ A.commonBound * (A.test i).path.referenceLog j u *
      (1 + Real.log ((A.test i).path.referenceLog j u)) ^ Q.polylogPower := by
  have hroom : ((A.test i).geometry.room true j).start < u := by
    rwa [(A.test i).geometry.common_start]
  have hrate := ((A.test i).geometry.real_rate_bounds true j j u hroom).2
  have hlog := Real.log_nonneg hf
  have hfpos : 0 < (A.test i).path.referenceLog j u := zero_lt_one.trans_le hf
  have hpow := pow_le_pow_right₀
    (show 1 ≤ 1 + Real.log ((A.test i).path.referenceLog j u) by linarith) (Q.polylog_bound i)
  calc
    _ ≤ (A.test i).geometry.constant * (A.test i).path.referenceLog j u *
        (1 + Real.log ((A.test i).path.referenceLog j u)) ^ (A.test i).geometry.polylogPower := hrate
    _ ≤ A.commonBound * (A.test i).path.referenceLog j u *
        (1 + Real.log ((A.test i).path.referenceLog j u)) ^ (A.test i).geometry.polylogPower :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (A.geometry_bound i) hfpos.le) (pow_nonneg (by linarith) _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg A.commonBound_positive.le hfpos.le)



end Hilbert16.PackageProofs.HolomorphicProxies
