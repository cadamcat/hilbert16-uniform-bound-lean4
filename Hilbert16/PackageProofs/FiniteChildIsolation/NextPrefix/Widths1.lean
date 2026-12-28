import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
/-
Room-width powers and readiness past one common start.

Once the reference logarithm exceeds one, a negative power larger than the
geometry buffer dominates the side-width lower bound. One further power
absorbs the rate upper bound into the collar-width lower bound. The same
collar power works for every geometry with a bounded constant, a bounded
polylogarithm and a fixed positive epsilon. Raising an existing comparison
threshold pushes readiness of one test past its common start, and one raised
threshold does this for every member once the smallest reference logarithm
is bounded on each compact initial interval.
Source: 03-separation.tex:91–112,174–205.
-/
noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set
open Hilbert16.Blueprint
open Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic

variable {m k : ℕ} {F : FlagSignature m k}

/-- A polynomial-logarithmic factor is absorbed by a large power of `1 + r`. -/
theorem exists_log_poly_power {K : ℝ} (hK : 0 ≤ K) (poly : ℕ) :
    ∃ W : ℕ, ∀ r : ℝ, 1 < r →
      K * r * (1 + Real.log r) ^ poly ≤ (1 + r) ^ W := by
  let W0 := poly + 2
  let R := max K 2
  have htail : ∀ r : ℝ, R ≤ r →
      K * r * (1 + Real.log r) ^ poly ≤ (1 + r) ^ W0 := by
    intro r hr
    have hr1 : 1 < r := by
      have hR : (2 : ℝ) ≤ R := le_max_right _ _
      linarith
    have hr0 : 0 < r := by linarith
    have hlog : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr0
    have hlog1 : 1 + Real.log r ≤ r := by linarith
    have hposlog : 0 ≤ 1 + Real.log r := by
      have hlog0 : 0 ≤ Real.log r := Real.log_nonneg hr1.le
      linarith
    have hpow : (1 + Real.log r) ^ poly ≤ r ^ poly :=
      pow_le_pow_left₀ hposlog hlog1 poly
    have hrpow : r ^ poly ≤ (1 + r) ^ poly :=
      pow_le_pow_left₀ hr0.le (by linarith : r ≤ 1 + r) poly
    have hnum : r * (1 + Real.log r) ^ poly ≤ r * (1 + r) ^ poly :=
      mul_le_mul_of_nonneg_left (hpow.trans hrpow) hr0.le
    have hK : K ≤ r := (le_max_left K 2).trans hr
    have hnn : 0 ≤ r * (1 + Real.log r) ^ poly :=
      mul_nonneg hr0.le (pow_nonneg hposlog poly)
    have hleft : K * r * (1 + Real.log r) ^ poly ≤ r * (r * (1 + r) ^ poly) := by
      calc
        K * r * (1 + Real.log r) ^ poly = K * (r * (1 + Real.log r) ^ poly) := by ring
        _ ≤ r * (r * (1 + Real.log r) ^ poly) := mul_le_mul_of_nonneg_right hK hnn
        _ = r * r * (1 + Real.log r) ^ poly := by ring
        _ ≤ r * r * (1 + r) ^ poly :=
          mul_le_mul_of_nonneg_left (hpow.trans hrpow) (mul_nonneg hr0.le hr0.le)
        _ = r * (r * (1 + r) ^ poly) := by ring
    have hr2 : r * r ≤ (1 + r) * (1 + r) := by
      have hrle : r ≤ 1 + r := by linarith
      exact mul_le_mul hrle hrle hr0.le (by linarith)
    have hright : r * (r * (1 + r) ^ poly) ≤ (1 + r) ^ W0 := by
      have ht : 0 ≤ (1 + r) ^ poly := pow_nonneg (by linarith) poly
      calc
        r * (r * (1 + r) ^ poly) = (r * r) * (1 + r) ^ poly := by ring
        _ ≤ ((1 + r) * (1 + r)) * (1 + r) ^ poly :=
          mul_le_mul_of_nonneg_right hr2 ht
        _ = (1 + r) ^ 2 * (1 + r) ^ poly := by rw [pow_two]
        _ = (1 + r) ^ (2 + poly) := by rw [pow_add]
        _ = (1 + r) ^ W0 := by simp [W0, Nat.add_comm]
    exact hleft.trans hright
  have hcont : ContinuousOn (fun r : ℝ => r * (1 + Real.log r) ^ poly) (Icc 1 R) := by
    refine ContinuousOn.mul continuous_id.continuousOn ?_
    refine ContinuousOn.pow ?_ poly
    refine ContinuousOn.add continuousOn_const ?_
    exact Real.continuousOn_log.mono fun r hr => ne_of_gt (lt_of_lt_of_le zero_lt_one hr.1)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (K * max M 0) one_lt_two
  refine ⟨max W0 N, ?_⟩
  intro r hr
  by_cases hrR : R ≤ r
  · have hmono : (1 + r) ^ W0 ≤ (1 + r) ^ (max W0 N) :=
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + r) (le_max_left _ _)
    exact (htail r hrR).trans hmono
  · have hrI : r ∈ Icc 1 R := ⟨hr.le, le_of_not_ge hrR⟩
    have hf : r * (1 + Real.log r) ^ poly ≤ M := hM (mem_image_of_mem _ hrI)
    have hfmax : r * (1 + Real.log r) ^ poly ≤ max M 0 := le_trans hf (le_max_left _ _)
    have hKf : K * (r * (1 + Real.log r) ^ poly) ≤ K * max M 0 :=
      mul_le_mul_of_nonneg_left hfmax hK
    have h2 : (2 : ℝ) ^ N ≤ (1 + r) ^ N :=
      pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ 1 + r) N
    have hmono : (1 + r) ^ N ≤ (1 + r) ^ (max W0 N) :=
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + r) (le_max_right _ _)
    calc
      K * r * (1 + Real.log r) ^ poly = K * (r * (1 + Real.log r) ^ poly) := by ring
      _ ≤ K * max M 0 := hKf
      _ ≤ (1 + r) ^ (max W0 N) := (hN.trans_le (h2.trans hmono)).le

variable {P : FreePath F}

/-- One power, depending only on a constant and a buffer bound, lowers every
side width of every geometry obeying those bounds. -/
theorem exists_side_width_power {Bpow : ℕ} {C : ℝ} :
    ∃ W : ℕ, ∀ {P : FreePath F} (G : AngularGeometry P),
      G.constant ≤ C → G.bufferPower ≤ Bpow →
      ∀ (sign : Bool) (j : Fin m) (u : ℝ), (G.room sign j).start < u →
        1 / ((1 + P.referenceLog j u) ^ W * P.rate j u) ≤
          (G.room sign j).sideWidth u := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt C one_lt_two
  refine ⟨Bpow + N, ?_⟩
  intro P G hC hb sign j u hu
  have href : 1 < P.referenceLog j u := G.reference_positive sign j j u hu
  have ht : (2 : ℝ) < 1 + P.referenceLog j u := by linarith
  have hrate : 0 < P.rate j u := G.rates_positive sign j u hu
  have htpos : 0 < 1 + P.referenceLog j u := by linarith
  have htn : (2 : ℝ) ^ N ≤ (1 + P.referenceLog j u) ^ N :=
    pow_le_pow_left₀ (by norm_num) ht.le N
  have hconst : G.constant < (1 + P.referenceLog j u) ^ N :=
    lt_of_lt_of_le (hC.trans_lt hN) htn
  have hbuf : (1 + P.referenceLog j u) ^ G.bufferPower ≤
      (1 + P.referenceLog j u) ^ Bpow :=
    pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + P.referenceLog j u) hb
  have hside := G.side_width_lower sign j u hu
  have hdenLower : 0 < G.constant * P.rate j u *
      (1 + P.referenceLog j u) ^ G.bufferPower :=
    mul_pos (mul_pos G.constant_positive hrate) (pow_pos htpos _)
  have hdenWant : 0 < (1 + P.referenceLog j u) ^ (Bpow + N) * P.rate j u :=
    mul_pos (pow_pos htpos _) hrate
  have hcompare :
      G.constant * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower ≤
        (1 + P.referenceLog j u) ^ (Bpow + N) * P.rate j u := by
    have hpair : G.constant * (1 + P.referenceLog j u) ^ G.bufferPower ≤
        (1 + P.referenceLog j u) ^ N * (1 + P.referenceLog j u) ^ Bpow := by
      calc
        G.constant * (1 + P.referenceLog j u) ^ G.bufferPower ≤
            (1 + P.referenceLog j u) ^ N * (1 + P.referenceLog j u) ^ G.bufferPower :=
          mul_le_mul_of_nonneg_right hconst.le (pow_nonneg htpos.le _)
        _ ≤ (1 + P.referenceLog j u) ^ N * (1 + P.referenceLog j u) ^ Bpow :=
          mul_le_mul_of_nonneg_left hbuf (pow_nonneg htpos.le _)
    calc
      G.constant * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower =
          (G.constant * (1 + P.referenceLog j u) ^ G.bufferPower) * P.rate j u := by ring
      _ ≤ ((1 + P.referenceLog j u) ^ N * (1 + P.referenceLog j u) ^ Bpow) *
            P.rate j u := mul_le_mul_of_nonneg_right hpair hrate.le
      _ = (1 + P.referenceLog j u) ^ (N + Bpow) * P.rate j u := by
        rw [← pow_add]
      _ = (1 + P.referenceLog j u) ^ (Bpow + N) * P.rate j u := by rw [Nat.add_comm]
  have hinv :
      1 / ((1 + P.referenceLog j u) ^ (Bpow + N) * P.rate j u) ≤
        1 / (G.constant * P.rate j u *
          (1 + P.referenceLog j u) ^ G.bufferPower) :=
    (one_div_le_one_div hdenWant hdenLower).mpr hcompare
  exact hinv.trans hside

/-- The collar width likewise dominates a large negative reference power. -/
theorem exists_collar_width_power (G : AngularGeometry P) :
    ∃ W : ℕ, ∀ (sign : Bool) (j : Fin m) (u : ℝ), (G.room sign j).start < u →
      1 / ((1 + P.referenceLog j u) ^ W * P.rate j u) ≤
        (G.room sign j).collarWidth u := by
  classical
  let εmin :=
    (Finset.univ : Finset (Fin m)).inf' ⟨P.smallestNode, Finset.mem_univ _⟩ G.epsilon
  have hεpos : 0 < εmin :=
    (Finset.lt_inf'_iff _).mpr fun j _hj => G.epsilon_positive j
  let K := G.constant * G.constant / εmin
  have hK : 0 ≤ K :=
    div_nonneg (mul_nonneg G.constant_positive.le G.constant_positive.le) hεpos.le
  obtain ⟨W, hW⟩ := exists_log_poly_power hK G.polylogPower
  refine ⟨W, ?_⟩
  intro sign j u hu
  have hεle : εmin ≤ G.epsilon j := Finset.inf'_le G.epsilon (Finset.mem_univ j)
  have href : 1 < P.referenceLog j u := G.reference_positive sign j j u hu
  have hrate : 0 < P.rate j u := G.rates_positive sign j u hu
  have hupper := (G.real_rate_bounds sign j j u hu).2
  set r := P.referenceLog j u
  set t := 1 + r
  have hdom : K * r * (1 + Real.log r) ^ G.polylogPower ≤ t ^ W := hW r href
  have hcancelK : εmin / G.constant * K = G.constant := by
    dsimp [K]
    have hc := G.constant_positive.ne'
    calc
      εmin / G.constant * (G.constant * G.constant / εmin) =
          (εmin * (G.constant * G.constant)) / (G.constant * εmin) := by
        rw [div_mul_div_comm]
      _ = (εmin * (G.constant * G.constant)) / (εmin * G.constant) := by
        rw [mul_comm G.constant εmin]
      _ = (G.constant * G.constant) / G.constant := by
        rw [mul_div_mul_left _ _ hεpos.ne']
      _ = G.constant := by rw [mul_div_cancel_left₀ _ hc]
  have hscaled : G.constant * r * (1 + Real.log r) ^ G.polylogPower ≤
      (εmin / G.constant) * t ^ W := by
    have hfrac : 0 ≤ εmin / G.constant := div_nonneg hεpos.le G.constant_positive.le
    calc
      G.constant * r * (1 + Real.log r) ^ G.polylogPower =
          (εmin / G.constant * K) * r * (1 + Real.log r) ^ G.polylogPower := by
        rw [hcancelK]
      _ = εmin / G.constant * (K * r * (1 + Real.log r) ^ G.polylogPower) := by ring
      _ ≤ εmin / G.constant * t ^ W := mul_le_mul_of_nonneg_left hdom hfrac
  have hrate2 : P.rate j u ≤ (εmin / G.constant) * t ^ W := hupper.trans hscaled
  have hprod : G.constant * P.rate j u ≤ εmin * t ^ W := by
    calc
      G.constant * P.rate j u ≤ G.constant * (εmin / G.constant * t ^ W) :=
        mul_le_mul_of_nonneg_left hrate2 G.constant_positive.le
      _ = (G.constant * (εmin / G.constant)) * t ^ W := by ring
      _ = εmin * t ^ W := by rw [mul_div_cancel₀ _ G.constant_positive.ne']
  have htpos : 0 < t := by linarith
  have hdiv : 1 / (t ^ W * P.rate j u) ≤ εmin / (G.constant * P.rate j u ^ 2) := by
    rw [div_le_div_iff₀ (mul_pos (pow_pos htpos W) hrate)
      (mul_pos G.constant_positive (pow_pos hrate 2))]
    calc
      1 * (G.constant * P.rate j u ^ 2) = (G.constant * P.rate j u) * P.rate j u := by ring
      _ ≤ (εmin * t ^ W) * P.rate j u := mul_le_mul_of_nonneg_right hprod hrate.le
      _ = εmin * (t ^ W * P.rate j u) := by ring
  have hεdiv : εmin / (G.constant * P.rate j u ^ 2) ≤
      G.epsilon j / (G.constant * P.rate j u ^ 2) :=
    div_le_div_of_nonneg_right hεle (mul_pos G.constant_positive (pow_pos hrate 2)).le
  exact (hdiv.trans hεdiv).trans (G.collar_width_lower sign j u hu)


end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
