import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.JoinEnvelope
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

namespace Hilbert16.RootTargets

open Set
open Hilbert16.Blueprint
open Hilbert16.Separation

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

/-- One power, depending only on a constant, a polylogarithm and a positive
epsilon lower bound, lowers every collar width of every geometry obeying
those bounds. -/
theorem exists_collar_width_power_uniform {C ε0 : ℝ} {Ppow : ℕ}
    (hC : 0 < C) (hε : 0 < ε0) :
    ∃ W : ℕ, ∀ {P : FreePath F} (G : AngularGeometry P),
      G.constant ≤ C → G.polylogPower ≤ Ppow → (∀ j, ε0 ≤ G.epsilon j) →
      ∀ (sign : Bool) (j : Fin m) (u : ℝ), (G.room sign j).start < u →
        1 / ((1 + P.referenceLog j u) ^ W * P.rate j u) ≤
          (G.room sign j).collarWidth u := by
  let K := C * C / ε0
  have hK : 0 ≤ K := div_nonneg (mul_nonneg hC.le hC.le) hε.le
  obtain ⟨W, hW⟩ := exists_log_poly_power hK Ppow
  refine ⟨W, ?_⟩
  intro P G hconst hpoly hεle sign j u hu
  have href : 1 < P.referenceLog j u := G.reference_positive sign j j u hu
  have hr0 : 0 < P.referenceLog j u := by linarith
  have hrate : 0 < P.rate j u := G.rates_positive sign j u hu
  have hupper := (G.real_rate_bounds sign j j u hu).2
  set r := P.referenceLog j u
  set t := 1 + r
  have hlog0 : 0 ≤ Real.log r := Real.log_nonneg href.le
  have hlog1 : (1 : ℝ) ≤ 1 + Real.log r := by linarith
  have hpow : (1 + Real.log r) ^ G.polylogPower ≤ (1 + Real.log r) ^ Ppow :=
    pow_le_pow_right₀ hlog1 hpoly
  have hdom : K * r * (1 + Real.log r) ^ Ppow ≤ t ^ W := hW r href
  have hnn : 0 ≤ r * (1 + Real.log r) ^ G.polylogPower :=
    mul_nonneg hr0.le (pow_nonneg (by linarith) _)
  have hconstPow : G.constant * r * (1 + Real.log r) ^ G.polylogPower ≤
      C * r * (1 + Real.log r) ^ G.polylogPower := by
    calc
      G.constant * r * (1 + Real.log r) ^ G.polylogPower =
          G.constant * (r * (1 + Real.log r) ^ G.polylogPower) := by ring
      _ ≤ C * (r * (1 + Real.log r) ^ G.polylogPower) :=
        mul_le_mul_of_nonneg_right hconst hnn
      _ = C * r * (1 + Real.log r) ^ G.polylogPower := by ring
  have hnnC : 0 ≤ C * r := mul_nonneg hC.le hr0.le
  have hpolyPow : C * r * (1 + Real.log r) ^ G.polylogPower ≤
      C * r * (1 + Real.log r) ^ Ppow := by
    calc
      C * r * (1 + Real.log r) ^ G.polylogPower =
          (C * r) * (1 + Real.log r) ^ G.polylogPower := by ring
      _ ≤ (C * r) * (1 + Real.log r) ^ Ppow :=
        mul_le_mul_of_nonneg_left hpow hnnC
      _ = C * r * (1 + Real.log r) ^ Ppow := by ring
  have hrateC : P.rate j u ≤ C * r * (1 + Real.log r) ^ Ppow :=
    (hupper.trans hconstPow).trans hpolyPow
  have hcancelK : ε0 / C * K = C := by
    dsimp [K]
    calc
      ε0 / C * (C * C / ε0) = (ε0 * (C * C)) / (C * ε0) := by rw [div_mul_div_comm]
      _ = (ε0 * (C * C)) / (ε0 * C) := by rw [mul_comm C ε0]
      _ = (C * C) / C := by rw [mul_div_mul_left _ _ hε.ne']
      _ = C := by rw [mul_div_cancel_left₀ _ hC.ne']
  have hscaled : C * r * (1 + Real.log r) ^ Ppow ≤ (ε0 / C) * t ^ W := by
    have hfrac : 0 ≤ ε0 / C := div_nonneg hε.le hC.le
    calc
      C * r * (1 + Real.log r) ^ Ppow =
          (ε0 / C * K) * r * (1 + Real.log r) ^ Ppow := by rw [hcancelK]
      _ = ε0 / C * (K * r * (1 + Real.log r) ^ Ppow) := by ring
      _ ≤ ε0 / C * t ^ W := mul_le_mul_of_nonneg_left hdom hfrac
  have hrate2 : P.rate j u ≤ (ε0 / C) * t ^ W := hrateC.trans hscaled
  have hprod : G.constant * P.rate j u ≤ ε0 * t ^ W := by
    calc
      G.constant * P.rate j u ≤ C * P.rate j u :=
        mul_le_mul_of_nonneg_right hconst hrate.le
      _ ≤ C * ((ε0 / C) * t ^ W) := mul_le_mul_of_nonneg_left hrate2 hC.le
      _ = (C * (ε0 / C)) * t ^ W := by ring
      _ = ε0 * t ^ W := by rw [mul_div_cancel₀ _ hC.ne']
  have htpos : 0 < t := by linarith
  have hdiv : 1 / (t ^ W * P.rate j u) ≤ ε0 / (G.constant * P.rate j u ^ 2) := by
    rw [div_le_div_iff₀ (mul_pos (pow_pos htpos W) hrate)
      (mul_pos G.constant_positive (pow_pos hrate 2))]
    calc
      1 * (G.constant * P.rate j u ^ 2) = (G.constant * P.rate j u) * P.rate j u := by ring
      _ ≤ (ε0 * t ^ W) * P.rate j u := mul_le_mul_of_nonneg_right hprod hrate.le
      _ = ε0 * (t ^ W * P.rate j u) := by ring
  have hεdiv : ε0 / (G.constant * P.rate j u ^ 2) ≤
      G.epsilon j / (G.constant * P.rate j u ^ 2) :=
    div_le_div_of_nonneg_right (hεle j)
      (mul_pos G.constant_positive (pow_pos hrate 2)).le
  exact (hdiv.trans hεdiv).trans (G.collar_width_lower sign j u hu)

/-- A larger reference power only shrinks the reciprocal width bound. -/
theorem one_div_reference_antitone {j : Fin m} {u : ℝ} {W₀ W₁ : ℕ}
    (hbase : (1 : ℝ) ≤ 1 + P.referenceLog j u) (hrate : 0 < P.rate j u)
    (hle : W₀ ≤ W₁) {bound : ℝ}
    (hlow : 1 / ((1 + P.referenceLog j u) ^ W₀ * P.rate j u) ≤ bound) :
    1 / ((1 + P.referenceLog j u) ^ W₁ * P.rate j u) ≤ bound := by
  have hpow : (1 + P.referenceLog j u) ^ W₀ ≤ (1 + P.referenceLog j u) ^ W₁ :=
    pow_le_pow_right₀ hbase hle
  have hden : (1 + P.referenceLog j u) ^ W₀ * P.rate j u ≤
      (1 + P.referenceLog j u) ^ W₁ * P.rate j u :=
    mul_le_mul_of_nonneg_right hpow hrate.le
  have hpos₀ : 0 < (1 + P.referenceLog j u) ^ W₀ * P.rate j u :=
    mul_pos (pow_pos (by linarith) W₀) hrate
  have hpos₁ : 0 < (1 + P.referenceLog j u) ^ W₁ * P.rate j u :=
    mul_pos (pow_pos (by linarith) W₁) hrate
  exact ((one_div_le_one_div hpos₁ hpos₀).mpr hden).trans hlow

variable {Tag : Type} {n : ℕ} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}

/-- A higher numerical threshold, using only the family's comparison
expressions, is ready only after this member's common start. -/
theorem exists_member_room_ready_threshold {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι) (base : RateThreshold m)
    (hbase : ∀ e ∈ base.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ u, H.Ready (A.test i).path u → base.Ready (A.test i).path u) ∧
      (∀ u, (A.test i).path.start < u → H.Ready (A.test i).path u →
        ∀ sign j, ((A.test i).geometry.room sign j).start < u) := by
  let P := (A.test i).path
  let G := (A.test i).geometry
  let j0 := P.smallestNode
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (((P.referenceLog_smooth j0).continuous.continuousOn) :
      ContinuousOn (P.referenceLog j0) (Icc P.start G.commonStart))
  let level := M + 1
  let H := raiseComparisonThreshold base A.threshold level
  refine ⟨H, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hbase e he
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
      exact ⟨t, ht, rfl⟩
  · intro u hu
    exact raiseComparisonThreshold_ready_base hu
  · intro u hstart hready sign j
    rw [G.common_start]
    by_contra hle
    have huI : u ∈ Icc P.start G.commonStart := ⟨hstart.le, le_of_not_gt hle⟩
    have hlogle : P.referenceLog j0 u ≤ M := hM (mem_image_of_mem _ huI)
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons j0
    have hlevel := raiseComparisonThreshold_level hready he
    rw [hexpr] at hlevel
    change level ≤ P.referenceLog j0 u at hlevel
    linarith

/-- A higher numerical threshold, using only the family's comparison
expressions, is ready only after every member's common start, once the
smallest reference logarithm is bounded on each compact initial interval. -/
theorem exists_family_room_ready_threshold {ι : Type}
    (A : ControlledPacketTests F b R ι) (base : RateThreshold m)
    (hbase : ∀ e ∈ base.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (M : ℝ)
    (hbound : ∀ i u,
      u ∈ Ioc (A.test i).path.start (A.test i).geometry.commonStart →
      (A.test i).path.referenceLog (A.test i).path.smallestNode u ≤ M) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ i u, H.Ready (A.test i).path u → base.Ready (A.test i).path u) ∧
      (∀ i u, (A.test i).path.start < u → H.Ready (A.test i).path u →
        ∀ sign j, ((A.test i).geometry.room sign j).start < u) := by
  let level := M + 1
  let H := raiseComparisonThreshold base A.threshold level
  refine ⟨H, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hbase e he
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
      exact ⟨t, ht, rfl⟩
  · intro i u hu
    exact raiseComparisonThreshold_ready_base hu
  · intro i u hstart hready sign j
    rw [(A.test i).geometry.common_start]
    by_contra hle
    have huI : u ∈ Ioc (A.test i).path.start (A.test i).geometry.commonStart :=
      ⟨hstart, le_of_not_gt hle⟩
    have hlogle := hbound i u huI
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (A.test i).path.smallestNode
    have hlevel := raiseComparisonThreshold_level hready he
    rw [hexpr] at hlevel
    change level ≤ (A.test i).path.referenceLog (A.test i).path.smallestNode u at hlevel
    linarith

/-- One raised threshold forces this member past its common start, and one
reference power then bounds both the side width and the collar width. -/
theorem exists_ready_member_widths {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι) :
    ∃ (H : RateThreshold m) (W : ℕ),
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ u, (A.test i).path.start < u → H.Ready (A.test i).path u →
        ∀ sign j, ((A.test i).geometry.room sign j).start < u) ∧
      (∀ u, (A.test i).path.start < u → H.Ready (A.test i).path u →
        ∀ sign j,
          1 / ((1 + (A.test i).path.referenceLog j u) ^ W *
              (A.test i).path.rate j u) ≤
            ((A.test i).geometry.room sign j).sideWidth u ∧
          1 / ((1 + (A.test i).path.referenceLog j u) ^ W *
              (A.test i).path.rate j u) ≤
            ((A.test i).geometry.room sign j).collarWidth u) := by
  obtain ⟨H, hExpr, _, hReady⟩ :=
    exists_member_room_ready_threshold A i A.threshold fun e he => ⟨e, he, rfl⟩
  let G := (A.test i).geometry
  obtain ⟨Ws, hWs⟩ :=
    exists_side_width_power (F := F) (Bpow := G.bufferPower) (C := G.constant)
  obtain ⟨Wc, hWc⟩ := exists_collar_width_power G
  refine ⟨H, max Ws Wc, hExpr, hReady, ?_⟩
  intro u hstart hH sign j
  have hroom : (G.room sign j).start < u := hReady u hstart hH sign j
  have hside := hWs G (le_refl _) (le_refl _) sign j u hroom
  have hcollar := hWc sign j u hroom
  have href : 1 < (A.test i).path.referenceLog j u :=
    G.reference_positive sign j j u hroom
  have hbase : (1 : ℝ) ≤ 1 + (A.test i).path.referenceLog j u := by linarith
  have hrate : 0 < (A.test i).path.rate j u := G.rates_positive sign j u hroom
  exact ⟨one_div_reference_antitone (P := (A.test i).path) hbase hrate
      (le_max_left _ _) hside,
    one_div_reference_antitone (P := (A.test i).path) hbase hrate
      (le_max_right _ _) hcollar⟩

#print axioms exists_log_poly_power
#print axioms exists_side_width_power
#print axioms exists_collar_width_power
#print axioms exists_collar_width_power_uniform
#print axioms one_div_reference_antitone
#print axioms exists_member_room_ready_threshold
#print axioms exists_family_room_ready_threshold
#print axioms exists_ready_member_widths

end Hilbert16.RootTargets
