import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BoundedTransfer
import Hilbert16.Separation.StripWeight
import Hilbert16.Separation.WeightedHeights
/-!
Payment of rectangle weights by actual source costs. Exponential rate
transport controls the hyperbolic-sine weight on its one-unit left
extension and throughout its forward range. The remaining half-cost
survives multiplication by the holomorphic gauge.
Source: §3, lines 983–1053.
-/

open Set Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

/-- An exponential rate-transport bound controls the rectangle weight by
the local scale divided by the local rate, including the left extension. -/
theorem stripWeight_re_le_rate_envelope {κ η slack X₀ a rate₀ rate : ℝ} {z : ℂ}
    (hκ : 0 ≤ κ) (hη : 0 ≤ η) (hdecay : κ + η ≤ 1) (ha : 0 ≤ a)
    (hrate₀ : 0 < rate₀) (hrate : 0 < rate) (hx : X₀ - 1 ≤ z.re)
    (htransport : rate ≤ rate₀ * Real.exp (η * (z.re - X₀) + slack)) :
    (stripWeight κ (X₀ - 1) (a * Real.exp X₀ / rate₀) z).re ≤
      (a / 2 * Real.exp (1 + slack)) * (Real.exp z.re / rate) := by
  have hamplitude : 0 ≤ a * Real.exp X₀ / rate₀ :=
    div_nonneg (mul_nonneg ha (Real.exp_pos _).le) hrate₀.le
  have hw := stripWeight_re_le_exp hκ hamplitude hx
  have hnonneg : 0 ≤ a * Real.exp X₀ / rate₀ / 2 *
      Real.exp (κ * (z.re - (X₀ - 1))) :=
    mul_nonneg (div_nonneg hamplitude (by norm_num)) (Real.exp_pos _).le
  have hexponent : X₀ + κ * (z.re - (X₀ - 1)) + η * (z.re - X₀) + slack ≤
      z.re + (1 + slack) := by
    have h := mul_nonneg (sub_nonneg.mpr hdecay) (sub_nonneg.mpr hx)
    nlinarith only [h, hη]
  have hproduct :
      (stripWeight κ (X₀ - 1) (a * Real.exp X₀ / rate₀) z).re * rate ≤
        (a / 2 * Real.exp (1 + slack)) * Real.exp z.re := by
    calc
      _ ≤ (a * Real.exp X₀ / rate₀ / 2 * Real.exp (κ * (z.re - (X₀ - 1)))) * rate :=
        mul_le_mul_of_nonneg_right hw hrate.le
      _ ≤ (a * Real.exp X₀ / rate₀ / 2 * Real.exp (κ * (z.re - (X₀ - 1)))) *
          (rate₀ * Real.exp (η * (z.re - X₀) + slack)) :=
        mul_le_mul_of_nonneg_left htransport hnonneg
      _ = a / 2 * Real.exp
          (X₀ + κ * (z.re - (X₀ - 1)) + η * (z.re - X₀) + slack) := by
        simp only [Real.exp_add]
        field_simp
      _ ≤ a / 2 * Real.exp (z.re + (1 + slack)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) (by positivity)
      _ = (a / 2 * Real.exp (1 + slack)) * Real.exp z.re := by rw [Real.exp_add]; ring
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hrate).mpr hproduct

/-- A target-independent small amplitude pays half of every cost with
the required scale-over-rate lower bound. -/
theorem stripWeight_re_le_half_cost {κ η slack X₀ a rate₀ rate c d cost : ℝ} {z : ℂ}
    (hκ : 0 ≤ κ) (hη : 0 ≤ η) (hdecay : κ + η ≤ 1) (ha : 0 ≤ a)
    (hrate₀ : 0 < rate₀) (hrate : 0 < rate) (hx : X₀ - 1 ≤ z.re)
    (htransport : rate ≤ rate₀ * Real.exp (η * (z.re - X₀) + slack))
    (hc : 0 ≤ c) (hsmall : a * Real.exp (1 + slack) ≤ c * d)
    (hcost : d * (Real.exp z.re / rate) ≤ cost) :
    (stripWeight κ (X₀ - 1) (a * Real.exp X₀ / rate₀) z).re ≤ c / 2 * cost := by
  have hbase : 0 ≤ Real.exp z.re / rate := div_nonneg (Real.exp_pos _).le hrate.le
  calc
    _ ≤ (a / 2 * Real.exp (1 + slack)) * (Real.exp z.re / rate) :=
      stripWeight_re_le_rate_envelope hκ hη hdecay ha hrate₀ hrate hx htransport
    _ ≤ (c * d / 2) * (Real.exp z.re / rate) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hsmall]) hbase
    _ = c / 2 * (d * (Real.exp z.re / rate)) := by ring
    _ ≤ c / 2 * cost := mul_le_mul_of_nonneg_left hcost (by positivity)

/-- One positive amplitude suffices before every target, rate and local
cost is chosen. Only the fixed precision, cost comparison and transport
slack enter its choice. -/
theorem exists_stripWeight_amplitude_for_half_cost {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (slack : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ (κ η X₀ rate₀ rate cost : ℝ) (z : ℂ),
      0 ≤ κ → 0 ≤ η → κ + η ≤ 1 → 0 < rate₀ → 0 < rate → X₀ - 1 ≤ z.re →
      rate ≤ rate₀ * Real.exp (η * (z.re - X₀) + slack) →
      d * (Real.exp z.re / rate) ≤ cost →
      (stripWeight κ (X₀ - 1) (a * Real.exp X₀ / rate₀) z).re ≤ c / 2 * cost := by
  let a := c * d / Real.exp (1 + slack)
  have ha : 0 < a := div_pos (mul_pos hc hd) (Real.exp_pos _)
  refine ⟨a, ha, ?_⟩
  intro κ η X₀ rate₀ rate cost z hκ hη hdecay hrate₀ hrate hx htransport hcost
  apply stripWeight_re_le_half_cost hκ hη hdecay ha.le hrate₀ hrate hx htransport hc.le ?_ hcost
  exact le_of_eq (div_mul_cancel₀ _ (Real.exp_ne_zero _))

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Paying half the actual source cost preserves its negative remaining
half after weighting, including zero source values. -/
theorem norm_exp_weight_mul_proxy_source_le_half_cost (B : CoupledProxyFamily G)
    {i : ι} {sign : Bool} {q : Fin (G.packet i sign).sourceCount} {z : ℂ} {weight : ℂ → ℂ}
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p)
    (hpayment : ((G.packet i sign).source q).value z ≠ 0 →
      (weight z).re ≤ G.sourcePrecision / 2 * ((G.packet i sign).source q).cost z) :
    ‖Complex.exp (weight z) * ((G.packet i sign).source q).value z‖ ≤
      G.commonBound * Real.exp (-(G.sourcePrecision / 2) * ((G.packet i sign).source q).cost z) := by
  by_cases hactive : ((G.packet i sign).source q).value z = 0
  · rw [hactive, mul_zero, norm_zero]
    exact mul_nonneg G.commonBound_positive.le (Real.exp_pos _).le
  · have hsource := norm_proxy_source_le_precision B le_rfl hz hactive
    rw [norm_mul, Complex.norm_exp]
    calc
      _ ≤ Real.exp (weight z).re *
          (G.commonBound * Real.exp (-G.sourcePrecision * ((G.packet i sign).source q).cost z)) :=
        mul_le_mul_of_nonneg_left hsource (Real.exp_pos _).le
      _ = G.commonBound * Real.exp
          ((weight z).re - G.sourcePrecision * ((G.packet i sign).source q).cost z) := by
        simp only [sub_eq_add_neg, neg_mul, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [hpayment hactive])) G.commonBound_positive.le

/-- The paid actual source has the original common prefactor as a
uniform bound; cost positivity comes from the actual proxy readiness. -/
theorem norm_exp_weight_mul_proxy_source_le_commonBound (B : CoupledProxyFamily G)
    {i : ι} {sign : Bool} {q : Fin (G.packet i sign).sourceCount} {z : ℂ} {weight : ℂ → ℂ}
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p)
    (hpayment : ((G.packet i sign).source q).value z ≠ 0 →
      (weight z).re ≤ G.sourcePrecision / 2 * ((G.packet i sign).source q).cost z) :
    ‖Complex.exp (weight z) * ((G.packet i sign).source q).value z‖ ≤ G.commonBound := by
  by_cases hactive : ((G.packet i sign).source q).value z = 0
  · simpa only [hactive, mul_zero, norm_zero] using G.commonBound_positive.le
  · have hcost := proxy_source_cost_positive B hz hactive
    have hexp : Real.exp (-(G.sourcePrecision / 2) * ((G.packet i sign).source q).cost z) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [G.sourcePrecision_positive, hcost])
    exact (norm_exp_weight_mul_proxy_source_le_half_cost B hz hpayment).trans
      ((mul_le_mul_of_nonneg_left hexp G.commonBound_positive.le).trans_eq (mul_one _))

/-- Once the rectangle weight is paid by active source costs, the actual
bounded-domain transfer has one common additive constant, independent of
the member, domain, target and weight. -/
theorem exists_bounded_proxy_transfer_of_cost_payment (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) :
    ∃ K : ℝ, 0 < K ∧ ∀ (i : ι) (U : Set ℂ) (weight : ℂ → ℂ) (boundary : ℝ),
      IsOpen U → Bornology.IsBounded U →
      U ⊆ B.domain i ∩ {w : ℂ | (A.test i).workingAnchor - R.backstep < w.re} →
      (∀ z ∈ closure U, B.far.threshold.Ready (A.test i).path z.re) →
      DiffContOnCl ℂ weight U →
      (∀ sign z, z ∈ U → z ∈ coupledDomain (B.narrowing i).geometry sign p →
        ∀ q : Fin (G.packet i sign).sourceCount, ((G.packet i sign).source q).value z ≠ 0 →
          (weight z).re ≤ G.sourcePrecision / 2 * ((G.packet i sign).source q).cost z) →
      (∀ z ∈ frontier U, ‖B.value i z‖ * Real.exp (weight z).re ≤ boundary) →
      ∀ z ∈ closure U, ‖B.value i z‖ ≤ (boundary + K) * Real.exp (-(weight z).re) := by
  obtain ⟨K, hK, htransfer⟩ := exists_bounded_proxy_weighted_transfer Q B
  refine ⟨K * G.commonBound, mul_pos hK G.commonBound_positive, ?_⟩
  intro i U weight boundary hU hbounded hadmit hcready hw hpayment hfrontier z hz
  exact htransfer i U weight G.commonBound boundary hU hbounded hadmit hcready hw
    G.commonBound_positive.le (fun sign w hw hsign q =>
      norm_exp_weight_mul_proxy_source_le_commonBound B
        (weight := weight) (q := q)
        hsign (hpayment sign w hw hsign q))
    hfrontier z hz

/-- The paid rectangle transfer requires only original cost comparisons
at active sources. The remaining half-cost supplies the common correction
constant, and the target retains a fixed fraction of the amplitude. -/
theorem exists_bounded_proxy_rectangle_transfer_of_cost_payment
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) :
    ∃ K : ℝ, 0 < K ∧ ∀ (i : ι) (U : Set ℂ) (φ : ℂ → ℂ)
      (κ left amplitude θ boundary : ℝ),
      IsOpen U → Bornology.IsBounded U →
      U ⊆ B.domain i ∩ {w : ℂ | (A.test i).workingAnchor - R.backstep < w.re} →
      (∀ z ∈ closure U, B.far.threshold.Ready (A.test i).path z.re) →
      DiffContOnCl ℂ φ U →
      0 < κ → 0 ≤ amplitude → θ < Real.pi / 2 → 0 ≤ boundary →
      (∀ sign z, z ∈ U → z ∈ coupledDomain (B.narrowing i).geometry sign p →
        ∀ q : Fin (G.packet i sign).sourceCount, ((G.packet i sign).source q).value z ≠ 0 →
          (stripWeight κ left amplitude (φ z)).re ≤
            G.sourcePrecision / 2 * ((G.packet i sign).source q).cost z) →
      (∀ z ∈ frontier U, ‖B.value i z‖ *
        Real.exp (stripWeight κ left amplitude (φ z)).re ≤ boundary) →
      ∀ z ∈ closure U, (φ z).re = left + 1 → |κ * (φ z).im| ≤ θ →
        ‖B.value i z‖ ≤ (boundary + K) *
          Real.exp (-(amplitude * Real.sinh κ * Real.cos θ)) := by
  obtain ⟨K, hK, htransfer⟩ := exists_bounded_proxy_rectangle_transfer Q B
  refine ⟨K * G.commonBound, mul_pos hK G.commonBound_positive, ?_⟩
  intro i U φ κ left amplitude θ boundary hU hbounded hadmit hcready hφ
    hκ ha hθ hboundary hpayment hfrontier z hz hx hy
  exact htransfer i U φ κ left amplitude θ G.commonBound boundary hU hbounded hadmit hcready hφ
    hκ ha hθ G.commonBound_positive.le hboundary (fun sign w hw hsign q =>
      norm_exp_weight_mul_proxy_source_le_commonBound B
        (weight := fun w => stripWeight κ left amplitude (φ w)) (q := q)
        hsign (hpayment sign w hw hsign q))
    hfrontier z hz hx hy

end Hilbert16.Separation

#print axioms Hilbert16.Separation.stripWeight_re_le_rate_envelope
#print axioms Hilbert16.Separation.stripWeight_re_le_half_cost
#print axioms Hilbert16.Separation.exists_stripWeight_amplitude_for_half_cost
#print axioms Hilbert16.Separation.norm_exp_weight_mul_proxy_source_le_half_cost
#print axioms Hilbert16.Separation.norm_exp_weight_mul_proxy_source_le_commonBound
#print axioms Hilbert16.Separation.exists_bounded_proxy_transfer_of_cost_payment
#print axioms Hilbert16.Separation.exists_bounded_proxy_rectangle_transfer_of_cost_payment
