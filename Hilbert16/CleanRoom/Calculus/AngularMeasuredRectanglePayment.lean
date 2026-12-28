import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumberRectangleCosts
import Hilbert16.Separation.BoundedTransfer
import Hilbert16.Separation.RectanglePayment
import Hilbert16.Separation.StripWeight
import Hilbert16.Separation.WeightedHeights
/-! # Rectangle weights paid by the original source precision

A lower bound for the product of a source's precision and its
comparison cost pays the strip weight. Each source spends its own
precision, and the bounded comparison keeps the common prefactor.
Source: 03-separation.tex:959–1053,1335–1389.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Separation

/-- The measured precision-cost product pays the strip weight without
lowering the precision of unrelated sources first. -/
theorem stripWeight_re_le_of_measured_cost {κ η slack X₀ σ rate₀ rate precision cost : ℝ} {z : ℂ}
    (hκ : 0 ≤ κ) (hη : 0 ≤ η) (hdecay : κ + η ≤ 1) (σ0 : 0 < σ)
    (rate₀0 : 0 < rate₀) (rate0 : 0 < rate) (hx : X₀ - 1 ≤ z.re)
    (transport : rate ≤ rate₀ * Real.exp (η * (z.re - X₀) + slack))
    (paid : σ * (Real.exp z.re / rate) ≤ precision * cost) :
    (stripWeight κ (X₀ - 1) (σ / Real.exp (1 + slack) * Real.exp X₀ / rate₀) z).re ≤
      precision / 2 * cost := by
  let a := σ / Real.exp (1 + slack)
  have a0 : 0 ≤ a := (div_pos σ0 (Real.exp_pos _)).le
  have cancel : a / 2 * Real.exp (1 + slack) = σ / 2 := by
    dsimp [a]
    field_simp [Real.exp_ne_zero]
  calc
    _ ≤ (a / 2 * Real.exp (1 + slack)) * (Real.exp z.re / rate) :=
      stripWeight_re_le_rate_envelope hκ hη hdecay a0 rate₀0 rate0 hx transport
    _ = (σ * (Real.exp z.re / rate)) / 2 := by rw [cancel]; ring
    _ ≤ precision / 2 * cost := by linarith only [paid]

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Spending half the original source's measured exponential cost
keeps the common prefactor on the exact proxy domain. -/
theorem norm_exp_weight_mul_proxy_source_le_of_local_payment (B : CoupledProxyFamily G)
    {i : ι} {sign : Bool} {q : Fin (G.packet i sign).sourceCount} {z : ℂ} {weight : ℂ → ℂ}
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p)
    (pay : ((G.packet i sign).source q).value z ≠ 0 →
      (weight z).re ≤ ((G.packet i sign).source q).precision / 2 * ((G.packet i sign).source q).cost z) :
    ‖Complex.exp (weight z) * ((G.packet i sign).source q).value z‖ ≤ G.commonBound := by
  let src := (G.packet i sign).source q
  by_cases active : src.value z = 0
  · change ‖Complex.exp (weight z) * src.value z‖ ≤ G.commonBound
    rw [active, mul_zero, norm_zero]
    exact G.commonBound_positive.le
  have cost : 0 < src.cost z := proxy_source_cost_positive B hz active
  have bound : ‖src.value z‖ ≤ src.prefactor * Real.exp (-src.precision * src.cost z) :=
    src.estimate z ((G.packet i sign).source_in_band q active)
      (B.far.packet_ready i z.re (B.ready i z ⟨sign, hz⟩))
  have nonpos : (weight z).re - src.precision * src.cost z ≤ 0 := by
    have nonneg := mul_nonneg src.precision_positive.le cost.le
    have payment : (weight z).re ≤ src.precision / 2 * src.cost z := pay active
    linarith only [nonneg, payment]
  change ‖Complex.exp (weight z) * src.value z‖ ≤ G.commonBound
  rw [norm_mul, Complex.norm_exp]
  calc
    _ ≤ Real.exp (weight z).re * (src.prefactor * Real.exp (-src.precision * src.cost z)) :=
      mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le
    _ = src.prefactor * Real.exp ((weight z).re - src.precision * src.cost z) := by
      rw [sub_eq_add_neg, ← neg_mul, Real.exp_add]
      ring
    _ ≤ src.prefactor * 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr nonpos) src.prefactor_positive.le
    _ ≤ G.commonBound := by simpa only [mul_one] using G.source_prefactor i sign q

/-- The exact bounded proxy comparison accepts weights paid at the
individual precision of each active term. -/
theorem exists_bounded_proxy_transfer_of_local_payment (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) :
    ∃ K : ℝ, 0 < K ∧ ∀ (i : ι) (U : Set ℂ) (weight : ℂ → ℂ) (boundary : ℝ),
      IsOpen U → Bornology.IsBounded U →
      U ⊆ B.domain i ∩ {w : ℂ | (A.test i).workingAnchor - R.backstep < w.re} →
      (∀ z ∈ closure U, B.far.threshold.Ready (A.test i).path z.re) →
      DiffContOnCl ℂ weight U →
      (∀ sign z, z ∈ U → z ∈ coupledDomain (B.narrowing i).geometry sign p →
        ∀ q : Fin (G.packet i sign).sourceCount, ((G.packet i sign).source q).value z ≠ 0 →
          (weight z).re ≤ ((G.packet i sign).source q).precision / 2 * ((G.packet i sign).source q).cost z) →
      (∀ z ∈ frontier U, ‖B.value i z‖ * Real.exp (weight z).re ≤ boundary) →
      ∀ z ∈ closure U, ‖B.value i z‖ ≤ (boundary + K) * Real.exp (-(weight z).re) := by
  obtain ⟨K, hK, transfer⟩ := exists_bounded_proxy_weighted_transfer Q B
  refine ⟨K * G.commonBound, mul_pos hK G.commonBound_positive, ?_⟩
  intro i U weight boundary opened bounded within ready smooth pay edge z hz
  exact transfer i U weight G.commonBound boundary opened bounded within ready smooth
    G.commonBound_positive.le (fun sign w hw hsign q =>
      norm_exp_weight_mul_proxy_source_le_of_local_payment B (weight := weight) (q := q)
        hsign (pay sign w hw hsign q)) edge z hz

#print axioms stripWeight_re_le_of_measured_cost
#print axioms norm_exp_weight_mul_proxy_source_le_of_local_payment
#print axioms exists_bounded_proxy_transfer_of_local_payment

end Hilbert16.CleanRoom
