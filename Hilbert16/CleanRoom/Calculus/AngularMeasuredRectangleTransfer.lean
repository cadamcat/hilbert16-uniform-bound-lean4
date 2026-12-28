import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMeasuredRectanglePayment
import Hilbert16.CleanRoom.Calculus.AngularRectangleMeasuredCosts
import Hilbert16.CleanRoom.Calculus.NumberRectangleCosts
import Hilbert16.Separation.BoundedTransfer
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Separation.Pending.AdmissibleTubeGeometry
import Hilbert16.Separation.PrecedingTubeAdmissible
import Hilbert16.Separation.RateTransport
import Hilbert16.Separation.StripWeight
/-! # The rectangle correction from measured source costs

The angle and measured constants fix the weight amplitude. Additional
sources with larger cost scales change only the readiness threshold.
The weight and bounds are evaluated on the original proxy and sources.
Source: 03-separation.tex:959–1053,1335–1389.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Separation

open private precedingProxyCost from Hilbert16.CleanRoom.Calculus.AngularRectangleMeasuredCosts

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The measured source costs give a positive rectangle amplitude fixed
by the prescribed product floor and angle. -/
theorem exists_preceding_rectangle_paid_measured_sources
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {W ε σ elow : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W)
    (σ0 : 0 < σ) (elow0 : 0 < elow) (angles : ∀ i j, j < p → elow ≤ (A.test i).geometry.epsilon j)
    (paid : ∀ i sign (hp : 0 < p.val) q z, ((G.packet i sign).source q).value z ≠ 0 →
      CriticalRectangleSource G hp i sign q z →
      σ ≤ ((G.packet i sign).source q).precision * ((G.packet i sign).source q).costLower) :
    ∃ (a : ℝ), a = σ * min (Real.exp (-ε)) (smallReferenceCost 1 elow * Real.exp (-ε)) /
      Real.exp (1 + (1 : ℝ) / 4 * (2 + 0 + ε)) ∧ 0 < a ∧
    ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount)
        (t u₀ κ : ℝ) (z : ℂ),
        (A.test i).geometry.commonStart < t → far.threshold.Ready (A.test i).path t →
        t ≤ u₀ → t ≤ z.re → 0 ≤ κ → κ ≤ 3 / 4 →
        z ∈ coupledDomain (B.narrowing i).geometry sign p →
        PrecedingTubeAdmissible A p i hp →
        (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        let X₀ := (A.test i).path.referenceLog (previousLevel p hp) u₀
        let weight := stripWeight κ (X₀ - 1)
          (a * Real.exp X₀ / (A.test i).path.rate (previousLevel p hp) u₀)
          (B.logarithm i (previousLevel p hp) z)
        X₀ - 1 ≤ (B.logarithm i (previousLevel p hp) z).re →
        (((G.packet i sign).source q).value z ≠ 0 →
          weight.re ≤ ((G.packet i sign).source q).precision / 2 * ((G.packet i sign).source q).cost z) ∧
        ‖Complex.exp weight * ((G.packet i sign).source q).value z‖ ≤ G.commonBound := by
  obtain ⟨d, d_eq, d0, costFar, Mc, Mc0, Mc64, ready0, measured⟩ :=
    exists_preceding_proxy_measured_cost Q B base hW hε hεW σ0 elow0 angles paid
  obtain ⟨geometryFar, Mg, _, _, readyCost, geometry⟩ :=
    exists_preceding_tube_geometry_of_admissible B Q costFar hW hε hεW
  obtain ⟨far, readyGeometry, transport⟩ :=
    exists_coupled_rectangle_rate_transport_threshold geometryFar (η := (1 : ℝ) / 4) (by norm_num)
  let slack := (1 : ℝ) / 4 * (2 + 0 + ε)
  let a := d / Real.exp (1 + slack)
  let M := max Mc Mg
  refine ⟨a, by rw [show a = d / Real.exp (1 + slack) from rfl, d_eq], div_pos d0 (Real.exp_pos _),
    far, M, Mc0.trans_le (le_max_left _ _), Mc64.trans (le_max_left _ _), ?_, ?_⟩
  · intro i u h
    exact ready0 i u (readyCost i u (readyGeometry i u h))
  intro i sign hp q t u₀ κ z ht readyT htu₀ htz hκ hκsmall hz tube start ready margin slope height
  dsimp only
  intro hx
  have atGeometry := readyGeometry i z.re ready
  have coord := geometry i hp z tube start atGeometry margin ((le_max_right _ _).trans slope) height
  have error : |(A.test i).path.referenceLog (previousLevel p hp) z.re -
      (B.logarithm i (previousLevel p hp) z).re| ≤ ε := by
    rw [abs_sub_comm]
    exact coord.2.1
  have rate := rate_pos_of_proxy_mem B (previousLevel p hp) ⟨sign, hz⟩
  have rate₀ : 0 < (A.test i).path.rate (previousLevel p hp) u₀ :=
    (A.test i).geometry.rates_positive true (previousLevel p hp) u₀
      ((far.room_ready i t ht readyT true (previousLevel p hp)).trans_le htu₀)
  have comparison := transport i t ht readyT (previousLevel p hp) u₀ z.re
    ((A.test i).path.referenceLog (previousLevel p hp) u₀)
    (B.logarithm i (previousLevel p hp) z).re 0 ε htu₀ htz hx (by simp) error
  have payment (active : ((G.packet i sign).source q).value z ≠ 0) :=
    stripWeight_re_le_of_measured_cost hκ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by linarith)
      d0 rate₀ rate hx comparison
      (measured i sign hp q z hz tube start (readyCost i z.re atGeometry) margin
        ((le_max_left _ _).trans slope) height active)
  let X₀ := (A.test i).path.referenceLog (previousLevel p hp) u₀
  let weight (w : ℂ) := stripWeight κ (X₀ - 1)
    (a * Real.exp X₀ / (A.test i).path.rate (previousLevel p hp) u₀)
    (B.logarithm i (previousLevel p hp) w)
  exact ⟨payment, norm_exp_weight_mul_proxy_source_le_of_local_payment (weight := weight) (q := q) B hz payment⟩

/-- The bounded rectangle comparison reads that same local payment and
retains the fixed fraction of the amplitude at its target. -/
theorem exists_bounded_proxy_rectangle_transfer_of_local_payment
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
            ((G.packet i sign).source q).precision / 2 * ((G.packet i sign).source q).cost z) →
      (∀ z ∈ frontier U, ‖B.value i z‖ *
        Real.exp (stripWeight κ left amplitude (φ z)).re ≤ boundary) →
      ∀ z ∈ closure U, (φ z).re = left + 1 → |κ * (φ z).im| ≤ θ →
        ‖B.value i z‖ ≤ (boundary + K) *
          Real.exp (-(amplitude * Real.sinh κ * Real.cos θ)) := by
  obtain ⟨K, hK, transfer⟩ := exists_bounded_proxy_rectangle_transfer Q B
  refine ⟨K * G.commonBound, mul_pos hK G.commonBound_positive, ?_⟩
  intro i U φ κ left amplitude θ boundary opened bounded within ready smooth
    hκ ha hθ hboundary payment edge z hz real phase
  exact transfer i U φ κ left amplitude θ G.commonBound boundary opened bounded within ready smooth
    hκ ha hθ G.commonBound_positive.le hboundary (fun sign w hw hsign q =>
      norm_exp_weight_mul_proxy_source_le_of_local_payment B
        (weight := fun w => stripWeight κ left amplitude (φ w)) (q := q)
        hsign (payment sign w hw hsign q)) edge z hz real phase

#print axioms exists_preceding_rectangle_paid_measured_sources
#print axioms exists_bounded_proxy_rectangle_transfer_of_local_payment

end Hilbert16.CleanRoom
