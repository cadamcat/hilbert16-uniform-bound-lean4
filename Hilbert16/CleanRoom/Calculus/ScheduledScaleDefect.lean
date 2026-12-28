import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledJetDefect
import Hilbert16.CleanRoom.Calculus.ScheduledLogDefect
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Separation.DefectPropagation
import Hilbert16.Separation.RateDefects
/-! # The uniform defect of every retained scale

Use the largest retained logarithm to pay the whole triangular
recursion. One further power permits exponentiating the logarithm
and one power remains to give the integrable estimate.
Source: `03-separation.tex:174–205,315–411,435–481`,
`04-calculus.tex:95–109,141–158,407–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

set_option maxHeartbeats 1500000 in
theorem scaleDefectBound {P : FreePath F} (G : AngularGeometry P)
    {s : Bool} {j r : Fin m} {z : ℂ} (hit : z ∈ (G.room s j).domain) (later : j ≤ r)
    (large : 0 ≤ ((G.determination s j).logarithm j z).re)
    {M : ℝ} (pos : 0 < M)
    (bound : ∀ l, j ≤ l → ∀ i,
      Real.exp (((m : ℝ) + 2) * ((G.determination s j).logarithm l z).re) *
        ‖pathDefect (fun w => (G.determination s j).background w i) z‖ ≤ M) :
    Real.exp ((G.determination s j).logarithm j z).re *
      ‖pathDefect ((G.determination s j).scale r) z‖ ≤
        (1 + flagCoefficientNormSum F) ^ m * ((m + 1 : ℝ) * M) := by
  let L (l : Fin m) := ((G.determination s j).logarithm l z).re
  let I := Finset.univ.filter (j ≤ ·)
  have hj : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  obtain ⟨l, hl, top⟩ := Finset.exists_max_image I L ⟨j, hj⟩
  let Z := Real.exp (L l)
  have Z1 : 1 ≤ Z := Real.one_le_exp (large.trans (top j hj))
  have Z0 : 0 ≤ Z := zero_le_one.trans Z1
  have scale (i : Fin m) (hi : j ≤ i) : ‖(G.determination s j).scale i z‖ ≤ Z := by
    rw [BandDetermination.scale, Complex.norm_exp]
    exact Real.exp_le_exp.mpr (top i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
  let K := flagCoefficientNormSum F
  have K0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have loss : (1 + K * Z) ^ (m - r.val) ≤ (1 + K) ^ m * Z ^ m := by
    rw [← mul_pow]
    exact (pow_le_pow_right₀ (le_add_of_nonneg_right (mul_nonneg K0 Z0)) (Nat.sub_le m r.val)).trans
      (pow_le_pow_left₀ (by positivity) (by nlinarith) m)
  let W := backgroundDefectMass G s j j z
  have W0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have total : Z ^ (m + 2) * W ≤ (m + 1 : ℝ) * M := by
    have single (i : Fin m) : Z ^ (m + 2) * ‖pathDefect (fun w => (G.determination s j).background w i) z‖ ≤ M := by
      unfold Z
      rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_ofNat]
      exact bound l (Finset.mem_filter.mp hl).2 i
    unfold W backgroundDefectMass
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun i _ => single i)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have count : I.card ≤ m := (Finset.card_le_univ I).trans_eq (Fintype.card_fin m)
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr count).trans (le_add_of_nonneg_right zero_le_one)) pos.le
  have defect := band_logarithm_defect_le_polynomial G hit Z0 (fun i h => scale i h.le) r later
  rw [band_scale_defect G hit r, norm_mul]
  calc
    _ ≤ Z * (Z * (W * ((1 + K) ^ m * Z ^ m))) :=
      mul_le_mul (Real.exp_le_exp.mpr (top j hj)) (mul_le_mul (scale r later)
        (defect.trans (mul_le_mul_of_nonneg_left loss W0)) (norm_nonneg _) Z0) (by positivity) Z0
    _ = (1 + K) ^ m * (Z ^ (m + 2) * W) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left total (by positivity)

set_option maxHeartbeats 1800000 in
theorem scaleDefectEstimate (B : DifferentiatedPacketBounds A E) (rates : CommonFar A A.threshold)
    (empty : [] ∈ R.derivatives) :
    ∃ (H : RateThreshold m) (K : ℝ), CommonFar A H ∧ 0 < K ∧
      ∀ i s j r, j ≤ r → ∀ z ∈ ((A.test i).geometry.room s j).belowSide,
        H.Ready (A.test i).path z.re →
        ‖pathDefect (((A.test i).geometry.determination s j).scale r) z‖ ≤ K * Real.exp (-z.re) := by
  obtain ⟨H, M, common, pos, base, price⟩ := jetDefectEstimate B rates (D := (m : ℝ) + 2) (by positivity)
  obtain ⟨N, named, time⟩ := bandClockThreshold A 0
  have mass : 0 ≤ flagCoefficientNormSum F := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨⟨H.comparisons ++ N.comparisons⟩, (1 + flagCoefficientNormSum F) ^ m * ((m + 1 : ℝ) * M),
    common.append named, by positivity, ?_⟩
  intro i s j r later z hit ready
  obtain ⟨rh, rn⟩ := (RateThreshold.ready_append H N).mp ready
  let T := A.test i
  have clock := time i z.re (T.geometry.commonStart_lt_of_mem_room hit.1) rn
  apply clock.decay hit.1 (norm_nonneg _)
  apply scaleDefectBound T.geometry hit.1 later (clock.nonnegative.trans (clock.real_le_log hit.1)) pos
  intro l hl a
  have same : (fun v => (T.geometry.determination s j).background v a) =ᶠ[𝓝 z]
      ((E i).background s j a).jet [] := by
    filter_upwards [(bandRoom_domain_isOpen _).mem_nhds hit.1] with v hv
    exact ((E i).background_identity s j a v hv).symm
  rw [pathDefect_congr same]
  exact price i s j (.background s j a) (Or.inr (Or.inl ⟨a, rfl⟩)) [] empty l hl z
    ⟨⟨hit, T.cut_le_re_of_mem_room hit.1, base i _ rh⟩, trivial⟩ rh

#print axioms scaleDefectBound
#print axioms scaleDefectEstimate

end Hilbert16.CleanRoom.Route
