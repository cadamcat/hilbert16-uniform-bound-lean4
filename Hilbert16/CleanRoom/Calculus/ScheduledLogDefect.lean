import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledJetDefect
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.Separation.DefectPropagation
import Hilbert16.Separation.RateDefects
/-! # The correction of a band logarithm

Use the largest retained real logarithm at the point. The triangular
estimate loses at most one scale factor per node, all paid by the
background source estimate. No comparisons between the complex
scales at different determinations are needed.
Source: `03-separation.tex:337–415,435–499`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

private theorem logDefectBound {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j : Fin m} {z : ℂ} (room : z ∈ (G.room sign j).domain)
    (large : 0 ≤ ((G.determination sign j).logarithm j z).re)
    {M : ℝ} (pos : 0 < M)
    (bound : ∀ l, j ≤ l → ∀ r,
      Real.exp (((m : ℝ) + 1) * ((G.determination sign j).logarithm l z).re) *
        ‖pathDefect (fun w => (G.determination sign j).background w r) z‖ ≤ M) :
    Real.exp ((G.determination sign j).logarithm j z).re *
      ‖pathDefect ((G.determination sign j).logarithm j) z‖ ≤
        (1 + flagCoefficientNormSum F) ^ m * ((m + 1 : ℝ) * M) := by
  let f (l : Fin m) := ((G.determination sign j).logarithm l z).re
  let I := Finset.univ.filter (j ≤ ·)
  have hj : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  obtain ⟨l, hl, maxLog⟩ := Finset.exists_max_image I f ⟨j, hj⟩
  let Z := Real.exp (f l)
  have Z1 : 1 ≤ Z := Real.one_le_exp (large.trans (maxLog j hj))
  have Z0 : 0 ≤ Z := zero_le_one.trans Z1
  have scale (r : Fin m) (hr : j < r) : ‖(G.determination sign j).scale r z‖ ≤ Z := by
    rw [BandDetermination.scale, Complex.norm_exp]
    exact Real.exp_le_exp.mpr (maxLog r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.le⟩))
  let K := flagCoefficientNormSum F
  have K0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have loss : (1 + K * Z) ^ (m - j.val) ≤ (1 + K) ^ m * Z ^ m := by
    rw [← mul_pow]
    exact (pow_le_pow_right₀ (le_add_of_nonneg_right (mul_nonneg K0 Z0)) (Nat.sub_le m j.val)).trans
      (pow_le_pow_left₀ (by positivity) (by nlinarith) m)
  let W := backgroundDefectMass G sign j j z
  have W0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have price : Z ^ (m + 1) * W ≤ (m + 1 : ℝ) * M := by
    have single (r : Fin m) : Z ^ (m + 1) * ‖pathDefect (fun w => (G.determination sign j).background w r) z‖ ≤ M := by
      unfold Z
      rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one]
      exact bound l (Finset.mem_filter.mp hl).2 r
    unfold W backgroundDefectMass
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun r _ => single r)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have count : I.card ≤ m := (Finset.card_le_univ I).trans_eq (Fintype.card_fin m)
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr count).trans (le_add_of_nonneg_right zero_le_one)) pos.le
  have defect := band_logarithm_defect_le_polynomial G room Z0 scale j le_rfl
  calc
    _ ≤ Z * (W * ((1 + K) ^ m * Z ^ m)) := mul_le_mul (Real.exp_le_exp.mpr (maxLog j hj))
      (defect.trans (mul_le_mul_of_nonneg_left loss W0)) (norm_nonneg _) Z0
    _ = (1 + K) ^ m * (Z ^ (m + 1) * W) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left price (pow_nonneg (by change 0 ≤ 1 + K; positivity) _)

set_option maxHeartbeats 2600000 in
theorem logarithmDefectEstimate (B : DifferentiatedPacketBounds A E) (rates : CommonFar A A.threshold)
    (empty : [] ∈ R.derivatives) :
    ∃ (H : RateThreshold m) (M : ℝ), CommonFar A H ∧ 0 < M ∧
      ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).belowSide →
        H.Ready (A.test i).path z.re →
        let L := ((A.test i).geometry.determination sign j).logarithm j
        0 ≤ (L z).re → Real.exp (L z).re * ‖pathDefect L z‖ ≤ M := by
  obtain ⟨H, M, common, pos, base, price⟩ := jetDefectEstimate B rates (D := (m : ℝ) + 1) (by positivity)
  have mass : 0 ≤ flagCoefficientNormSum F := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨H, (1 + flagCoefficientNormSum F) ^ m * ((m + 1 : ℝ) * M), common, by positivity, ?_⟩
  intro i sign j z hz ready L large
  let T := A.test i
  apply logDefectBound T.geometry hz.1 large pos
  intro l later r
  have same : (fun w => (T.geometry.determination sign j).background w r) =ᶠ[𝓝 z]
      ((E i).background sign j r).jet [] := by
    filter_upwards [(bandRoom_domain_isOpen _).mem_nhds hz.1] with w hw
    exact ((E i).background_identity sign j r w hw).symm
  rw [pathDefect_congr same]
  exact price i sign j (.background sign j r) (Or.inr (Or.inl ⟨r, rfl⟩)) [] empty l later z
    ⟨⟨hz, T.cut_le_re_of_mem_room hz.1, base i _ ready⟩, trivial⟩ ready

#print axioms logarithmDefectEstimate

end Hilbert16.CleanRoom.Route
