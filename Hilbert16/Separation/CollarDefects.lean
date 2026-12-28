import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BandComparisons
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.SecondaryCosine
import Hilbert16.Separation.SourceGeometry
/-!
Exact interpolation defects, selected-cutoff losses and uniform damping
by the actual join precision in the corrections of §3, lines 379–411.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- Subtracting a cutoff from one negates its actual defect. -/
theorem pathDefect_one_sub (χ : ℂ → ℂ) (z : ℂ) :
    pathDefect (fun w => 1 - χ w) z = -pathDefect χ z := by
  simp only [pathDefect, fderiv_const_sub, neg_apply]
  ring

/-- Differentiation of the actual interpolation retains the cutoff defect
multiplied by the difference of the two local values. -/
theorem pathDefect_interpolation {χ a b : ℂ → ℂ} {z : ℂ}
    (hχ : DifferentiableAt ℝ χ z) (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    pathDefect (fun w => (1 - χ w) * a w + χ w * b w) z =
      (1 - χ z) * pathDefect a z + χ z * pathDefect b z + (b z - a z) * pathDefect χ z := by
  have hχ0 : DifferentiableAt ℝ (fun w => 1 - χ w) z := (differentiableAt_const (1 : ℂ)).sub hχ
  rw [pathDefect_add (f := fun w => (1 - χ w) * a w) (g := fun w => χ w * b w)
      (hχ0.mul ha) (hχ.mul hb),
    pathDefect_mul hχ0 ha, pathDefect_mul hχ hb,
    pathDefect_one_sub]
  ring

/-- A convex interpolation costs at most two local defect bounds plus the
actual value difference times the cutoff defect. -/
theorem norm_pathDefect_interpolation_le {χ a b : ℂ → ℂ} {z : ℂ} {A B : ℝ}
    (hχ : DifferentiableAt ℝ χ z) (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z)
    (hχ0 : ‖1 - χ z‖ ≤ 1) (hχ1 : ‖χ z‖ ≤ 1)
    (hDa : ‖pathDefect a z‖ ≤ A) (hDb : ‖pathDefect b z‖ ≤ A)
    (hproduct : ‖b z - a z‖ * ‖pathDefect χ z‖ ≤ B) :
    ‖pathDefect (fun w => (1 - χ w) * a w + χ w * b w) z‖ ≤ 2 * A + B := by
  rw [pathDefect_interpolation hχ ha hb]
  have hfirst : ‖(1 - χ z) * pathDefect a z‖ ≤ A := by
    rw [norm_mul]
    exact ((mul_le_mul_of_nonneg_right hχ0 (norm_nonneg _)).trans_eq (one_mul _)).trans hDa
  have hsecond : ‖χ z * pathDefect b z‖ ≤ A := by
    rw [norm_mul]
    exact ((mul_le_mul_of_nonneg_right hχ1 (norm_nonneg _)).trans_eq (one_mul _)).trans hDb
  calc
    _ ≤ ‖(1 - χ z) * pathDefect a z + χ z * pathDefect b z‖ +
        ‖(b z - a z) * pathDefect χ z‖ := norm_add_le _ _
    _ ≤ (‖(1 - χ z) * pathDefect a z‖ + ‖χ z * pathDefect b z‖) +
        ‖(b z - a z) * pathDefect χ z‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (A + A) + B := add_le_add (add_le_add hfirst hsecond) (by simpa only [norm_mul] using hproduct)
    _ = _ := by ring

/-- A logarithmic norm bound controls the actual norm. -/
theorem norm_le_exp_of_logPlusNorm_le {x : ℂ} {L : ℝ} (h : logPlusNorm x ≤ L) : ‖x‖ ≤ Real.exp L := by
  have hpos : 0 < max (1 : ℝ) ‖x‖ := zero_lt_one.trans_le (le_max_left _ _)
  calc
    ‖x‖ ≤ max 1 ‖x‖ := le_max_right _ _
    _ = Real.exp (Real.log (max 1 ‖x‖)) := (Real.exp_log hpos).symm
    _ ≤ _ := Real.exp_le_exp.mpr h

/-- The actual collar lies inward of both original sides and in the next
original band. -/
theorem collar_inward_next {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {sign : Bool} {j : Fin m} (hj : j.val + 1 < m)
    {z : ℂ} (hz : z ∈ (geometry.room sign j).collar) :
    z ∈ (geometry.room sign ⟨j.val + 1, hj⟩).domain ∧
      signedHeight sign z < (geometry.room sign j).side z.re ∧
      signedHeight sign z < (geometry.room sign ⟨j.val + 1, hj⟩).side z.re := by
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hz.2
  have hside := (geometry.room sign j).side_positive z.re hz.1.1
  have horder := ((geometry.room sign j).ordered z.re hz.1.1).2.1
  have hown : signedHeight sign z < (geometry.room sign j).side z.re := by linarith
  have hfringe : z ∈ (geometry.room sign j).fringe := ⟨hz.1, by linarith, hown.le⟩
  have hstart : geometry.commonStart < z.re := by
    simpa only [geometry.common_start] using hz.1.1
  exact ⟨geometry.fringe_overlap sign j hj hfringe, hown,
    hown.trans (side_height_strictMono geometry sign hstart (by change j.val < j.val + 1; omega))⟩

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Combine two permitted finite numerical thresholds. -/
noncomputable def combineCoupledFarThreshold (left right : CoupledFarThreshold G) : CoupledFarThreshold G where
  threshold := ⟨left.threshold.comparisons ++ right.threshold.comparisons⟩
  expressions := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact left.expressions e he
    · exact right.expressions e he
  packet_ready := fun i u h => left.packet_ready i u (fun e he => h e (List.mem_append_left _ he))

theorem combineCoupledFarThreshold_ready {left right : CoupledFarThreshold G} {i : ι} {u : ℝ}
    (h : (combineCoupledFarThreshold left right).threshold.Ready (A.test i).path u) :
    left.threshold.Ready (A.test i).path u ∧ right.threshold.Ready (A.test i).path u :=
  ⟨fun e he => h e (List.mem_append_left _ he), fun e he => h e (List.mem_append_right _ he)⟩

/-- Both coefficients of the actual selected interpolation have norm at
most one. -/
theorem join_cutoff_norms (G : CoupledFamily A E p ell) {i : ι} {sign : Bool} {j : Fin m}
    (hj : j < p) {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).collar) :
    ‖1 - ((G.packet i sign).joinRule j hj).value z‖ ≤ 1 ∧
      ‖((G.packet i sign).joinRule j hj).value z‖ ≤ 1 := by
  obtain ⟨θ, hθ, heq⟩ := ((G.packet i sign).joinRule j hj).real_range z hz
  constructor
  · calc
      _ = ‖((1 - θ : ℝ) : ℂ)‖ := by rw [← heq, Complex.ofReal_sub, Complex.ofReal_one]
      _ = 1 - θ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hθ.2])]
      _ ≤ 1 := by linarith [hθ.1]
  · rw [← heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hθ.1]
    exact hθ.2

/-- The supplied actual directional losses bound the whole cutoff defect. -/
theorem join_cutoff_defect_le (Q : CoupledQuantitativeControl G) {i : ι} {sign : Bool} {j : Fin m}
    (hj : j < p) {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).collar)
    (hready : Q.far.threshold.Ready (A.test i).path z.re) :
    ‖pathDefect ((G.packet i sign).joinRule j hj).value z‖ ≤
      2 * Real.exp (Q.cutoffLoss.value z.re * (A.test i).path.joinCost j z.re) := by
  have hI := norm_le_exp_of_logPlusNorm_le
    (Q.join_cutoff_loss i sign j hj z hz hready Complex.I (by simp))
  have h1 := norm_le_exp_of_logPlusNorm_le
    (Q.join_cutoff_loss i sign j hj z hz hready 1 (by simp))
  calc
    _ ≤ ‖fderiv ℝ ((G.packet i sign).joinRule j hj).value z Complex.I‖ +
        ‖Complex.I * fderiv ℝ ((G.packet i sign).joinRule j hj).value z 1‖ := norm_sub_le _ _
    _ = ‖fderiv ℝ ((G.packet i sign).joinRule j hj).value z Complex.I‖ +
        ‖fderiv ℝ ((G.packet i sign).joinRule j hj).value z 1‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ _ := by linarith

/-- Part of the actual join precision uniformly absorbs a fixed rate loss
and the selected cutoff's common vanishing derivative loss. -/
theorem exists_join_damping_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {D : ℝ} (hD : 0 ≤ D) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i (j : Fin m) u, j ≤ p → far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.commonStart < u →
        Real.exp (D * (A.test i).path.referenceLog p u - G.bounds.joinPrecision * (A.test i).path.joinCost j u +
          Q.cutoffLoss.value u * (A.test i).path.joinCost j u) ≤ 2 * Real.exp (-u) := by
  have hbeta : 0 < G.bounds.joinPrecision / 4 := div_pos G.bounds.joinPrecision_positive (by norm_num)
  obtain ⟨join, _, hjoin⟩ := exists_joinCost_reference_threshold G Q hbeta
  obtain ⟨T, hT1, hT⟩ := exists_exp_div_pow_ge_affine 1 1 (2 * D) 0 0 zero_lt_one zero_lt_one
  obtain ⟨U, hU⟩ := eventually_atTop.mp (Q.cutoffLoss.tends_zero.eventually (gt_mem_nhds hbeta))
  let combined := combineCoupledFarThreshold base join
  let level := max (2 * T) (Real.exp U)
  have hlevel : 0 ≤ level := (Real.exp_pos U).le.trans (le_max_right _ _)
  let far := enlargeCoupledFarThreshold combined level
  refine ⟨far, fun _ _ h => (combineCoupledFarThreshold_ready (raiseComparisonThreshold_ready_base h)).1, ?_⟩
  intro i j u hjp hready hstart
  have hcombined := raiseComparisonThreshold_ready_base hready
  have hjoinReady := (combineCoupledFarThreshold_ready hcombined).2
  let P := (A.test i).path
  let f := P.referenceLog j u
  let J := P.joinCost j u
  let V := (G.bounds.joinPrecision / 4) * J
  have hscalar : D * f ≤ Real.exp (f / 2) := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons j
    have hf := raiseComparisonThreshold_level hready he
    rw [hexpr] at hf
    change level ≤ f at hf
    have h := hT (f / 2) (by have := (le_max_left _ _).trans hf; linarith)
    norm_num at h
    nlinarith
  have hclock := exp_le_referenceLog_of_enlarged_ready combined hlevel hready ((A.test i).geometry.path_start.trans_lt hstart) j
  have hupper := hjoin i j u hjoinReady hstart
  have horder := referenceLog_antitone_of_enlarged_ready combined hlevel hready
  have hfixed : D * P.referenceLog p u ≤ V :=
    (mul_le_mul_of_nonneg_left (horder hjp) hD).trans (hscalar.trans hupper)
  have hu : U ≤ u := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons P.smallestNode
    have heval := raiseComparisonThreshold_level hready he
    rw [hexpr] at heval
    change level ≤ P.referenceLog P.smallestNode u at heval
    rw [P.smallest_log u ((A.test i).geometry.path_start.trans_lt hstart)] at heval
    exact Real.exp_le_exp.mp ((le_max_right _ _).trans heval)
  have hloss := (hU u hu).le
  have hJ : 0 ≤ J := div_nonneg (Real.exp_pos _).le
    ((A.test i).geometry.rates_positive true j u (far.room_ready i u hstart hready true j)).le
  have hV : 0 ≤ V := mul_nonneg hbeta.le hJ
  have hspare : Real.exp (-V) ≤ 2 * Real.exp (-u) := by
    have hcost : Real.exp ((1 / 2 : ℝ) * Real.exp u) ≤ V :=
      (Real.exp_le_exp.mpr (by change (1 / 2 : ℝ) * Real.exp u ≤ f / 2; linarith)).trans hupper
    have h := spare_cost_le_exp_neg_of_double_exponential zero_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hcost
    norm_num at h
    exact h
  apply (Real.exp_le_exp.mpr ?_).trans hspare
  have hpay := mul_le_mul_of_nonneg_right hloss hJ
  change D * P.referenceLog p u - G.bounds.joinPrecision * J + Q.cutoffLoss.value u * J ≤ -V
  dsimp only [V] at *
  nlinarith

end Hilbert16.Separation

#print axioms Hilbert16.Separation.pathDefect_interpolation
#print axioms Hilbert16.Separation.norm_pathDefect_interpolation_le
#print axioms Hilbert16.Separation.collar_inward_next
#print axioms Hilbert16.Separation.combineCoupledFarThreshold_ready
#print axioms Hilbert16.Separation.join_cutoff_norms
#print axioms Hilbert16.Separation.join_cutoff_defect_le
#print axioms Hilbert16.Separation.exists_join_damping_threshold
