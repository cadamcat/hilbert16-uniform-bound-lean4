import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthDefect
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.Thresholds
import Hilbert16.OneRateLayers.Pending.WeightedDefectIndependent.RoomInputs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedDefect.AnalyticKernels
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedDefect.Entering
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedDefect.FreeDerivative
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedDefect.PathIdentity
import Hilbert16.Separation.JoinEnvelope
/-! # Growth of the retained test-input derivatives -/

noncomputable section

namespace Hilbert16.OneRateLayers.StableWeightedDefect

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Ordinary and retained free derivatives have logarithmic size bounded by the
current room scale, uniformly before the member or point is chosen. -/
theorem input_growth (T : ControlledPacketTests F b R ι) (r s : Fin m)
    (hr : r ∉ Set.range F.freeNode) (hzero : ∀ l, l < s → F.coefficient r l = 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ (t : ι) (sign : Bool) (j : Fin m) (z : ℂ), r < j → j ≤ s →
        z ∈ ((T.test t).geometry.room sign j).domain → H.Ready (T.test t).path z.re →
        DifferentiableAt ℂ (T.test t).input z ∧
        (∀ q : Fin n, ‖deriv (T.test t).input z (Fin.castAdd k q)‖ ≤
          Real.exp (C * (((T.test t).geometry.determination sign j).scale j z).re)) ∧
        (∀ l : Fin k, j ≤ F.freeNode l → ‖deriv (T.test t).input z (Fin.natAdd n l)‖ ≤
          Real.exp (C * (((T.test t).geometry.determination sign j).scale j z).re)) := by
  obtain ⟨CE, hCE, hE⟩ := entering_bound T r s hr hzero
  obtain ⟨CF, hCF, hfree⟩ := free_derivative_bound T
  obtain ⟨Ko, hKo⟩ := T.ordinary_room_growth
  let Kbuf : ℝ := ((T.bufferBound + 1).factorial : ℝ) * Real.exp 1
  have hKbuf : 0 < Kbuf := by dsimp [Kbuf]; positivity
  let C := max 1 (max (|Ko| * (1 + CE * Kbuf)) (CF * Kbuf))
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ u ≥ U, T.geometry_error.value u ≤ 1 :=
    Filter.mem_atTop_sets.mp (T.geometry_error.tends_zero (Iic_mem_nhds one_pos))
  let base : RateThreshold m := ⟨[]⟩
  let level := max 1 (Real.exp U)
  let H := raiseComparisonThreshold base T.threshold level
  refine ⟨C, hC, H, PrefixLeadModulus.raised_expressions T base (by simp [base]) level, ?_⟩
  intro t sign j z hrj hjs hz hready
  let Tt := T.test t
  let P := Tt.path
  let G := Tt.geometry
  let L := P.referenceLog j z.re
  let S := ((G.determination sign j).scale j z).re
  have hL : 1 < L := G.reference_positive sign j j z.re hz.1
  have horder : ∀ a b : Fin m, a ≤ b → P.referenceLog b z.re ≤ P.referenceLog a z.re := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hab
    · exact le_rfl
    · have hgap := PrefixLeadModulus.raised_ready_gap T base hready a b hab
      have hfloor : 1 ≤ level := le_max_left _ _
      linarith
  have hpath : P.start < z.re := path_start_lt_of_band_mem G hz
  have herr : G.error.value z.re ≤ 1 := by
    have hlast := PrefixLeadModulus.raised_ready_log T base hready P.smallestNode
    rw [P.smallest_log z.re hpath] at hlast
    have hEU : Real.exp U ≤ Real.exp z.re := (le_max_right 1 _).trans hlast
    exact (T.geometry_error_bound t z.re ((T.test t).cut_le_re_of_mem_room hz)).trans
      (hU z.re (Real.exp_le_exp.mp hEU))
  have hTready : T.threshold.Ready P z.re := by
    intro e he
    have hm : (e.1, max e.2 level) ∈ H.comparisons :=
      List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    exact (le_max_left _ _).trans (hready _ hm)
  have hret : Real.exp L / (1 + L) ^ T.bufferBound ≤ S := by
    have h := G.retained_buffer sign j j z le_rfl hz
    exact (div_le_div_of_nonneg_left (Real.exp_pos L).le (pow_pos (by linarith) _)
      (pow_le_pow_right₀ (by linarith) (T.buffer_bound t))).trans h
  have hS : 0 ≤ S := (div_pos (Real.exp_pos L) (pow_pos (by linarith) _)).le.trans hret
  have hLS : 1 + L ≤ Kbuf * S := (roomKernel% one_add_le_factorial_mul_scale) T.bufferBound
    (by linarith : 0 ≤ L) hret
  have hEbound : P.enteringExceptional j ≤ CE * Kbuf * S := by
    calc _ ≤ CE * (1 + L) := hE t sign j z hrj hjs hz horder
      _ ≤ CE * (Kbuf * S) := mul_le_mul_of_nonneg_left hLS hCE
      _ = CE * Kbuf * S := by ring
  have hordinary : Ko * (S + P.enteringExceptional j) ≤ C * S := by
    calc _ ≤ |Ko| * (S + P.enteringExceptional j) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg hS (entering_nonnegative P j))
      _ ≤ |Ko| * (S + CE * Kbuf * S) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = (|Ko| * (1 + CE * Kbuf)) * S := by ring
      _ ≤ C * S := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hS
  have hfreeexp : CF * (1 + L) ≤ C * S := by
    calc _ ≤ CF * (Kbuf * S) := mul_le_mul_of_nonneg_left hLS hCF
      _ = (CF * Kbuf) * S := by ring
      _ ≤ C * S := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hS
  have hzord := (Tt.room_ordinary_range hz).1
  have ho : DifferentiableAt ℂ Tt.ordinary.value z :=
    Tt.ordinary.holomorphic.differentiableOn.differentiableAt (Tt.ordinary.domain_open.mem_nhds hzord)
  have hf (l : Fin k) : DifferentiableAt ℂ (fun w => Complex.exp (P.freeLog w l)) z :=
    ((analyticAt_pi_iff.mp (P.freeLog_analytic z (G.path_domain sign j hz)) l).differentiableAt).cexp
  have hd : HasDerivAt Tt.input
      (Fin.append (deriv Tt.ordinary.value z) (fun l => deriv (fun w => Complex.exp (P.freeLog w l)) z)) z := by
    rw [hasDerivAt_pi]
    intro q
    refine Fin.addCases (fun a => ?_) (fun l => ?_) q
    · simpa [PacketTest.input] using (hasDerivAt_pi.mp ho.hasDerivAt) a
    · simp only [PacketTest.input, Fin.append_right]
      exact (hf l).hasDerivAt
  refine ⟨hd.differentiableAt, ?_, ?_⟩
  · intro q
    rw [hd.deriv, Fin.append_left]
    exact (ordinary_deriv_component_le hKo t sign j z hz ((T.test t).cut_le_re_of_mem_room hz) hTready q).trans
      (Real.exp_le_exp.mpr hordinary)
  · intro l hjl
    rw [hd.deriv, Fin.append_right]
    exact (hfree t sign j l z hjl hz herr (horder j _ hjl)).trans (Real.exp_le_exp.mpr hfreeexp)

end Hilbert16.OneRateLayers.StableWeightedDefect
