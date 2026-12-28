import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.GoodSlope
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.JoinDecay
import Hilbert16.PackageProofs.WeightedMaximum.BandAngles
/-!
# One good-contour slope exponent for the controlled family

The common horizontal-phase bound, geometry-error modulus and fixed
positive epsilon values give a slope bound with one exponent and one
finite comparison threshold, before all members and points are chosen.
Source: 03-separation.tex:270–294,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.WeightedMaximum
open scoped Topology BigOperators

/-- The original family data supplies common good-contour slope bounds
on every entire original forward ray above one finite threshold. -/
theorem probe_family_good_slopes {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b}
    (A : ControlledPacketTests F b R ℕ) (U : UniformFamilyControls A)
    (phase : UniformHorizontalPhase A) :
    ∃ (H : RateThreshold m) (d : ℝ), 0 < d ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ q sign j u, ((A.test q).geometry.room sign j).start < u →
        H.Ready (A.test q).path u →
        |deriv ((A.test q).geometry.room sign j).good u| ≤
          Real.exp (d * (A.test q).path.referenceLog j u) := by
  obtain ⟨c, V, hphase⟩ := phase
  obtain ⟨Verr, hVerr⟩ := eventually_atTop.mp
    ((tendsto_order.mp A.geometry_error.tends_zero).2 (1 / 2) (by norm_num))
  obtain ⟨Ht, hHt, htime⟩ := probe_absolute_time_threshold A (max V Verr + 1)
  let Hs : RateThreshold m := ⟨List.ofFn (fun j : Fin m => (.speed j, 2 * U.epsilon j))⟩
  let H : RateThreshold m := ⟨Ht.comparisons ++ Hs.comparisons⟩
  let eps : ℝ := 1 + ∑ j, U.epsilon j
  have heps : 0 < eps := by
    have hsum : 0 ≤ ∑ j, U.epsilon j := Finset.sum_nonneg (fun j _ => (U.epsilon_positive j).le)
    dsimp [eps]
    linarith
  have hepsbound : ∀ j, U.epsilon j ≤ eps := by
    intro j
    have hsum := Finset.single_le_sum (fun l _ => (U.epsilon_positive l).le) (Finset.mem_univ j)
    dsimp [eps]
    linarith
  let K : ℝ := 2 * A.commonBound * (eps + 1)
  have hK : 0 < K := by dsimp [K]; exact mul_pos (by linarith [A.commonBound_positive]) (by linarith)
  let d : ℝ := |Real.log K| + max 0 c + 1
  refine ⟨H, d, by dsimp [d]; positivity, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHt e he
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
      obtain ⟨t, ht, heq⟩ := A.speed_comparisons j
      exact ⟨t, ht, heq.symm⟩
  · intro q sign j u hu hready
    let G := (A.test q).geometry
    let P := (A.test q).path
    let L := P.referenceLog j u
    have hz : atHeight sign u ((G.room sign j).good u) ∈ (G.room sign j).domain :=
      good_height_mem_band _ hu
    have hclock := htime q sign j _ hz
      (fun e he => by simpa only [atHeight_re] using hready e (List.mem_append_left _ he))
    rw [atHeight_re] at hclock
    have herr : G.error.value u ≤ 1 / 2 :=
      (A.geometry_error_bound q u (by
        simpa only [atHeight_re] using ((A.test q).cut_lt_re_of_mem_room hz).le)).trans (hVerr u (by linarith [le_max_right V Verr])).le
    have hspeed : 2 * G.epsilon j ≤ P.rate j u := by
      rw [U.epsilon_fixed q j]
      exact hready (.speed j, 2 * U.epsilon j)
        (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
    have hgood := probe_good_slope_bound G sign j u hu herr hspeed
    have hL : 1 ≤ L := (G.reference_positive sign j j u hu).le
    have hL0 : 0 ≤ L := by linarith
    have hp := hphase q sign j _ hz (by rw [atHeight_re]; linarith [le_max_left V Verr])
    have hp' : |fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
        (atHeight sign u ((G.room sign j).good u)) 1| ≤ Real.exp (max 0 c * L) := by
      rw [atHeight_re] at hp
      exact hp.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_max_right 0 c) hL0))
    have hE : 1 ≤ Real.exp (max 0 c * L) :=
      Real.one_le_exp (mul_nonneg (le_max_left 0 c) hL0)
    have heps' : G.epsilon j ≤ eps := by rw [U.epsilon_fixed q j]; exact hepsbound j
    have hsum : G.epsilon j + |fderiv ℝ
        (fun w => ((G.determination sign j).logarithm j w).im)
        (atHeight sign u ((G.room sign j).good u)) 1| ≤
        (eps + 1) * Real.exp (max 0 c * L) := by
      have hmul := mul_le_mul_of_nonneg_left hE heps.le
      nlinarith
    calc
      _ ≤ 2 * G.constant * (G.epsilon j + |fderiv ℝ
          (fun w => ((G.determination sign j).logarithm j w).im)
          (atHeight sign u ((G.room sign j).good u)) 1|) := hgood
      _ ≤ (2 * A.commonBound) * ((eps + 1) * Real.exp (max 0 c * L)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (A.geometry_bound q) (by norm_num)
        · exact hsum
        · exact add_nonneg (G.epsilon_positive j).le (abs_nonneg _)
        · linarith [A.commonBound_positive]
      _ = Real.exp (Real.log K + max 0 c * L) := by
        rw [Real.exp_add, Real.exp_log hK]
        dsimp [K]
        ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        dsimp [d]
        nlinarith [le_abs_self (Real.log K), abs_nonneg (Real.log K)]

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
