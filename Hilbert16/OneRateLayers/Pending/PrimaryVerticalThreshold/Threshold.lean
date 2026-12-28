import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.PrimaryVerticalThreshold.Margin
import Hilbert16.OneRateLayers.Pending.PrimaryVerticalThreshold.Point
/-!
# A supported threshold for the primary vertical derivative

One rate threshold, built from the family's logarithm, speed and gap comparisons,
makes that vertical derivative nonzero on every earlier room.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Finset Hilbert16.Blueprint
open scoped Topology BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- One supported threshold makes the primary vertical derivative nonzero on earlier rooms. -/
theorem exists_primary_vertical_threshold_proof (T : ControlledPacketTests F b R ι)
    (hTaylor : 1 ≤ R.taylorOrder) (r σ : Fin m) (hdep : r ∉ Set.range F.freeNode)
    (hrσ : r < σ) (hpositive : 0 < F.coefficient r σ)
    (hbefore : ∀ l : Fin m, l < σ → F.coefficient r l = 0) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign (j : Fin m), j ≤ σ → ∀ z : ℂ,
        z ∈ ((T.test i).geometry.room sign j).domain →
        (T.test i).workingAnchor - R.backstep ≤ z.re →
        H.Ready (T.test i).path z.re →
        fderiv ℝ (((T.test i).geometry.determination sign j).logarithm r) z Complex.I ≠ 0 := by
  have _hrow : r < σ := hrσ
  have hm : 0 < m := Fin.pos r
  let last : Fin m := ⟨m - 1, by omega⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ u ≥ U, T.geometry_error.value u ≤ (1 / 4 : ℝ) :=
    Filter.mem_atTop_sets.mp
      (T.geometry_error.tends_zero (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  let c : ℝ := F.coefficient r σ
  let Bnd : ℝ := (R.taylorOrder + 2 : ℝ) * T.commonBound
  let M : ℝ := laterCoefficientMass σ (F.coefficient r)
  let L₀ : ℝ := primaryLogFloor Bnd c
  let Gfloor : ℝ := primaryGapFloor M c
  let head : List (RateExpression m × ℝ) :=
    [(.logarithm last, Real.exp U), (.speed σ, max T.commonBound 1), (.logarithm σ, L₀)]
  let H : RateThreshold m := ⟨head ++ laterGapList σ Gfloor⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    simp only [H, head] at he
    rw [List.mem_append] at he
    rcases he with he | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons last
        exact ⟨t, ht, hte.symm⟩
      · obtain ⟨t, ht, hte⟩ := T.speed_comparisons σ
        exact ⟨t, ht, hte.symm⟩
      · obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons σ
        exact ⟨t, ht, hte.symm⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
      rw [Finset.mem_sort] at hl
      have hlt : σ < l := by simpa using hl
      obtain ⟨t, ht, hte⟩ := T.gap_comparisons σ l hlt
      exact ⟨t, ht, by simpa [primaryGap] using hte.symm⟩
  · intro i sign j hjσ z hz hf hready
    have hmemErr : (.logarithm last, Real.exp U) ∈ H.comparisons := by
      simp [H, head]
    have hmemSpeed : (.speed σ, max T.commonBound 1) ∈ H.comparisons := by
      simp [H, head]
    have hmemLog : (.logarithm σ, L₀) ∈ H.comparisons := by
      simp [H, head]
    let G := (T.test i).geometry
    let P := (T.test i).path
    have hlast : P.smallestNode = last := by
      apply Fin.ext
      have h := P.smallest_last
      simp only [last]
      omega
    have hstart : P.start < z.re := by
      have hroom : (G.room sign j).start < z.re := hz.1
      rw [G.common_start sign j] at hroom
      exact lt_of_le_of_lt G.path_start hroom
    have hclock : Real.exp U ≤ Real.exp z.re := by
      have hreadyLog := hready (.logarithm last, Real.exp U) hmemErr
      change Real.exp U ≤ P.referenceLog last z.re at hreadyLog
      rwa [← hlast, P.smallest_log z.re hstart] at hreadyLog
    have herr : G.error.value z.re ≤ 1 / 4 :=
      (T.geometry_error_bound i z.re hf).trans (hU z.re (Real.exp_le_exp.mp hclock))
    have hSpeed : max T.commonBound 1 ≤ P.rate σ z.re := by
      have h := hready (.speed σ, max T.commonBound 1) hmemSpeed
      unfold RateExpression.eval at h
      exact h
    have hLog : L₀ ≤ P.referenceLog σ z.re := by
      have h := hready (.logarithm σ, L₀) hmemLog
      unfold RateExpression.eval at h
      exact h
    have hGap : ∀ l : Fin m, σ < l →
        Gfloor ≤ P.referenceLog σ z.re - P.referenceLog l z.re := by
      intro l hlt
      have hmem : (primaryGap σ l, Gfloor) ∈ H.comparisons :=
        List.mem_append_right head (mem_laterGapList (G := Gfloor) hlt)
      have hreadyGap := hready (primaryGap σ l, Gfloor) hmem
      change Gfloor ≤ (primaryGap σ l).eval P z.re at hreadyGap
      rwa [primaryGap_eval] at hreadyGap
    have herr' : (T.test i).geometry.error.value z.re ≤ 1 / 4 := herr
    have hSpeed' : max T.commonBound 1 ≤ (T.test i).path.rate σ z.re := hSpeed
    have hLog' : primaryLogFloor ((R.taylorOrder + 2 : ℝ) * T.commonBound)
        (F.coefficient r σ) ≤ (T.test i).path.referenceLog σ z.re := by
      simpa [L₀, Bnd, c] using hLog
    have hGap' : ∀ l : Fin m, σ < l →
        primaryGapFloor (laterCoefficientMass σ (F.coefficient r)) (F.coefficient r σ) ≤
          (T.test i).path.referenceLog σ z.re - (T.test i).path.referenceLog l z.re := by
      intro l hlt
      simpa [Gfloor, M, c] using hGap l hlt
    exact primary_vertical_nonzero T hTaylor r σ hdep hpositive hbefore i sign j hjσ hz hf
      herr' hSpeed' hLog' hGap'

end Hilbert16.OneRateLayers
