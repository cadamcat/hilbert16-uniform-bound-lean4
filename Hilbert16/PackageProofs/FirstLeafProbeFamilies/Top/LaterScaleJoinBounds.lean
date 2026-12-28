import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.AdjacentJoinRates
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.JoinGeometryThresholds
/-!
# Small later scales on every old collar

The owning determination has the recorded small later real phases. The
adjacent-background estimate transfers them to the next determination,
retaining half of the original exponential join precision.
Source: 03-separation.tex:270–294,1106–1114,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- All retained later scales on the next band's determination are
nonnegative and arbitrarily small relative to the old join cost. Their
adjacent changes retain one common positive exponential precision. -/
theorem probe_adjacent_later_scale_bound (B : UniformPacketBounds A E)
    (η : ℝ) (hη : 0 < η) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign j (hj : j.val + 1 < m) z,
        z ∈ ((A.test i).geometry.room sign j).collar →
        H.Ready (A.test i).path z.re →
        (A.test i).geometry.error.value z.re ≤ η ∧
        ∀ l : Fin m, (⟨j.val + 1, hj⟩ : Fin m) ≤ l →
          0 ≤ (((A.test i).geometry.determination sign ⟨j.val + 1, hj⟩).scale l z).re ∧
          (((A.test i).geometry.determination sign ⟨j.val + 1, hj⟩).scale l z).re ≤
            2 * η * (A.test i).path.joinCost j z.re ∧
          ‖((A.test i).geometry.determination sign j).scale l z -
            ((A.test i).geometry.determination sign ⟨j.val + 1, hj⟩).scale l z‖ ≤
            B.constant * Real.exp (-(B.joinPrecision / 2) * (A.test i).path.joinCost j z.re) := by
  obtain ⟨Herror, hHerror, herror⟩ := probe_geometry_error_threshold A η hη
  obtain ⟨Hscale, hHscale, hscale⟩ := probe_adjacent_join_rates_exponential B
  obtain ⟨Hsize, hHsize, hsize⟩ := probe_join_cost_threshold A (B.constant / η)
  let H : RateThreshold m :=
    ⟨Herror.comparisons ++ (Hscale.comparisons ++ Hsize.comparisons)⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHerror e he
    · exact (List.mem_append.mp he).elim (hHscale e) (hHsize e)
  · intro i sign j hj z hz hr
    let geom := (A.test i).geometry
    let next : Fin m := ⟨j.val + 1, hj⟩
    let J := (A.test i).path.joinCost j z.re
    have hJ : 0 ≤ J := div_nonneg (Real.exp_pos _).le
      (geom.rates_positive sign j z.re hz.1.1).le
    have herr := herror i sign j z hz.1 (fun e he => hr e (List.mem_append_left _ he))
    have hlarge := hsize i sign j z hz.1
      (fun e he => hr e (List.mem_append_right _ (List.mem_append_right _ he)))
    have hB : B.constant ≤ η * J := by
      have h := (div_le_iff₀ hη).mp hlarge
      simpa only [mul_comm] using h
    have hnextDomain : z ∈ (geom.room sign next).domain :=
      geom.fringe_overlap sign j hj (probe_collar_subset_fringe geom sign j hz)
    refine ⟨herr, ?_⟩
    intro l hnl
    have hjl : j < l := (show j < next by change j.val < j.val + 1; omega).trans_le hnl
    have hdiff := (hscale i sign j hj l z hjl hz
      (fun e he => hr e (List.mem_append_right _ (List.mem_append_left _ he)))).2
    have hbase := (geom.later_join_cost sign j l z hjl hz).trans
      (mul_le_mul_of_nonneg_right herr hJ)
    have hnonneg := probe_retained_scale_real_nonnegative geom sign next l hnl z hnextDomain
    have hExp : Real.exp (-(B.joinPrecision / 2) * J) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hpos : 0 ≤ B.joinPrecision / 2 * J :=
        mul_nonneg (half_pos B.joinPrecision_positive).le hJ
      linarith
    have hsmall : ‖(geom.determination sign j).scale l z -
        (geom.determination sign next).scale l z‖ ≤ η * J := by
      calc
        _ ≤ B.constant * Real.exp (-(B.joinPrecision / 2) * J) := hdiff
        _ ≤ B.constant * 1 := mul_le_mul_of_nonneg_left hExp B.constant_positive.le
        _ ≤ η * J := by simpa using hB
    have hreal : ((geom.determination sign next).scale l z).re ≤
        ((geom.determination sign j).scale l z).re +
          ‖(geom.determination sign j).scale l z - (geom.determination sign next).scale l z‖ := by
      have h := Complex.re_le_norm
        ((geom.determination sign next).scale l z - (geom.determination sign j).scale l z)
      rw [Complex.sub_re, norm_sub_rev] at h
      linarith
    have hupper : ((geom.determination sign next).scale l z).re ≤ 2 * η * J := by
      have hbaseRe := (le_abs_self _).trans hbase
      linarith
    exact ⟨hnonneg, hupper, hdiff⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
