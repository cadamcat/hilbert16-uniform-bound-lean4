import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.JoinDecay
/-!
# Common small errors and large join costs

The family's vanishing angular error and actual join-cost lower envelope
supply one finite numerical threshold before all bands and members.
Source: 03-separation.tex:91–112,270–294,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Every positive angular-error budget holds at one common threshold on
all original band domains. -/
theorem probe_geometry_error_threshold (A : ControlledPacketTests F b R ι)
    (η : ℝ) (hη : 0 < η) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
        H.Ready (A.test i).path z.re → (A.test i).geometry.error.value z.re ≤ η := by
  obtain ⟨U, hU⟩ := eventually_atTop.1
    (A.geometry_error.tends_zero.eventually (Iio_mem_nhds hη))
  obtain ⟨H, hH, htime⟩ := probe_absolute_time_threshold A U
  exact ⟨H, hH, fun i sign j z hz hr =>
    (A.geometry_error_le_of_mem_room hz).trans (hU z.re (htime i sign j z hz hr)).le⟩

/-- Every prescribed numerical lower bound for the actual join costs is
attained simultaneously on the original ready band domains. -/
theorem probe_join_cost_threshold (A : ControlledPacketTests F b R ι) (L : ℝ) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
        H.Ready (A.test i).path z.re → L ≤ (A.test i).path.joinCost j z.re := by
  obtain ⟨H, hH, hsmall⟩ := probe_join_weighted_exponential_decay A
    1 zero_lt_one 0 le_rfl (Real.exp L) (Real.exp_pos _).le 1 zero_lt_one
  refine ⟨H, hH, ?_⟩
  intro i sign j z hz hr
  have h := hsmall i sign j z hz hr
  have heq : Real.exp L * Real.exp (0 * (A.test i).path.referenceLog j z.re -
      1 * (A.test i).path.joinCost j z.re) =
      Real.exp (L - (A.test i).path.joinCost j z.re) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq] at h
  linarith [Real.exp_le_one_iff.mp h]

/-- The retained inward buffer makes every retained later scale have
nonnegative real part throughout its original band domain. -/
theorem probe_retained_scale_real_nonnegative {P : FreePath F} (G : AngularGeometry P)
    (sign : Bool) (j l : Fin m) (hjl : j ≤ l) (z : ℂ)
    (hz : z ∈ (G.room sign j).domain) : 0 ≤ ((G.determination sign j).scale l z).re := by
  have hbuffer := G.retained_buffer sign j l z hjl hz
  have href := G.reference_positive sign j l z.re hz.1
  have hden : 0 < (1 + P.referenceLog l z.re) ^ G.bufferPower := by
    have hbase : 0 < 1 + P.referenceLog l z.re := by linarith
    positivity
  exact (div_nonneg (Real.exp_pos _).le hden.le).trans hbuffer

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
