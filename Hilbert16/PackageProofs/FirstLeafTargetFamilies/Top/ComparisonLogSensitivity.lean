import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonLogInduction
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonLogRates
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonLogThresholds
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonTails
/-!
# One logarithm sensitivity bound before all members

Source: 02-flags.tex:735–760; 03-separation.tex:1080–1092,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- One logarithm-sensitivity constant for the members of a family and a second family of
geometries on the same paths, along `readyFilter`.
Source: 02-flags.tex:735–760; 03-separation.tex:1080–1092. -/
theorem uniform_log_sensitivity {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ)
    {P1 : ℕ → FreePath F} (G1 : ∀ q, AngularGeometry (P1 q))
    (hfreeLog : ∀ q, (A.test q).path.freeLog = (P1 q).freeLog)
    (hlog : ∀ q, (A.test q).path.referenceLog = (P1 q).referenceLog)
    {L : ℝ} (hL : 0 ≤ L)
    (hdifference : ∀ q sign (j l : Fin m) z, z ∈ ((A.test q).geometry.room sign j).domain →
      z ∈ ((G1 q).room sign j).domain → |z.im| ≤ 1 →
      ‖((G1 q).determination sign j).background z l -
        ((A.test q).geometry.determination sign j).background z l‖ ≤ L * |z.im| ^ 3)
    {M : ℝ} (hM : ∀ q (i : Fin m) u, (A.test q).geometry.commonStart < u →
      |deriv (fun v => (A.test q).path.referenceBackground v i) u| ≤ M)
    {K : ℝ} {N : ℕ} (e : VanishingModulus) (hK : ∀ q, (G1 q).constant ≤ K)
    (hN : ∀ q, (G1 q).polylogPower ≤ N) (he : ∀ q u, (G1 q).commonStart < u → (G1 q).error.value u ≤ e.value u) :
    ∃ Csens : ℝ, 0 < Csens ∧ ∀ᶠ x in readyFilter A, ∀ sign (j l : Fin m) z, j ≤ l →
      z ∈ ((A.test x.1).geometry.room sign j).domain → z ∈ ((G1 x.1).room sign j).domain →
      |z.im| ≤ 1 → z.re = x.2 →
      ‖((G1 x.1).determination sign j).logarithm l z -
          ((A.test x.1).geometry.determination sign j).logarithm l z‖ ≤
        Csens * (A.test x.1).path.rate l x.2 * |z.im| ^ 3 := by
  have _ := hK
  have _ := hN
  set Csens := ulog_K F m * L + 1
  have hCsens : 0 < Csens := by
    have hK_nonneg := ulog_K_nonneg F m
    have : 0 ≤ ulog_K F m * L := mul_nonneg hK_nonneg hL
    linarith
  refine ⟨Csens, hCsens, ?_⟩
  have herr_ev : ∀ᶠ u in atTop, A.geometry_error.value u ≤ 1 ∧ e.value u ≤ 1 := by
    filter_upwards [A.geometry_error.tends_zero.eventually (Iio_mem_nhds one_pos),
      e.tends_zero.eventually (Iio_mem_nhds one_pos)] with u h0 h1
    exact ⟨h0.le, h1.le⟩
  have herr_filter := ulog_readyFilter_of_atTop A herr_ev
  have hgate := ulog_familyGate A M
  have hready_filter : ∀ᶠ x in readyFilter A, (ulog_threshold F M).Ready (A.test x.1).path x.2 := by
    exact readyFilter_ready_of_clockFree _ (ulog_threshold F M) hgate (ulog_clockFree F M)
  filter_upwards [herr_filter, hready_filter] with x herr_top hready
  intro sign j l z hjl hz0 hz1 hv hzu
  have hstart : (A.test x.1).geometry.commonStart < z.re := by
    have h0 : ((A.test x.1).geometry.room sign j).start < z.re := hz0.1
    rwa [(A.test x.1).geometry.common_start] at h0
  have hPstart : (A.test x.1).path.start < x.2 := by
    have : (A.test x.1).path.start < z.re :=
      (A.test x.1).geometry.path_start.trans_lt hstart
    rwa [hzu] at this
  have herr_top_u := herr_top hPstart
  have herr0 : (A.test x.1).geometry.error.value x.2 ≤ 1 := by
    have h := A.geometry_error_le_of_mem_room hz0
    rw [hzu] at h
    exact h.trans herr_top_u.1
  have herr1 : (G1 x.1).error.value x.2 ≤ 1 := by
    have h1 : ((G1 x.1).room sign j).start < z.re := hz1.1
    rw [(G1 x.1).common_start sign j, hzu] at h1
    exact (he x.1 x.2 h1).trans herr_top_u.2
  have hl_le : m ≤ l.val + m := by omega
  have hbound := ulog_induction G1 A hfreeLog hlog hL hdifference hM x.1 x.2 herr0 herr1 hready m l hl_le sign j z hjl hz0 hz1 hv hzu
  have hrate : 0 ≤ (A.test x.1).path.rate l z.re := by
    have : 1 ≤ (A.test x.1).path.rate l x.2 := ulog_ready_rate hready l
    rw [hzu]
    linarith
  have hW : 0 ≤ L * |z.im| ^ 3 := by positivity
  calc ‖((G1 x.1).determination sign j).logarithm l z -
          ((A.test x.1).geometry.determination sign j).logarithm l z‖
      ≤ ulog_K F m * (A.test x.1).path.rate l z.re * (L * |z.im| ^ 3) := hbound
    _ = (ulog_K F m * L) * (A.test x.1).path.rate l z.re * |z.im| ^ 3 := by ring
    _ ≤ Csens * (A.test x.1).path.rate l x.2 * |z.im| ^ 3 := by
        rw [hzu]
        have hgrow : ulog_K F m * L ≤ Csens := by
          dsimp [Csens]
          linarith
        have : 0 ≤ (A.test x.1).path.rate l x.2 * |z.im| ^ 3 := mul_nonneg (by rw [← hzu]; exact hrate) (by positivity)
        calc (ulog_K F m * L) * (A.test x.1).path.rate l x.2 * |z.im| ^ 3
            = (ulog_K F m * L) * ((A.test x.1).path.rate l x.2 * |z.im| ^ 3) := by ring
          _ ≤ Csens * ((A.test x.1).path.rate l x.2 * |z.im| ^ 3) :=
              mul_le_mul_of_nonneg_right hgrow this
          _ = Csens * (A.test x.1).path.rate l x.2 * |z.im| ^ 3 := by ring

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison
