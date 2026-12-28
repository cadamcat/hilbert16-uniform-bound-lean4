import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandBias
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandDerivative
import Hilbert16.PackageProofs.HolomorphicProxies.Top.OuterDerivativeThreshold
/-!
# Common transversality of the first-band barrier

One permitted common threshold gives strict decrease and a quantitative
derivative bound for the same corrected barrier between its good contour
and original side, before any member's working cut is chosen.
Source: 03-separation.tex:117–120,413–433.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Every analytic bias with the supplied common half-plane bound has
uniform negative signed vertical derivatives on one permitted threshold.
The threshold retains the supplied original readiness. -/
theorem exists_firstBand_vertical_derivative_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : p.val = 0)
    (base : CoupledFarThreshold G) (bias : ℂ → ℂ) (U : ℝ) (hU : 0 ≤ U)
    (hanalytic : AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re})
    (hbounded : ∀ z : ℂ, U ≤ z.re → ‖bias z‖ ≤ 1) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i sign u, (A.test i).geometry.commonStart < u →
        far.threshold.Ready (A.test i).path u →
        ∀ t ∈ Ico (((A.test i).geometry.room sign p).good u)
          (((A.test i).geometry.room sign p).side u),
          ∃ d : ℝ, d < 0 ∧ HasDerivAt
            (fun s : ℝ => (firstBandBiasedBarrier (A.test i) p bias
              (A.test i).geometry.sideWeight (A.test i).geometry.sidePower
              (atHeight sign u s)).re) d t ∧
            ‖d‖ ≤ 2 * Real.exp ((A.test i).path.referenceLog p u + 1) *
              (A.test i).path.rate p u := by
  obtain ⟨errFar, herrBase, herrFar⟩ :=
    exists_coupled_threshold_error_and_height base (by norm_num : (0 : ℝ) < 1 / 16)
  obtain ⟨derFar, hderBase, hderFar⟩ :=
    exists_coupled_outer_derivative_threshold errFar Q (U + 1)
  let G0 : ℝ := 64 * (|Q.sideWeight| + 1) * (m + 1)
  have hG0large : 64 ≤ G0 := by
    have h1 : (1 : ℝ) ≤ (|Q.sideWeight| + 1) * (m + 1) := by
      nlinarith [abs_nonneg Q.sideWeight, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    dsimp only [G0]
    nlinarith
  let far := enlargeCoupledFarThreshold derFar G0
  refine ⟨far, fun i u h => herrBase i u (hderBase i u
    (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i sign u hcommon hready t ht
  have hderReady := raiseComparisonThreshold_ready_base hready
  obtain ⟨hlate, _, hlog, hrate⟩ := hderFar i u hcommon hderReady
  have herror := (herrFar i u (hderBase i u hderReady) hcommon).1
  have hspeed : 64 ≤ (A.test i).path.rate p u := by
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons p
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact hG0large.trans h
  have hgap : ∀ r, p < r → G0 ≤
      (A.test i).path.referenceLog p u - (A.test i).path.referenceLog r u := by
    intro r hr
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons p r hr
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    change G0 ≤ (A.test i).path.referenceLog p u + -1 * (A.test i).path.referenceLog r u at h
    linarith
  obtain ⟨X, hX, hpositive, hnorm⟩ := firstBandBiasedBarrier_slice_derivative Q hp hU
    hanalytic hbounded hcommon hlate herror hrate hspeed hlog hgap ht.1 ht.2
  refine ⟨_, by nlinarith, hX, ?_⟩
  have habs : |-lateralSign sign * X.im| ≤ ‖X‖ := by
    rw [abs_mul, abs_neg]
    have hs : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
    rw [hs, one_mul]
    exact Complex.abs_im_le_norm X
  simpa only [Real.norm_eq_abs] using habs.trans hnorm

/-- Negative vertical derivatives imply uniqueness of a barrier zero
throughout the good-to-side interval. -/
theorem strictAntiOn_of_negative_slice_derivatives {f : ℝ → ℝ} {a b : ℝ}
    (hderivative : ∀ t ∈ Ico a b, ∃ d : ℝ, d < 0 ∧ HasDerivAt f d t) :
    StrictAntiOn f (Ico a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Ico a b)
  · intro t ht
    obtain ⟨d, _, hd⟩ := hderivative t ht
    exact hd.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨d, hnegative, hd⟩ := hderivative t (interior_subset ht)
    rwa [hd.deriv]

end Hilbert16.PackageProofs.HolomorphicProxies
