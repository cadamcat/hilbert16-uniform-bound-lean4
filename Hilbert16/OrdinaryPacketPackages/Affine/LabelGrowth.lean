import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Anchors
import Hilbert16.OrdinaryPacketPackages.Affine.Bounds
import Hilbert16.OrdinaryPacketPackages.Affine.Coefficients
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Growth
import Hilbert16.OrdinaryPacketPackages.Affine.Jets
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
import Hilbert16.OrdinaryPacketPackages.Affine.Words
/-!
# Request-level label growth under an affine ordinary change

Growth of the labels of the pushed request on an old family gives growth of the
labels of the new request on the carried family, at a constant depending only on
the new request and the old constant.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} (b c : Space n)
  (L : Space n ≃L[ℝ] Space n) {C : PacketCore Tag F n b}

/-- The growth constant of a new request from the old constant of its push. -/
def pulledGrowth (Lr : PacketRequest m n k c) (K : ℝ) : ℝ :=
  pulledConstant L Lr.derivatives (max 1 K)

theorem old_growth_le {K s e x : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e) (h : x ≤ K * s + K * e) :
    x ≤ max 1 K * s + max 1 K * e := by
  have hK := le_max_right 1 K
  nlinarith

theorem old_side_le {K s x : ℝ} (hs : 0 ≤ s) (h : x ≤ K * s) : x ≤ max 1 K * s := by
  have hK := le_max_right 1 K
  nlinarith

variable {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)}

theorem mem_pushWords_of_coeff {Lr : PacketRequest m n k c} {w : List (ComplexDerivativeSlot (n + k))}
    (hw : w ∈ Lr.derivatives) {σ : Fin w.length → ComplexDerivativeSlot (n + k)}
    (hσ : wordCoeff L w (List.ofFn σ) ≠ 0) :
    List.ofFn σ ∈ (pushRequest b c L Lr).derivatives :=
  (mem_pushWords L).mpr ⟨w, hw, hσ⟩

/-- Label growth of the pushed request gives label growth of the new request.
The logarithm floor preserves the starting time, and each summand in
the affine expansion is read at the same requested occurrence.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,245–313. -/
theorem pullLabelGrowth {Lr : PacketRequest m n k c} {K : ℝ}
    (h : PacketLabelGrowth A E (pushRequest b c L Lr) K) :
    PacketLabelGrowth (pullControlled b c L A) (fun i => pullEvaluation b c L (E i)) Lr
      (pulledGrowth c L Lr K) := by
  obtain ⟨H, keys, estimates⟩ := h
  let J := withLogFloor H (logFloor A)
  have original (i : ι) (u : ℝ)
      (time : ((pullControlled b c L A).test i).InWindow J u) :
      (A.test i).InWindow H u :=
    ⟨time.1, (withLogFloor_ready time.2).1⟩
  have pos : 0 < max 1 K := lt_max_of_lt_left one_pos
  have budget := add_log_le_pulledConstant L Lr.derivatives pos
  refine ⟨J, withLogFloor_expressions keys A.logarithm_comparisons,
    { raw_growth := ?_, side_growth := ?_, background_raw_growth := ?_,
      background_raw_side := ?_ }⟩
  · intro i sign j α word hw z region
    have scale := one_le_scale_of_floor A i region.1.1 region.1.2.2
    have nonneg := enteringExceptional_nonneg (A.test i).path j
    refine logPlusNorm_expand_absorb L _ word z pos scale nonneg
      (max_wordMass_le L hw) budget ?_
    intro σ ne
    exact old_growth_le (zero_le_one.trans scale) nonneg
      (estimates.raw_growth i sign j α _ (mem_pushWords_of_coeff b c L hw ne) z
        ⟨⟨region.1.1, original i _ region.1.2⟩, region.2⟩)
  · intro i sign j α word hw z region demand
    have scale := one_le_scale_of_floor A i
      (BandRoom.fringe_subset_belowSide _ region.1) region.2.2
    refine logPlusNorm_expand_absorb_zero L _ word z pos scale (max_wordMass_le L hw) budget ?_
    intro σ ne
    exact old_side_le (zero_le_one.trans scale)
      (estimates.side_growth i sign j α _ (mem_pushWords_of_coeff b c L hw ne) z
        ⟨region.1, original i _ region.2⟩ demand)
  · intro i sign j α l requested word hw z below time demand
    have scale := one_le_scale_of_floor A i below time.2
    have nonneg := enteringExceptional_nonneg (A.test i).path j
    refine logPlusNorm_expand_absorb L _ word z pos scale nonneg
      (max_wordMass_le L hw) budget ?_
    intro σ ne
    exact old_growth_le (zero_le_one.trans scale) nonneg
      (estimates.background_raw_growth i sign j α l requested _
        (mem_pushWords_of_coeff b c L hw ne) z below (original i _ time) demand)
  · intro i sign j α l requested word hw z fringe time demand
    have scale := one_le_scale_of_floor A i (BandRoom.fringe_subset_belowSide _ fringe) time.2
    refine logPlusNorm_expand_absorb_zero L _ word z pos scale (max_wordMass_le L hw) budget ?_
    intro σ ne
    exact old_side_le (zero_le_one.trans scale)
      (estimates.background_raw_side i sign j α l requested _
        (mem_pushWords_of_coeff b c L hw ne) z fringe (original i _ time) demand)

/-- A growth extension of new requests pushes to a growth extension of old requests. -/
theorem pushRequest_growthExtension {Lr R' : PacketRequest m n k c}
    (h : Lr.GrowthExtension R') :
    (pushRequest b c L Lr).GrowthExtension (pushRequest b c L R') where
  refines := pushRequest_refines h.refines
  retainedJoins := h.retainedJoins
  derivatives := pushWords_mono L h.derivatives
  maximumJoinEpsilon := h.maximumJoinEpsilon
  normalizations := h.normalizations
  jetOrder := h.jetOrder
  taylorOrder := h.taylorOrder
  backstep := h.backstep
  angularBufferPowers := h.angularBufferPowers
  safeIntervalLength := h.safeIntervalLength
  collarWindowConstant := h.collarWindowConstant

end Hilbert16.OrdinaryPacketPackages
