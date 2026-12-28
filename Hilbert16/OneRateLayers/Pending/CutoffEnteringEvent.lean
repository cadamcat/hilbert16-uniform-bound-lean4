import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.CutoffEnteringAffine
/-! # Numerical tails for guarded entering costs at cutoff sources -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint

/-- The same fixed source event gives an entering-cost event after decreasing
its numerical loss level. The additional readiness condition is retained.
Source: `03-separation.tex:149–172,174–204`; `04-calculus.tex:407–429`. -/
theorem cutoff_enteringExceptional_eventually
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {core : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) {Ev : ∀ i, PacketEvaluation core (T.test i)}
    (U : UniformPacketBounds T Ev) (D : FixedSourceLossData T Ev U)
    (hEvent : FixedSourceLossEvent T Ev U D) :
    ∀ epsilon : ℝ, 0 < epsilon → EventuallyInFamilyThreshold T (fun K H =>
      0 ≤ K ∧ ((∀ e ∈ U.threshold.comparisons, e ∈ H.comparisons) →
        ∀ (s : PacketSourceIndex U), s.term.mechanism.joinIndex = none →
        ∀ (z : ℂ), z ∈ s.active → H.Ready (T.test s.member).path z.re →
        ∀ (sign : Bool) (j : Fin m),
          z ∈ ((T.test s.member).geometry.room sign j).belowSide →
          z ∉ ((T.test s.member).geometry.room sign j).fringe →
          (T.test s.member).path.enteringExceptional j ≤ epsilon * s.term.cost z + K)) := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := cutoff_enteringExceptional_le_affine_of_scale T U
  intro epsilon hepsilon
  let eta := epsilon / (C₂ + 1)
  have hden : 0 < C₂ + 1 := by linarith
  have heta : 0 < eta := div_pos hepsilon hden
  have hproduct : C₂ * eta ≤ epsilon := by
    have heq : (C₂ + 1) * eta = epsilon := by
      dsimp [eta]
      field_simp
    nlinarith [heta.le]
  obtain ⟨L₀, H₀, hallowed, htail⟩ := hEvent eta heta
  let L := max L₀ 0
  have hL0 : 0 ≤ L := le_max_right _ _
  have hL : L₀ ≤ L := le_max_left _ _
  have hbase0 : 0 ≤ C₂ + C₂ * L := add_nonneg hC₂0 (mul_nonneg hC₂0 hL0)
  refine ⟨C₂ + C₂ * L, H₀, hallowed, ?_⟩
  intro K H hK hH
  refine ⟨le_trans hbase0 hK, ?_⟩
  intro hbaseline s hs z hz hready sign j hb hf
  have Q := (htail L H hL hH).2 hbaseline
  have hcost : 0 < s.term.cost z := s.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2
  have hX0 : 0 ≤ eta * s.term.cost z + L :=
    add_nonneg (mul_nonneg heta.le hcost.le) hL0
  have hpoint := hC₂ s hs z hz ((T.test s.member).cut_le_re_of_mem_room (PacketSourceIndex.mem_room_of_mem_active hz)) (eta * s.term.cost z + L) hX0
    (fun l hl => Q.cutoff_scale_loss s hs s.sign s.band l hl z hz hready
      (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz))
    sign j hb hf
  have hmul := mul_le_mul_of_nonneg_right hproduct hcost.le
  nlinarith [hpoint, hmul]

end Hilbert16.OneRateLayers
