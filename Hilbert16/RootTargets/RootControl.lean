import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.RootTargets.RootFamily
import Hilbert16.RootTargets.RootFormula
import Hilbert16.RootTargets.RootGeometry
import Hilbert16.RootTargets.RootOverlap
import Hilbert16.RootTargets.RootPacket
/-
Finite-request control for a first-band coupling.

No index precedes the first band, so retained joins, source support and join
cutoffs are vacuous, and the selected normalization is the empty list. The
coupled domain is open, the two lateral values agree, and the two rates
agree. Clock and gap comparisons are the comparisons already required of
the controlled family. The remaining numerical bounds are uniform data of
that family.
Source: 03-separation.tex:91–112,174–205,278–294.
-/
noncomputable section

namespace Hilbert16.RootTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Uniform numerical bounds not implied by an arbitrary controlled family. -/
structure FirstBandUniformData
    (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) where
  raw_root : ∀ sign, (sign, PacketLabel.root m) ∈ R.labels
  zeroth : [] ∈ R.derivatives
  first : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R.derivatives
  polylogPower : ℕ
  polylog_bound : ∀ i, (A.test i).geometry.polylogPower ≤ polylogPower
  bufferPower : ℕ
  buffer_bound : ∀ i, (A.test i).geometry.bufferPower ≤ bufferPower
  sideWeight : ℝ
  side_weight_bound : ∀ i, (A.test i).geometry.sideWeight ≤ sideWeight
  leading_buffer : ∀ i (r child : Fin m), r ∉ Set.range F.freeNode → r < child →
    0 < F.coefficient r child → (∀ l, l < child → F.coefficient r l = 0) →
    2 * (1 + ∑ l, |F.coefficient r l|) ≤
      (A.test i).geometry.sideWeight * F.coefficient r child
  epsilon : Fin m → ℝ
  epsilon_positive : ∀ j, 0 < epsilon j
  epsilon_fixed : ∀ i j, (A.test i).geometry.epsilon j = epsilon j
  second_order : ∀ i, 2 ≤ (A.test i).geometry.jetOrder
  widthPower : ℕ
  room_widths : ∀ i sign j u, (A.test i).geometry.commonStart < u →
    B.threshold.Ready (A.test i).path u →
    1 / ((1 + (A.test i).path.referenceLog j u) ^ widthPower *
      (A.test i).path.rate j u) ≤
        ((A.test i).geometry.room sign j).sideWidth u ∧
    1 / ((1 + (A.test i).path.referenceLog j u) ^ widthPower *
      (A.test i).path.rate j u) ≤
        ((A.test i).geometry.room sign j).collarWidth u
  marginConstant : ℝ
  marginConstant_positive : 0 < marginConstant
  side_margin : ∀ i sign j u, (A.test i).geometry.commonStart < u →
    B.threshold.Ready (A.test i).path u →
    epsilon j / (marginConstant * (A.test i).path.rate j u ^ 2) ≤
      ((A.test i).geometry.room sign j).collarWidth u

/-- First-band quantitative control from the empty-source coupling. The listed root labels give
the coverage of the admitted first band. -/
def rootQuantitativeControl
    (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    {p : Fin m} (hp : p.val = 0)
    (B : DifferentiatedPacketBounds A E)
    (U : FirstBandUniformData A E B) :
    CoupledQuantitativeControl (rootCoupledFamily A E hp U.raw_root B) where
  far := {
    threshold := B.threshold
    expressions := B.threshold_expressions
    packet_ready := fun _ _ h => h
  }
  raw_labels := by
    intro sign j hj
    have heq : j = p := eq_of_le_root hp hj
    subst heq
    rw [zero_band_raw_label hp (0 : Space m)]
    exact U.raw_root sign
  retained_joins := by
    intro j hj
    exact (not_lt_root hp hj).elim
  normalizations := by
    intro j _hj
    refine ⟨[], ?_, ?_⟩
    · intro r hr
      cases hr
    · intro l
      simp only [List.map_nil, List.sum_nil]
      exact (root_normalization_exponent hp (0 : Space m) l).symm
  zeroth := U.zeroth
  first := U.first
  polylogPower := U.polylogPower
  bufferPower := U.bufferPower
  polylog_bound := U.polylog_bound
  buffer_bound := U.buffer_bound
  sideWeight := U.sideWeight
  side_weight_bound := U.side_weight_bound
  leading_buffer := U.leading_buffer
  epsilon := U.epsilon
  epsilon_positive := U.epsilon_positive
  epsilon_fixed := U.epsilon_fixed
  second_order := U.second_order
  taylor_order := fun hpos => False.elim (Nat.ne_of_gt hpos hp)
  widthPower := U.widthPower
  room_widths := U.room_widths
  marginConstant := U.marginConstant
  marginConstant_positive := U.marginConstant_positive
  side_margin := U.side_margin
  collar_upper := fun hpos => False.elim (Nat.ne_of_gt hpos hp)
  collar_window := fun hpos => False.elim (Nat.ne_of_gt hpos hp)
  domains_open := fun i sign =>
    isOpen_coupledDomain_root (A.test i).geometry sign hp
  value_overlap := by
    intro i z _hz
    exact rootCoupledPacket_value_eq (E i) hp B.threshold
      (root_cover_of_bounds B hp U.raw_root i) z
  rate_overlap := by
    intro i l hl z hz
    exact rootCoupledPacket_rate_eq (E i) hp B.threshold
      (root_cover_of_bounds B hp U.raw_root i) l hl hz
  source_owned := by
    intro _i _sign q
    exact nomatch q
  cutoffLoss := {
    value := fun _ => 0
    nonnegative := fun _ => le_rfl
    tends_zero := tendsto_const_nhds
  }
  join_cutoff_smooth := by
    intro _i _sign j hj
    exact (not_lt_root hp hj).elim
  join_cutoff_loss := by
    intro _i _sign j hj
    exact (not_lt_root hp hj).elim
  clock_comparison := by
    obtain ⟨t, ht, hte⟩ :=
      A.logarithm_comparisons (⟨m - 1, by have := p.isLt; omega⟩ : Fin m)
    exact ⟨t, ht, hte⟩
  gap_comparisons := A.gap_comparisons
  forward_ready := fun hpos => False.elim (Nat.ne_of_gt hpos hp)
  central_overlap := fun hpos => False.elim (Nat.ne_of_gt hpos hp)
  inner_proxies := fun hpos => False.elim (Nat.ne_of_gt hpos hp)

#print axioms rootQuantitativeControl

end Hilbert16.RootTargets
