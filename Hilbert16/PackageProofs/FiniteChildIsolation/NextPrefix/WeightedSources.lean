import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamWeights
/-!
# Multiplication by a bounded source weight

A weight of norm at most one preserves the original source mechanism,
cost comparison, precision and prefactor without an additional loss.
Source: 03-separation.tex:174–205,270–294,379–411.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

def weightedSource {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (s : PacketSource E sign j H) (w : ℂ → ℂ)
    (hw_le : ∀ z, T.geometry.commonStart < z.re → ‖w z‖ ≤ 1) :
    PacketSource E sign j H where
  mechanism := s.mechanism
  value := fun z => w z * s.value z
  support := by
    intro z hz
    have hnz : s.value z ≠ 0 := by
      intro hzero
      apply hz
      simp [hzero]
    exact s.support (Function.mem_support.mpr hnz)
  cost := s.cost
  costLower := s.costLower
  costLower_positive := s.costLower_positive
  cost_comparison := by
    intro z hz hready hval
    have hnz : s.value z ≠ 0 := by
      intro hzero
      apply hval
      simp [hzero]
    exact s.cost_comparison z hz hready hnz
  cost_positive := by
    intro z hz hready hval
    have hnz : s.value z ≠ 0 := by
      intro hzero
      apply hval
      simp [hzero]
    exact s.cost_positive z hz hready hnz
  prefactor := s.prefactor
  prefactor_positive := s.prefactor_positive
  precision := s.precision
  precision_positive := s.precision_positive
  estimate := by
    intro z hz hready
    have hstart : T.geometry.commonStart < z.re := by
      simpa only [T.geometry.common_start] using hz.1
    have hw := hw_le z hstart
    have hs := s.estimate z hz hready
    rw [norm_mul]
    calc ‖w z‖ * ‖s.value z‖ ≤ 1 * ‖s.value z‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    _ = ‖s.value z‖ := one_mul _
    _ ≤ s.prefactor * Real.exp (-s.precision * s.cost z) := hs

theorem weightedSource_support_subset {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (s : PacketSource E sign j H) (w : ℂ → ℂ)
    (hw : ∀ z, T.geometry.commonStart < z.re → ‖w z‖ ≤ 1) :
    Function.support (weightedSource s w hw).value ⊆ Function.support s.value := by
  intro z hz hzero
  exact hz (by change w z * s.value z = 0; rw [hzero, mul_zero])

theorem weightedSource_band_owned {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {H : RateThreshold m} {p : Fin m}
    (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar)
    (sign : Bool) (j : Fin m) (hj : j ≤ p) (s : PacketSource E sign j H)
    (hsupp : Function.support s.value ⊆ (T.geometry.room sign j).domain) :
    let weighted := weightedSource s (bandWeight rule sign j hj)
      (fun z hz => norm_bandWeight_le_one rule sign j hj hz)
    Function.support weighted.value ⊆ (T.geometry.room sign j).domain ∧
      (∀ z, weighted.value z ≠ 0 → j < p →
        signedHeight sign z < (T.geometry.room sign j).good z.re +
          (T.geometry.room sign j).collarWidth z.re) := by
  intro weighted
  have hsupport : Function.support weighted.value ⊆ (T.geometry.room sign j).domain :=
    (weightedSource_support_subset s _ _).trans hsupp
  refine ⟨hsupport, ?_⟩
  intro z hn hjp
  have hz := hsupport hn
  have hw : bandWeight rule sign j hj z ≠ 0 := by
    intro hzero
    apply hn
    change bandWeight rule sign j hj z * s.value z = 0
    rw [hzero, zero_mul]
  exact bandWeight_stops_at_join rule sign hj hjp hz.1 hw

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
