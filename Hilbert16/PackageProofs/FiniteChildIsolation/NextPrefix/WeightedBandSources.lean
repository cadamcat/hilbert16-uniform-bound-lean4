import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamWeightPins
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamWeights
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.WeightedSources
/-!
# Ownership of weighted band sources

Multiplying by the original band weight preserves support in the band and
stops every inner source strictly before the top of its selected collar.
Source: 03-separation.tex:174–205,270–294,379–411.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
  {E : PacketEvaluation C T} {H : RateThreshold m} {sign : Bool} {p j : Fin m}

theorem weightedSource_in_band (s : PacketSource E sign j H) (w : ℂ → ℂ)
    (hw : ∀ z, T.geometry.commonStart < z.re → ‖w z‖ ≤ 1)
    (hsupp : Function.support s.value ⊆ (T.geometry.room sign j).domain) :
    Function.support (weightedSource s w hw).value ⊆ (T.geometry.room sign j).domain := by
  intro z hz
  have hnz : s.value z ≠ 0 := by
    intro h
    exact (Function.mem_support.mp hz) (by simp [weightedSource, h])
  exact hsupp (Function.mem_support.mpr hnz)

theorem weightedBandSource_stops (rule : ∀ sign (j : Fin m), j < p →
      SeamCutoff (T.geometry.room sign j).collar) (hj : j ≤ p)
    (s : PacketSource E sign j H)
    (hsupp : Function.support s.value ⊆ (T.geometry.room sign j).domain)
    (z : ℂ) (hnz : (weightedSource s (bandWeight rule sign j hj)
      (fun z hz => norm_bandWeight_le_one rule sign j hj hz)).value z ≠ 0) (hjp : j < p) :
    signedHeight sign z < (T.geometry.room sign j).good z.re +
      (T.geometry.room sign j).collarWidth z.re := by
  have hs : s.value z ≠ 0 := by intro h; apply hnz; simp [weightedSource, h]
  have hw : bandWeight rule sign j hj z ≠ 0 := by intro h; apply hnz; simp [weightedSource, h]
  have hz := hsupp (Function.mem_support.mpr hs)
  have hstart : (T.geometry.room sign j).start < z.re := hz.1
  exact bandWeight_stops_at_join rule sign hj hjp hstart hw


theorem finite_source_count_bound {m : ℕ} (p : Fin m) (count : Fin (p.val + 1) → ℕ)
    (N : ℕ) (hcount : ∀ j, count j ≤ N) :
    (∑ j, count j) + p.val ≤ m * N + m := by
  have hsum : (∑ j, count j) ≤ (p.val + 1) * N := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hcount j)
  have hmul : (p.val + 1) * N ≤ m * N := Nat.mul_le_mul_right N p.isLt
  omega

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
