import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamWeightGeometry
import Hilbert16.PackageProofs.WeightedMaximum.NamedPieces
/-!
# Support and separation of the original join sources

A source with the selected join mechanism is supported on that original
collar. It lies in the next band and vanishes on every other collar and on
the closed pure pieces.
Source: 03-separation.tex:174–205,270–294,379–411.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
  {E : PacketEvaluation C T} {H : RateThreshold m} {sign : Bool}

theorem joinSource_in_collar {j : Fin m} {hj : j.val + 1 < m}
    (s : PacketSource E sign ⟨j.val + 1, hj⟩ H)
    (hmech : s.mechanism = .join j (Nat.lt_succ_self _)) :
    Function.support s.value ⊆ (T.geometry.room sign j).collar := by
  intro z hz
  have h := s.support hz
  rw [hmech] at h
  exact h

theorem joinSource_in_next_band {j : Fin m} {hj : j.val + 1 < m}
    (s : PacketSource E sign ⟨j.val + 1, hj⟩ H)
    (hmech : s.mechanism = .join j (Nat.lt_succ_self _)) :
    Function.support s.value ⊆ (T.geometry.room sign ⟨j.val + 1, hj⟩).domain := by
  intro z hz
  exact Hilbert16.PackageProofs.WeightedMaximum.next_band_of_collar T.geometry hj
    (joinSource_in_collar s hmech hz)

theorem joinSource_stops_at_next_join {j : Fin m} {hj : j.val + 1 < m}
    (s : PacketSource E sign ⟨j.val + 1, hj⟩ H)
    (hmech : s.mechanism = .join j (Nat.lt_succ_self _)) {z : ℂ}
    (hn : s.value z ≠ 0) :
    signedHeight sign z < (T.geometry.room sign ⟨j.val + 1, hj⟩).good z.re +
      (T.geometry.room sign ⟨j.val + 1, hj⟩).collarWidth z.re := by
  have hz := joinSource_in_collar s hmech hn
  have hstart : T.geometry.commonStart < z.re := by
    simpa only [T.geometry.common_start] using hz.1.1
  have hs' : (T.geometry.room sign ⟨j.val + 1, hj⟩).start < z.re := by
    rwa [T.geometry.common_start]
  have hw' := (T.geometry.room sign ⟨j.val + 1, hj⟩).collar_positive z.re hs'
  have hsep := collar_edges_separated T.geometry sign hstart
    (show j < (⟨j.val + 1, hj⟩ : Fin m) from Nat.lt_succ_self _)
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hz.2
  linarith

theorem joinSource_zero_on_other_collar {j j₀ : Fin m} {hj : j.val + 1 < m}
    (s : PacketSource E sign ⟨j.val + 1, hj⟩ H)
    (hmech : s.mechanism = .join j (Nat.lt_succ_self _)) (hne : j ≠ j₀)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j₀).collar) : s.value z = 0 := by
  have hstart : T.geometry.commonStart < z.re := by
    simpa only [T.geometry.common_start] using hz.1.1
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hz.2
  by_contra hn
  have hjc := joinSource_in_collar s hmech hn
  obtain ⟨hjlow, hjhigh⟩ := abs_lt.mp hjc.2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsep := collar_edges_separated T.geometry sign hstart hlt
    linarith
  · have hsep := collar_edges_separated T.geometry sign hstart hgt
    linarith

theorem joinSource_zero_on_closed_piece {j j₀ p : Fin m} {hj : j.val + 1 < m}
    (s : PacketSource E sign ⟨j.val + 1, hj⟩ H)
    (hmech : s.mechanism = .join j (Nat.lt_succ_self _)) (hjp : j < p)
    {z : ℂ} (hz : z ∈ coupledClosedInterior T.geometry sign j₀ p) : s.value z = 0 := by
  have hstart : T.geometry.commonStart < z.re := by
    simpa only [T.geometry.common_start] using hz.1.1
  by_contra hn
  have hjc := joinSource_in_collar s hmech hn
  obtain ⟨hjlow, hjhigh⟩ := abs_lt.mp hjc.2
  by_cases hlt : j < j₀
  · have hj0pos : 0 < j₀.val := by have := hlt; omega
    let prev : Fin m := ⟨j₀.val - 1, by have := j₀.isLt; omega⟩
    have hspre : j ≤ prev := by change j.val ≤ j₀.val - 1; have := hlt; omega
    have hmono := seam_collar_upper_mono T.geometry sign hstart hspre
    have hbound := hz.2.1 hj0pos
    linarith
  · have hge : j₀ ≤ j := le_of_not_gt hlt
    have hbound := hz.2.2 (hge.trans_lt hjp)
    have hmono := seam_collar_lower_mono T.geometry sign hstart hge
    linarith

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
