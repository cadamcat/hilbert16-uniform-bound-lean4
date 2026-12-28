import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Restriction of a packet source to its original band room

Zero extension outside the original room supplies the required support while
preserving the mechanism, cost, precision and prefactor.
Source: 03-separation.tex:174–205,379–411,1065–1116; 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

def packetSource_restrictToRoom {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {H : RateThreshold m} (s : PacketSource E sign j H) : PacketSource E sign j H := by
  classical
  exact {
  mechanism := s.mechanism
  value := fun z => if z ∈ (T.geometry.room sign j).domain then s.value z else 0
  support := by
    intro z hz
    have hroom : z ∈ (T.geometry.room sign j).domain := by
      by_contra hnot
      have hzero : (if z ∈ (T.geometry.room sign j).domain then s.value z else 0) = 0 := by
        simp [hnot]
      exact hz hzero
    have hsource : z ∈ Function.support s.value := by
      change s.value z ≠ 0
      intro hzero
      apply hz
      simp [hroom, hzero]
    exact s.support hsource
  cost := s.cost
  costLower := s.costLower
  costLower_positive := s.costLower_positive
  cost_comparison := by
    intro z hz hready hne
    exact s.cost_comparison z hz hready (by
      intro hzero
      apply hne
      simp [hzero])
  cost_positive := by
    intro z hz hready hne
    exact s.cost_positive z hz hready (by
      intro hzero
      apply hne
      simp [hzero])
  prefactor := s.prefactor
  prefactor_positive := s.prefactor_positive
  precision := s.precision
  precision_positive := s.precision_positive
  estimate := by
    intro z hz hready
    simpa [hz] using s.estimate z hz hready
  }

theorem packetSource_restrictToRoom_support {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {H : RateThreshold m} (s : PacketSource E sign j H) :
    Function.support (packetSource_restrictToRoom s).value ⊆
      (T.geometry.room sign j).domain := by
  classical
  intro z hz
  change (if z ∈ (T.geometry.room sign j).domain then s.value z else 0) ≠ 0 at hz
  by_contra hnot
  simp [hnot] at hz

/-- Zero extension of a source outside a given set keeps its mechanism, cost, precision and
prefactor. Source: 03-separation.tex:174–205; 04-calculus.tex:101–127. -/
def packetSource_restrictTo {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {H : RateThreshold m} (D : Set ℂ) (s : PacketSource E sign j H) :
    PacketSource E sign j H := by
  classical
  exact {
  mechanism := s.mechanism
  value := fun z => if z ∈ D then s.value z else 0
  support := by
    intro z hz
    have hsource : z ∈ Function.support s.value := by
      change s.value z ≠ 0
      intro hzero
      apply hz
      simp [hzero]
    exact s.support hsource
  cost := s.cost
  costLower := s.costLower
  costLower_positive := s.costLower_positive
  cost_comparison := by
    intro z hz hready hne
    exact s.cost_comparison z hz hready (by
      intro hzero
      apply hne
      simp [hzero])
  cost_positive := by
    intro z hz hready hne
    exact s.cost_positive z hz hready (by
      intro hzero
      apply hne
      simp [hzero])
  prefactor := s.prefactor
  prefactor_positive := s.prefactor_positive
  precision := s.precision
  precision_positive := s.precision_positive
  estimate := by
    intro z hz hready
    by_cases hD : z ∈ D
    · simpa [hD] using s.estimate z hz hready
    · simpa [hD] using mul_nonneg s.prefactor_positive.le (Real.exp_pos _).le
  }

theorem packetSource_restrictTo_value_of_mem {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {H : RateThreshold m} {D : Set ℂ} (s : PacketSource E sign j H) {z : ℂ} (hz : z ∈ D) :
    (packetSource_restrictTo D s).value z = s.value z := by
  simp [packetSource_restrictTo, hz]

theorem packetSource_restrictTo_value_of_not_mem {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {H : RateThreshold m} {D : Set ℂ} (s : PacketSource E sign j H) {z : ℂ} (hz : z ∉ D) :
    (packetSource_restrictTo D s).value z = 0 := by
  simp [packetSource_restrictTo, hz]

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
