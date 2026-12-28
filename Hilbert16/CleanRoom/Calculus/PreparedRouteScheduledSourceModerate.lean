import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
/-! # Two-sided monomial bounds on the independent product -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {s : ℕ → ℕ} {z : ℕ → Space (D.n + D.k)}
  {γ β : Space D.m}

/-- The two inequalities hold at the same current scale tuple,
with one power on the entire neighborhood. This includes the case
where the reference samples are the images of a later suffix.
Source: `05-elimination.tex:120–131,156–173,283–304,436–443`. -/
def SourceModerate (D : ScheduledPreparedEndpoint source) (γ β : Space D.m) : Prop :=
  ∃ N : ℕ, ∀ᶠ x in D.sourceFilter,
    monomialValue D.field β x ^ N ≤ monomialValue D.field γ x ∧
    monomialValue D.field β x ^ N ≤ (monomialValue D.field γ x)⁻¹

theorem NearSamples.source_moderate (near : D.NearSamples s z) (strict : StrictMono s) (uncut : D.NoCut)
    (moderate : Factors.moderate γ (D.field.scale ∘ z) (monomialValue D.field β ∘ z)) :
    D.SourceModerate γ β := by
  obtain ⟨N, both⟩ := moderate
  obtain ⟨t, C, _, _, points, good⟩ := near.correct strict uncut both
  let W : PacketRegimeWitness D.field.core := C.result.anchors
  have read (a : ℕ) : D.field.scale (z (t a)) = W.flag.scale a := by
    refine (congrArg D.field.scale (points a).symm).trans ?_
    change D.field.scale (W.point a) = _
    funext j
    rw [RealPacketField.scale_eq_real _ _ (W.admissible a),
      D.field.core.realScale_identity _ (W.admissible a)]
    exact (W.flag_scale a j).symm
  have lower : ∀ᶠ a in atTop, Factors.exponential β (W.flag.scale a) ^ N ≤
      Factors.exponential γ (W.flag.scale a) := by
    refine Eventually.of_forall fun a => ?_
    rw [← read]
    exact (good a).1
  have upper : ∀ᶠ a in atTop, Factors.exponential β (W.flag.scale a) ^ N ≤
      Factors.exponential (-γ) (W.flag.scale a) := by
    refine Eventually.of_forall fun a => ?_
    rw [← read, Factors.exponential_neg]
    exact (good a).2
  refine ⟨N, uncut.source_test ?_⟩
  intro B
  filter_upwards [Factors.exponential_power_transfer W.flag B.flag lower,
    Factors.exponential_power_transfer W.flag B.flag upper] with a lo hi
  have current : D.field.scale (B.point a) = B.flag.scale a := by
    funext j
    rw [RealPacketField.scale_eq_real _ _ (B.admissible a),
      D.field.core.realScale_identity _ (B.admissible a), ← B.flag_scale]
  rw [Factors.exponential_neg] at hi
  change Factors.exponential β (D.field.scale (B.point a)) ^ N ≤ Factors.exponential γ (D.field.scale (B.point a)) ∧
    Factors.exponential β (D.field.scale (B.point a)) ^ N ≤ (Factors.exponential γ (D.field.scale (B.point a)))⁻¹
  rw [current]
  exact ⟨lo, hi⟩

theorem SourceModerate.at_samples (moderate : D.SourceModerate γ β) (near : D.NearSamples s z)
    (strict : StrictMono s) :
    Factors.moderate γ (D.field.scale ∘ z) (monomialValue D.field β ∘ z) := by
  obtain ⟨N, both⟩ := moderate
  exact ⟨N, (near.tendsto_source strict).eventually both⟩

#print axioms NearSamples.source_moderate
#print axioms SourceModerate.at_samples

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
