import Hilbert16.ChartRoomContinuation.InitialCompactRange
/-! # The initial chart's common compact interpolation range -/

noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Filter Metric Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b}

/-- A compact range and amplitude bound shared by all interpolants in an
ordinary room. Source: `04-calculus.tex:46–52,711–727,751–786`. -/
structure ChartInterpolationRange (E : FlagChartExtension C) (O : OrdinaryRoom n b) where
  carrier : Set (ComplexSpace n)
  compact : IsCompact carrier
  chart : carrier ⊆ E.domain
  in_room : carrier ⊆ O.larger
  tolerance : ℝ
  tolerance_positive : 0 < tolerance
  contains : ∀ (Q : OrdinaryInterpolationRequest n b), Q.room = O →
    ∀ (S : OrdinaryInterpolationScheme Q) (D : OrdinaryInterpolationDatum Q)
      (bump : ℝ), 0 < bump → bump ≤ S.scale →
      ∀ I : LowerJetInterpolant Q D S.scale bump S.constant,
        ((Q.matchOrder + 3 : ℕ) : ℝ) * S.constant * interpolationAmplitude D bump < tolerance →
        ∀ z ∈ interpolationStrip Q.width, |z.im| ≤ 1 → I.test.value z ∈ carrier

/-- The compact range can be chosen from the ordinary room before any
thresholds or sample points are fixed. -/
theorem chartInterpolationRange_exists (E : FlagChartExtension C) (O : OrdinaryRoom n b)
    (realInside : ∀ t : Space n, complexify t ∈ O.larger → t ∈ Metric.ball b E.radius) :
    Nonempty (ChartInterpolationRange E O) := by
  obtain ⟨range, compact, chart, inRoom, tolerance, positive, contains⟩ :=
    chartInterpolation_compact_region_of_room E O realInside
  exact ⟨⟨range, compact, chart, inRoom, tolerance, positive, contains⟩⟩

end Hilbert16.InversePackets.DatumEstimates
