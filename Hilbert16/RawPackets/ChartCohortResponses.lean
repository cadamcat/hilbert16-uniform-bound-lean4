import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.RawPackets.CoveredFamilyChartResponse
noncomputable section
namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- A concrete chart response recipe accepts a common coverage threshold on
the supplied family before making its room restriction. It keeps every
member's coverage and readiness at that same threshold, along with the
planned bounds, growth, chart rooms and re-evaluation witness.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–70,90–158`. -/
abbrev ChartCohortPlannedResponses (J : FlagRawJet A word array E) (hm : 0 < m)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (J.toCore hm) R)
    (g : PacketRequest m n k b → ℝ) : Prop :=
  ∀ (β : Type) (member : β → PacketCore (FlagLift F) F n b)
    (R : PacketRequest m n k b) (ι : Type)
    (T : ControlledPacketTests F b (plan R).working ι),
    T.Covers (plan R).comparisons → (∀ i, ChartTestRooms E (T.test i)) →
    ∀ seed : ∀ i, PacketFlagEvaluation (J.toCore hm) (T.test i),
    ∀ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) →
      (∀ i, ChartCovered J (T.test i) H) →
      (∀ c i, ChartRawCovered (member c).toPacketAtlas (T.test i) H) →
    ∃ response : FlagPacketResponse T seed, response.CoversSeedWindow ∧
      (∀ t ht, (response.bounds.transition t ht).truncation = (plan R).truncation t ht) ∧
      (∀ l sign j t ht matchAt,
        (response.bounds.background_transition l sign j t ht matchAt).truncation =
          (plan R).backgroundTruncation l sign j t ht matchAt) ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension R →
        PacketLabelGrowth response.family response.evaluation L (g L)) ∧
      (∀ i, ChartTestRooms E (response.family.test i)) ∧
      (∃ seed₀ : ∀ i, PacketEvaluation (J.toCore hm) (response.family.test i),
        ∀ i, ChartReevaluation J hm (response.family.test i)
          (seed₀ i) (response.evaluation i)) ∧
      (∀ c i, ChartRawCovered (member c).toPacketAtlas (response.family.test i) H) ∧
      (∀ i sign j z, z ∈ ((response.family.test i).geometry.room sign j).domain →
        H.Ready (response.family.test i).path z.re) ∧
      response.KeepsJoins

end Hilbert16.RawPackets
