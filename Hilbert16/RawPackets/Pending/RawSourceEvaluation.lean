import Hilbert16.RawPackets.ChartFrameRawSource
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.RawEvaluation
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.OneRateLayers

/- Unpack the concrete source and its core equality; substitute the core.
ChartRawCovered on J.toCore is definitionally ChartCovered J. Apply the
existing PlannedFrom.rawEvaluation_exists to that actual J and the supplied
seed, coverage, readiness, room inclusion and retained retagging. No new
family threshold or response is selected in this transport.
Source: 04-calculus.tex:90–158;03-separation.tex:62–112. -/
/-- A covered concrete chart raw source extends prescribed flag seeds.
Source: `04-calculus.tex:90–158`; `03-separation.tex:62–112`. -/
theorem chartFrameRawSource_rawEvaluation_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    {core : PacketCore (FlagLift F) F n b} (source : ChartFrameRawSource E core)
    {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (seed : PacketFlagEvaluation core T) (H : RateThreshold m)
    (hcov : ChartRawCovered core.toPacketAtlas T H)
    (hready : ∀ sign j z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re)
    (hroom : R.ordinary.larger ⊆ E.domain) : Nonempty (PacketRawEvaluation seed) := by
  rcases source with ⟨a, K, model, A, word, array, J, hm, rfl, hretag⟩
  exact PlannedFrom.rawEvaluation_exists J hm T seed H hcov hready hroom hretag

end Hilbert16.RawPackets
