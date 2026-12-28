import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.ChartFrameRawSource
import Hilbert16.RawPackets.Pending.FrameAtomFlagSeed
import Hilbert16.RawPackets.Pending.FrameBackgroundEvaluation
import Hilbert16.RawPackets.Pending.RawSourceEvaluation
set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/-- A covered member on a chart frame is evaluated at the prescribed context
lifts, with its background raws given by the chart formulas.
Source: `03-separation.tex:62–112`; `04-calculus.tex:90–158`. -/
theorem frameAtom_chartEvaluation_exists (hE : FlagChartRegular E)
    {core : PacketCore (FlagLift F) F n b}
    (hframe : core.backgroundAtlas = flagFrameBackgroundAtlas E hE)
    (Y : FrameAtom core) (source : ChartFrameRawSource E Y.core)
    {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (seed : PacketEvaluation core T) (H : RateThreshold m)
    (hcov : ChartRawCovered Y.core.toPacketAtlas T H)
    (hready : ∀ sign j z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re)
    (hroom : R.ordinary.larger ⊆ E.domain) :
    ∃ evaluation : PacketEvaluation Y.core T,
      evaluation.lift = seed.lift ∧ ChartFrameBackgroundEvaluation E hE evaluation := by
  classical
  obtain ⟨flag, hflag⟩ := frameAtom_flagSeed_exists Y T seed.flag
  let raw := Classical.choice
    (chartFrameRawSource_rawEvaluation_exists source T flag H hcov hready hroom)
  obtain ⟨evaluation, hlift, hbackground⟩ := frameBackgroundEvaluation_exists E hE
    (Y.backgroundAtlas_frame.trans hframe) T
    (fun sign j z hz => ⟨(T.room_ordinary_range hz).1,
      hroom (T.room_ordinary_range hz).2⟩) (flag.extend raw)
  exact ⟨evaluation, hlift.trans hflag, hbackground⟩

/-- All members are evaluated on the same already selected controlled family
and retain its prescribed context lifts. No further test restriction is made.
Source: `03-separation.tex:91–112`; `04-calculus.tex:90–158`. -/
theorem frameCohort_chartEvaluations_exists (hE : FlagChartRegular E)
    {core : PacketCore (FlagLift F) F n b}
    (hframe : core.backgroundAtlas = flagFrameBackgroundAtlas E hE)
    {β : Type} (member : β → FrameAtom core)
    (source : ∀ c, ChartFrameRawSource E (member c).core)
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (seed : ∀ i, PacketEvaluation core (T.test i)) (H : RateThreshold m)
    (hcov : ∀ c i, ChartRawCovered (member c).core.toPacketAtlas (T.test i) H)
    (hready : ∀ i sign j z, z ∈ ((T.test i).geometry.room sign j).domain →
      H.Ready (T.test i).path z.re) (hroom : R.ordinary.larger ⊆ E.domain) :
    ∀ c, ∃ evaluation : ∀ i, PacketEvaluation (member c).core (T.test i),
      (∀ i, ChartFrameBackgroundEvaluation E hE (evaluation i)) ∧
        ∀ i sign j, (evaluation i).lift sign j = (seed i).lift sign j := by
  classical
  intro c
  choose evaluation hlift hbackground using fun i =>
    frameAtom_chartEvaluation_exists hE hframe (member c) (source c) (T.test i)
      (seed i) H (hcov c i) (hready i) hroom
  exact ⟨evaluation, hbackground, fun i sign j => congrFun (congrFun (hlift i) sign) j⟩

end Hilbert16.RawPackets
