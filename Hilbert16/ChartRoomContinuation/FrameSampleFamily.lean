import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.ChartFrameSelectedSample
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.PacketCalculus.EvaluationWindow
/-! # Evaluation of a selected frame family at its prescribed samples -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply

variable {a m n k : ℕ} {Kr : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate Kr} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
  {V : Set (Space k)} {ι : Type}

/-- The output family chosen by the interpolation admits frame evaluations
with the prescribed sample germs. One coverage threshold works for all those
evaluations, without imposing it at the prescribed points.
Source: `03-separation.tex:91–147`, `04-calculus.tex:46–77,95–109,223–241,795–817`. -/
theorem chartFrame_sampleFamily_with_band_lifts (P : ChartFramePacket A word E V)
    (copies : ∀ sign α, let g := P.core.raw sign α
      ∀ tag (r : g.Representative), ∃ s : g.Representative,
        g.tag s = tag ∧ g.domain s = g.domain r ∧ g.value s = g.value r)
    {Q R : PacketRequest m n k b}
    {T : ControlledPacketTests F b (P.data.plan Q).working ι}
    {B : ControlledPacketTests F b (P.data.plan R).working ι}
    (old : ∀ i, PacketEvaluation P.core (T.test i))
    {atoms : List (PacketAtom P.core)} {points : ι → ℂ} {K : ComplexPathLiftControl}
    (out : SelectedRooms E T B points K)
    (inside : ∀ i sign j z, z ∈ ((B.test i).geometry.room sign j).domain →
      (B.test i).ordinary.value z ∈ E.domain)
    (logRegion : ∀ i sign j z, z ∈ ((B.test i).geometry.room sign j).domain →
      ChartLogRegion (B.test i).path j z)
    (someRoom : ∀ i, ∃ sign j, points i ∈ ((T.test i).geometry.room sign j).domain)
    (incident : ∀ i atom, atom ∈ atoms → points i ∈ atom.domain (old i)) :
    ∃ evaluation : ∀ i, PacketEvaluation P.core (B.test i),
      SampleAtoms old evaluation atoms points ∧
        (∀ i, ChartFrameBackgroundEvaluation E P.regular (evaluation i)) ∧
        PacketFamilyCoverage B evaluation ∧
          ∀ i, (evaluation i).lift = fun _ j => flagBandLift (B.test i).path j := by
  obtain ⟨H, numeric, raw⟩ := P.family_coverage R B out.rooms.1
  have one (i : ι) := chartFrameSelectedSample_evaluation_with_band_lifts P copies (old i) (B.free_rules i)
    (out.rooms.1 i) (inside i) (logRegion i) H numeric (raw i) (someRoom i)
    (out.bands i) (out.input i).symm (congrFun (out.freeLog i) (points i)).symm
  choose evaluation threshold lifts frame sample using one
  refine ⟨evaluation, ⟨?_, ?_⟩, frame, ⟨H, ?_, ?_⟩, lifts⟩
  · intro i atom belongs
    exact (sample i atom (incident i atom belongs)).1
  · intro i atom belongs
    exact (sample i atom (incident i atom belongs)).2
  · intro e he
    rcases numeric e he with ⟨j, log⟩ | ⟨j, l, order, gap⟩
    · obtain ⟨r, hr, repr⟩ := B.logarithm_comparisons j
      exact ⟨r, hr, log.trans repr.symm⟩
    · obtain ⟨r, hr, repr⟩ := B.gap_comparisons j l order
      exact ⟨r, hr, gap.trans repr.symm⟩
  · intro i z h
    exact (evaluation i).coverAtOfWindow ⟨h.1, (threshold i).symm ▸ h.2⟩

theorem chartFrame_sampleFamily (P : ChartFramePacket A word E V)
    (copies : ∀ sign α, let g := P.core.raw sign α
      ∀ tag (r : g.Representative), ∃ s : g.Representative,
        g.tag s = tag ∧ g.domain s = g.domain r ∧ g.value s = g.value r)
    {Q R : PacketRequest m n k b}
    {T : ControlledPacketTests F b (P.data.plan Q).working ι}
    {B : ControlledPacketTests F b (P.data.plan R).working ι}
    (old : ∀ i, PacketEvaluation P.core (T.test i))
    {atoms : List (PacketAtom P.core)} {points : ι → ℂ} {K : ComplexPathLiftControl}
    (out : SelectedRooms E T B points K)
    (inside : ∀ i sign j z, z ∈ ((B.test i).geometry.room sign j).domain →
      (B.test i).ordinary.value z ∈ E.domain)
    (logRegion : ∀ i sign j z, z ∈ ((B.test i).geometry.room sign j).domain →
      ChartLogRegion (B.test i).path j z)
    (someRoom : ∀ i, ∃ sign j, points i ∈ ((T.test i).geometry.room sign j).domain)
    (incident : ∀ i atom, atom ∈ atoms → points i ∈ atom.domain (old i)) :
    ∃ evaluation : ∀ i, PacketEvaluation P.core (B.test i),
      SampleAtoms old evaluation atoms points ∧
        (∀ i, ChartFrameBackgroundEvaluation E P.regular (evaluation i)) ∧
          PacketFamilyCoverage B evaluation := by
  obtain ⟨evaluation, sample, frame, covered, _⟩ :=
    chartFrame_sampleFamily_with_band_lifts P copies old out inside logRegion someRoom incident
  exact ⟨evaluation, sample, frame, covered⟩

#print axioms chartFrame_sampleFamily_with_band_lifts
#print axioms chartFrame_sampleFamily

end Hilbert16.FramePolynomial.ChartRoomAssembly
