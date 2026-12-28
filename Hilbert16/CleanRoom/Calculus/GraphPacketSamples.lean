import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.GraphSampleGerms
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Graph
/-! # Packet estimates on the actual comparison samples -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {system : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom system} {branch : RealOrdinaryBranch room.problem}
  {W : PacketRequest m n k b} {ι : Type}

/-- One packet's evaluations, growth, simultaneous safe columns, transitions and source
bounds on a served working family. The evaluations read the continuation's marks.
The bounds and numerical loss absorption apply to the same evaluations.
Source: `04-calculus.tex:46–77,95–122,961–969,1077–1087`. -/
structure PacketSampleBounds {Lift : Type} (C : PacketCore Lift F n b)
    (A : ControlledPacketTests F b W ι) (far : RateThreshold m) (oldFree : Set (Space k))
    (marks : ι → Bool → Fin m → Lift) (terminal : ι → Bool → Lift) where
  evaluation : ∀ i, PacketEvaluation C (A.test i)
  bounds : DifferentiatedPacketBounds A evaluation
  ready : ∀ i z, ChartTarget oldFree A far i z → bounds.threshold.Ready (A.test i).path z.re
  loss : NumericalSourceLossesOn evaluation bounds
  band_mark : ∀ i sign j, (evaluation i).lift sign j = marks i sign j
  terminal_mark : ∀ i sign (α : Space m) z, z ∈ (evaluation i).domain sign (PacketLabel.leaf m α) →
    ((evaluation i).raw sign (PacketLabel.leaf m α)).lift = terminal i sign

/-- All frame and coordinate reads in a served band use the actual implicit sheet and its
evaluation rooms. The frame reads the old backgrounds and logarithms at the solved point, and
each zero-prefix coordinate is the corresponding graph germ.
Source: `04-calculus.tex:141–158,795–812,918–925,1068–1087`. -/
structure GraphPacketSamples (graph : LiftedImplicitGraph system room branch)
    {tails : AmbientCoefficientTails system} {basis : OldImplicitTailBasis system}
    {library : OldImplicitTailLibrary system tails basis} {atlas : ImplicitTailAtlases library graph}
    (packet : ImplicitGraphPacketAtlases atlas) (A : ControlledPacketTests F b W ι)
    (far : RateThreshold m) (marks : ι → Bool → Fin m → graph.Lift)
    (terminal : ι → Bool → graph.Lift) where
  family : GraphEvaluationFamily room.problem.sourceDomain system.context.freeDomain A far
  frame : PacketSampleBounds packet.context family.actual far system.context.freeDomain marks terminal
  coordinates : ∀ l, PacketSampleBounds (packet.coordinate l) family.actual far
    system.context.freeDomain marks terminal
  sheet : ∀ i sign j z, z ∈ usablePacketBand (family.actual.test i) sign j → 0 ≤ signedHeight sign z →
    ChartTarget system.context.freeDomain family.actual far i z →
    ∃ rep : VectorRepresentativeAt (graph.atDepth sign j.castSucc) (marks i sign j)
        ((family.actual.test i).input z),
      (∀ l, ∃ (background : RepresentativeAt (packet.context.background sign j l) (marks i sign j)
          ((family.actual.test i).input z)) (logarithm : RepresentativeAt (packet.context.logarithm sign j l)
          (marks i sign j) ((family.actual.test i).input z)),
        RawGermOnGraph graph.erase (system.context.background sign j l)
          (packet.context.background sign j l) rep background ∧
        RawGermOnGraph graph.erase (system.context.logarithm sign j l)
          (packet.context.logarithm sign j l) rep logarithm) ∧
      ∀ l, z ∈ ((coordinates l).evaluation i).domain sign ⟨j.castSucc, 0⟩ ∧
        ∃ read : RepresentativeAt ((packet.coordinate l).raw sign ⟨j.castSucc, 0⟩)
            (marks i sign j) ((family.actual.test i).input z),
          ((packet.coordinate l).raw sign ⟨j.castSucc, 0⟩).value read.representative
            =ᶠ[𝓝 ((family.actual.test i).input z)]
            sheetCoordinate rep l

/-- A zero old background reads as zero at the actual solved sample on its chosen mark.
Source: `04-calculus.tex:95–109,1068–1076`. -/
theorem GraphPacketSamples.background_zero (graph : LiftedImplicitGraph system room branch)
    {tails : AmbientCoefficientTails system} {basis : OldImplicitTailBasis system}
    {library : OldImplicitTailLibrary system tails basis} {atlas : ImplicitTailAtlases library graph}
    {packet : ImplicitGraphPacketAtlases atlas} {A : ControlledPacketTests F b W ι}
    {far : RateThreshold m} {marks : ι → Bool → Fin m → graph.Lift} {terminal : ι → Bool → graph.Lift}
    (samples : GraphPacketSamples graph packet A far marks terminal)
    {i : ι} {sign : Bool} {j l : Fin m} {z : ℂ}
    (band : z ∈ usablePacketBand (samples.family.actual.test i) sign j)
    (height : 0 ≤ signedHeight sign z)
    (target : ChartTarget system.context.freeDomain samples.family.actual far i z)
    (zero : ∀ r y, y ∈ (system.context.background sign j l).domain r →
      (system.context.background sign j l).value r y = 0) :
    ((samples.frame.evaluation i).background sign j l).jet [] z = 0 := by
  obtain ⟨sheet, frame, _⟩ := samples.sheet i sign j z band height target
  obtain ⟨background, _, ⟨old, germ⟩, _⟩ := frame l
  let E := samples.frame.evaluation i
  obtain ⟨U, r, _, inside, mark, reads⟩ := (E.background sign j l).locally_represented z band.1
  obtain ⟨contains, read⟩ := reads z ⟨inside, band.1⟩
  have same := (mark.trans (E.background_lift sign j l)).trans (samples.frame.band_mark i sign j)
  rw [read []]
  change (packet.context.background sign j l).value r ((samples.family.actual.test i).input z) = 0
  rw [(packet.context.background sign j l).overlap r background.representative
    (same.trans background.same_lift.symm) ⟨contains, background.contains⟩]
  exact germ.self_of_nhds.trans (zero old.representative _ old.contains)

/-- A finite demand prepares its working comparison before serving a reference family.
The supplier serves its own evaluation family of each admitted reference; its frame and
coordinate reads share their graph samples and numerical bounds with that serving.
Source: `04-calculus.tex:46–77,223–231,839–855,961–969,1077–1087`. -/
def ComparisonPacketRequests (graph : LiftedImplicitGraph system room branch)
    (broadOrder identify : ℕ) (marking : ComparisonMarking F b graph.Lift)
    {tails : AmbientCoefficientTails system} {basis : OldImplicitTailBasis system}
    {library : OldImplicitTailLibrary system tails basis} {atlas : ImplicitTailAtlases library graph}
    (packet : ImplicitGraphPacketAtlases atlas) : Prop :=
  ∀ (demand : PacketRequest m n k b) (accuracy r : ℕ), OrdinaryRequirementsAtGerm demand →
    ∃ (W : PacketRequest m n k b) (N : ℕ), ComparisonRequestPrepared graph identify demand W accuracy N r ∧
      ∀ (ι : Type) (A : ControlledPacketTests F b W ι), AdmittedFamily branch A →
        let marks i := marking.band (A.test i)
        let terminal i := marking.terminal (A.test i)
        ∃ (far : RateThreshold m) (broadRadius C c : ℝ) (small : ℝ → VanishingModulus)
          (samples : GraphPacketSamples graph packet A far marks terminal),
          CommonFar A far ∧ 0 < broadRadius ∧ 0 < C ∧ 0 < c ∧
          ComparisonFamilyServed graph broadOrder N r samples.family.actual far marks terminal
            broadRadius C c small

#print axioms ComparisonPacketRequests

end Hilbert16.CleanRoom
