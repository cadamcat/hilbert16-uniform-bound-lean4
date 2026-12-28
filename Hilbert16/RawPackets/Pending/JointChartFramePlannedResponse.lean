import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameRealized
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ChartFrameLibraryPlannedSeeds
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RawPackets.ChartFrameCohortSource
import Hilbert16.RawPackets.ChartFrameRawSource
import Hilbert16.RawPackets.FrameCohortResponseInstallation
import Hilbert16.RawPackets.JointCohortFramePacket
import Hilbert16.RawPackets.JointFrameAdmission
import Hilbert16.RawPackets.JointFrameCore
import Hilbert16.RawPackets.JointFramePlanRoomProvenance
import Hilbert16.RawPackets.Pending.JointFramePlannedSeeds
/-! # Joint context construction retaining its planned response -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

/-- From the retained concrete context source and exact member raw sources,
choose the joint packet data after the finite collection of members, keeping
all history evaluations and their evaluations on the literal installed response.
Every controlled family in the chart rooms at the chosen working request is
admitted. The response is selected for each request and controlled family; no
start or room is fixed uniformly over further requests.
Source: 04-calculus.tex:48–77,95–122; 11-counting.tex:864–871;
10-terminal.tex:848–855. -/
theorem jointChartFramePacket_with_plannedResponse_and_sourceRetention_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr}
    {word₀ : List (Fin a₀)} {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    (hcomparisons : ∀ R : PacketRequest m n k b, (Q₀.data.plan R).comparisons = [])
    (hstates : ∀ h : Q₀.data.availability.History,
      ChartFrameBackgroundEvaluation E Q₀.regular
          ((Q₀.data.availability.state h).evaluation ()) ∧
        OneRateLayers.ChartTestRooms E ((Q₀.data.availability.state h).family.test ()) ∧
        ∃ R₀, (Q₀.data.availability.state h).request = (Q₀.data.plan R₀).working)
    {β : Type} [Finite β] (Y : β → FrameAtom Q₀.core)
    (hY : ∀ i, ChartFrameRealized E V (Y i).core)
    {array : PairedArray m n b} (source : ChartFrameCohortSource Q₀ array)
    (sources : ∀ i, ChartFrameRawSource E (Y i).core) :
    ∃ Q : ChartFramePacket A₀ word₀ E V,
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions Q.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains Q.data.uniform_forward_anchors ∧
      (letI := Fintype.ofFinite β; Q.core = jointFrameCore Q₀.core fun i => (Y i).core) ∧
      (∀ R : PacketRequest m n k b, (Q.data.plan R).comparisons = []) ∧
      (∀ h : Q.data.availability.History,
        ChartFrameBackgroundEvaluation E Q.regular
            ((Q.data.availability.state h).evaluation ()) ∧
          OneRateLayers.ChartTestRooms E ((Q.data.availability.state h).family.test ()) ∧
          ∃ R₀, (Q.data.availability.state h).request = (Q.data.plan R₀).working) ∧
      (∀ (h : Q.data.availability.History) (i : β),
        ∃ Ev : PacketEvaluation (Y i).core ((Q.data.availability.state h).family.test ()),
          Ev.lift = ((Q.data.availability.state h).evaluation ()).lift ∧
            ChartFrameBackgroundEvaluation E Q.regular Ev) ∧
      ChartFramePlannedResponse Q.regular Q.data (fun i => (Y i).core) ∧
      (∀ (R : PacketRequest m n k b) (ι : Type)
        (T : ControlledPacketTests F b (Q.data.plan R).working ι),
        (∀ i, OneRateLayers.ChartTestRooms E (T.test i)) → Q.data.familyRooms R ι T) := by
  obtain ⟨Q, hcut, hrebase, hcore, hcomp, hstates', heval, hplan, _, members, hmembers, _, hresponse⟩ :=
    jointChartFramePacket_of_cohortSource_with_sourceRetention Q₀ source hcomparisons hstates Y hY sources
  have hm : (fun i => (members i).core) = (fun i => (Y i).core) := funext hmembers
  change ChartFramePlannedResponse Q.regular Q.data (fun i => (members i).core) at hresponse
  rw [hm] at hresponse
  exact ⟨Q, hcut, hrebase, hcore, hcomp, hstates', heval, hresponse,
    jointFrame_admits_chartRooms Q₀ source (fun i => (Y i).core) Q hcore hplan⟩

/-- Choose the joint packet with its installed response and history evaluations.
Source: 04-calculus.tex:48–77,95–122; 11-counting.tex:864–871. -/
theorem jointChartFramePacket_with_plannedResponse_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr}
    {word₀ : List (Fin a₀)} {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    (hcomparisons : ∀ R : PacketRequest m n k b, (Q₀.data.plan R).comparisons = [])
    (hstates : ∀ h : Q₀.data.availability.History,
      ChartFrameBackgroundEvaluation E Q₀.regular
          ((Q₀.data.availability.state h).evaluation ()) ∧
        OneRateLayers.ChartTestRooms E ((Q₀.data.availability.state h).family.test ()) ∧
        ∃ R₀, (Q₀.data.availability.state h).request = (Q₀.data.plan R₀).working)
    {β : Type} [Finite β] (Y : β → FrameAtom Q₀.core)
    (hY : ∀ i, ChartFrameRealized E V (Y i).core)
    {array : PairedArray m n b} (source : ChartFrameCohortSource Q₀ array)
    (sources : ∀ i, ChartFrameRawSource E (Y i).core) :
    ∃ Q : ChartFramePacket A₀ word₀ E V,
      (letI := Fintype.ofFinite β; Q.core = jointFrameCore Q₀.core fun i => (Y i).core) ∧
      (∀ R : PacketRequest m n k b, (Q.data.plan R).comparisons = []) ∧
      (∀ h : Q.data.availability.History,
        ChartFrameBackgroundEvaluation E Q.regular
            ((Q.data.availability.state h).evaluation ()) ∧
          OneRateLayers.ChartTestRooms E ((Q.data.availability.state h).family.test ()) ∧
          ∃ R₀, (Q.data.availability.state h).request = (Q.data.plan R₀).working) ∧
      (∀ (h : Q.data.availability.History) (i : β),
        ∃ Ev : PacketEvaluation (Y i).core ((Q.data.availability.state h).family.test ()),
          Ev.lift = ((Q.data.availability.state h).evaluation ()).lift ∧
            ChartFrameBackgroundEvaluation E Q.regular Ev) ∧
      ChartFramePlannedResponse Q.regular Q.data (fun i => (Y i).core) ∧
      (∀ (R : PacketRequest m n k b) (ι : Type)
        (T : ControlledPacketTests F b (Q.data.plan R).working ι),
        (∀ i, OneRateLayers.ChartTestRooms E (T.test i)) → Q.data.familyRooms R ι T) := by
  obtain ⟨Q, _, _, hQ⟩ :=
    jointChartFramePacket_with_plannedResponse_and_sourceRetention_exists
      Q₀ hcomparisons hstates Y hY source sources
  exact ⟨Q, hQ⟩

end Hilbert16.RawPackets
