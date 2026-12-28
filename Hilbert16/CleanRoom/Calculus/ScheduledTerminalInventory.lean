import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledLabelWindow
import Hilbert16.CleanRoom.Calculus.ScheduledLocalSources
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledScalarLater
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalMember
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalPhase
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalRoom
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalWindow
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.ScheduledWordData
import Hilbert16.CleanRoom.Calculus.ScheduledWordInventory
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.Separation.Pending.UniformTerminalFamily
/-! # The common initial request for the finite derivative inventory

Take the intersection of the ordinary germ rooms and the union
of the terminal labels of all the visits. One joinless request
then supplies every occurrence with the same initial working cut.
Source: `03-separation.tex:91–112,142–172,1065–1166,1335–1354`,
`04-calculus.tex:34–77,223–241,356–402,505–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K T : PacketCore Tag F n b} {V : ServedChart K}
  {W : PacketRequest m n k b} {reserve : ℝ} {order : ℕ}

structure ScheduledTerminalLeaves (V : ServedChart K) (C : PacketCore Tag F n b)
    (W : PacketRequest m n k b) (reserve : ℝ) (leaves : Set (Space m)) extends
    ScheduledTerminalMember V C W reserve where
  visit : ∀ ell ∈ leaves, ScheduledTerminalVisit scalar seed ell
  rooms : ∀ ell ∈ leaves, ∃ U : Set (ComplexSpace n), IsCompact U ∧ W.ordinary.larger ⊆ U ∧
    TerminalRoomAt C (packetLastBand C) ell (ell (packetLastBand C)) U

theorem ScheduledWordData.commonSeed (M : ScheduledWordData V C) (valid : M.Sourced)
    (labels : Finset (Bool × PacketLabel m)) (r : ℝ) (positive : 0 < r) :
    ∃ (a : M.answers.Answer) (W : PacketRequest m n k b),
      M.answers.On a univ ∧ (∀ i, (M.answers.working a).member i = W) ∧
      W.retainedJoins = ∅ ∧ 10 ≤ W.taylorOrder ∧ labels ⊆ W.labels ∧
      W.ordinary.larger ⊆ Metric.closedBall (Blueprint.complexify b) r := by
  let O := concentricRoom b (ρ := r / 4) (by linarith)
  let R : PacketRequest m n k b := { PacketRequest.empty O with labels := labels }
  obtain ⟨U, paid, held, _, ten, _⟩ :=
    exists_paidRequestIn R isOpen_univ (Set.mem_univ _) (fun _ => 1) (fun _ => one_pos)
  obtain ⟨A, same, _⟩ := valid.1
  have initial : ∀ R, Nonempty (ScheduledInitialClass M.answers R) := by
    rw [← same]
    exact A.initial
  obtain ⟨cls⟩ := initial U
  obtain ⟨a, W, on, read, later, joins, _⟩ :=
    cls.select _ (U.sameBeforeCeiling_lowerAngles cls.ceiling cls.ceiling_positive)
      (fun j _ => U.lowerAngles_below cls.ceiling cls.ceiling_positive j)
  have pay := (U.pays_lowerAngles cls.ceiling cls.ceiling_positive).trans (pays_of_later later)
  refine ⟨a, W, on, read, joins.trans held, ten.trans pay.refines.2.2.2.2.2.2.2.2.2.1,
    (paid.trans pay).refines.1, (paid.trans pay).refines.exceptAngles.larger.trans ?_⟩
  change Metric.ball (Blueprint.complexify b) (2 * (r / 4)) ⊆ _
  exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))

set_option maxHeartbeats 4500000 in
theorem scheduledTerminalInventory {ι : Type} [Finite ι] (close : UsesPaidContinuations K)
    (M : ScheduledWordData V C) (valid : M.Sourced)
    (core : ι → PacketCore Tag F n b) (index : ι → Fin M.size)
    (same : ∀ i, (M.atoms (index i)).core = core i) (regime : ∀ i, PacketRegimeWitness (core i))
    (coherent : ∀ i, ∀ plan : ∀ R, PlannedPacketRequest (core i) R, PacketCoherence (core i) order plan)
    (leaves : ι → Set (Space m)) (finite : ∀ i, (leaves i).Finite)
    (zero : ∀ i, ∀ ell ∈ leaves i, ∀ p c, c < ell p →
      ZeroSubtree (core i).tree (PacketLabel.child p (prefixCoefficients ell p) c)) :
    ∃ (W : PacketRequest m n k b) (reserve : ℝ),
      W.retainedJoins = ∅ ∧ 10 ≤ W.taylorOrder ∧
      Nonempty (∀ i, ScheduledTerminalLeaves V (core i) W reserve (leaves i)) := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  letI (i : ι) : Fintype (leaves i) := (finite i).fintype
  let J := Σ i, ↥(leaves i)
  choose r pos room compact small terminal make using fun x : J =>
    exists_scheduledTerminalRoom (core x.1) x.2.val (zero x.1 x.2.val x.2.property)
  obtain ⟨d, d0, below⟩ := exists_pos_le_on (Set.finite_univ (α := J)) r (fun x _ => pos x)
  let labels (x : J) := terminalVisitLabels (core x.1) (packetLastBand (core x.1)) x.2.val
  obtain ⟨a, W, on, equal, joins, ten, announced, fits⟩ :=
    ScheduledWordData.commonSeed M valid (Finset.univ.biUnion labels) d d0
  have inner (x : J) : W.ordinary.larger ⊆ Metric.closedBall (Blueprint.complexify b) (r x) :=
    fits.trans (Metric.closedBall_subset_closedBall (below x (Set.mem_univ _)))
  refine ⟨W, M.answers.reserve a, joins, ten, ⟨fun i => ?_⟩⟩
  let B := Classical.choice (terminalMember_of_occurrence close M valid (index i)
    (same i) (regime i) (coherent i) a on (equal (index i)))
  refine ⟨B, fun ell mem => ?_, fun ell mem => ?_⟩
  · let x : J := ⟨i, ell, mem⟩
    have paid : labels x ⊆ W.labels := fun _ h => announced (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, h⟩)
    exact Classical.choice (make x B.scalar B.later B.seed (by rw [B.common]; exact joins)
      (by rw [B.common]; exact inner x) (by rw [B.common]; exact paid))
  · let x : J := ⟨i, ell, mem⟩
    exact ⟨room x, compact x, (inner x).trans (small x), terminal x⟩

#print axioms ScheduledWordData.commonSeed
#print axioms scheduledTerminalInventory

end Hilbert16.CleanRoom.Route
