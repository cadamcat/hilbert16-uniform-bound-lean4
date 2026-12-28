import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameRealized
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameSource
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePlannedSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Seeds of the chart-frame library on the context's planned families -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.Blueprint

/-- Evaluations on the literal response installed after preparing a finite cohort.
For each request the family rooms and controls are fixed before choosing its response.
After one list of rate and gap comparisons, this response retains the
forward interval of every seed. Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77.
Source: 04-calculus.tex:48–77,95–122; 11-counting.tex:864–871. -/
def ChartFramePlannedResponse {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} {E : OneRateLayers.FlagChartExtension Cr}
    {core : PacketCore (OneRateLayers.FlagLift F) F n b} {β : Type}
    (hE : FlagChartRegular E) (D : PacketData core)
    (member : β → PacketCore (OneRateLayers.FlagLift F) F n b) : Prop :=
  ∀ (R : PacketRequest m n k b) (ι : Type)
    (T : ControlledPacketTests F b (D.plan R).working ι)
    (hT : T.Covers (D.plan R).comparisons) (hr : D.familyRooms R ι T)
    (seed : ∀ i, PacketFlagEvaluation core (T.test i)),
    let response := D.planned_response R ι T hT hr seed
    response.CoversSeedWindow ∧
    (∀ i, OneRateLayers.ChartTestRooms E (response.family.test i)) ∧
    (∀ i, ChartFrameBackgroundEvaluation E hE (response.evaluation i)) ∧
    ∀ c : β, ∃ evaluation : ∀ i, PacketEvaluation (member c) (response.family.test i),
      (∀ i, ChartFrameBackgroundEvaluation E hE (evaluation i)) ∧
        ∀ i sign j, (evaluation i).lift sign j = (response.evaluation i).lift sign j

/-- Forgetting members retains the context's chart rooms on its installed response.
Source: 04-calculus.tex:48–77,95–122. -/
theorem ChartFramePlannedResponse.context
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} {E : OneRateLayers.FlagChartExtension Cr}
    {core : PacketCore (OneRateLayers.FlagLift F) F n b} {β : Type}
    {hE : FlagChartRegular E} {D : PacketData core}
    {member : β → PacketCore (OneRateLayers.FlagLift F) F n b}
    (h : ChartFramePlannedResponse hE D member) :
    ChartFramePlannedResponse hE D (fun _ : Empty => core) := by
  intro R ι T hT hr seed
  obtain ⟨window, hrooms, hbackground, _⟩ := h R ι T hT hr seed
  exact ⟨window, hrooms, hbackground, fun e => e.elim⟩

/-- Reindexing retains the same installed response, including for an empty selection.
Source: 04-calculus.tex:48–77,95–122. -/
theorem ChartFramePlannedResponse.reindex
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} {E : OneRateLayers.FlagChartExtension Cr}
    {core : PacketCore (OneRateLayers.FlagLift F) F n b} {β γ : Type}
    {hE : FlagChartRegular E} {D : PacketData core}
    {member : β → PacketCore (OneRateLayers.FlagLift F) F n b}
    (h : ChartFramePlannedResponse hE D member) (select : γ → β) :
    ChartFramePlannedResponse hE D (fun i => member (select i)) := by
  intro R ι T hT hr seed
  obtain ⟨window, hrooms, hbackground, hmember⟩ := h R ι T hT hr seed
  exact ⟨window, hrooms, hbackground, fun i => hmember (select i)⟩

/-- The retained context and member evaluations give planned seeds on one response.
The empty selection supplies the context rooms even when there are no members.
Source: 04-calculus.tex:48–77,95–122; 11-counting.tex:864–871. -/
theorem chartFrameLibrary_plannedSeeds {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)} (Q₀ : ChartFramePacket A₀ word₀ E V)
    (hcomparisons : ∀ R : PacketRequest m n k b, (Q₀.data.plan R).comparisons = [])
    {β : Type} [Finite β] (Y : β → FrameAtom Q₀.core)
    (hY : ∀ x, ChartFrameRealized E V (Y x).core)
    (hcontext : ChartFramePlannedResponse Q₀.regular Q₀.data (fun _ : Empty => Q₀.core))
    (hresponse : ∀ x, ChartFramePlannedResponse Q₀.regular Q₀.data
      (fun _ : Unit => (Y x).core)) :
    FramePlannedSeeds Q₀.data
      (fun o : Option β => chartFrameSource E Q₀.regular
        (Option.elim o (FrameAtom.context Q₀.core) Y)) := by
  intro R ι T hT hr seed
  let response := Q₀.data.planned_response R ι T hT hr seed
  obtain ⟨window, hrooms, hbackground, _⟩ := hcontext R ι T hT hr seed
  refine ⟨response, window, ?_⟩
  intro o
  cases o with
  | none =>
    exact ⟨response.evaluation, (fun i => ⟨hbackground i, hrooms i⟩), fun _ _ _ => rfl⟩
  | some x =>
    obtain ⟨_, _, _, hmember⟩ := hresponse x R ι T hT hr seed
    obtain ⟨evaluation, hbg, hlift⟩ := hmember ()
    exact ⟨evaluation, (fun i => ⟨hbg i, hrooms i⟩), hlift⟩

end Hilbert16.Blueprint
