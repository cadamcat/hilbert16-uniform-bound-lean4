import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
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
set_option autoImplicit false

/-! # Planned seeds for packets selected from a common cohort -/

noncomputable section

namespace Hilbert16.Blueprint

/- Proof sketch. For the request, family and context flags, take ONE response
from hresponse before examining any selected member. Option.none uses its
context evaluation and chart rooms. For Option.some x, take the evaluation
of member (select x), transport it along hcore x, and retain its background
and actual response-lift equalities. Repeated selected members are allowed. -/
private lemma chartFrameLibrary_plannedSeeds_transport
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} (E : OneRateLayers.FlagChartExtension Cr)
    (hE : FlagChartRegular E)
    {C_target C_source : PacketCore (OneRateLayers.FlagLift F) F n b}
    (hC : C_target = C_source)
    {R : PacketRequest m n k b} {κ : Type}
    (family : ControlledPacketTests F b R κ)
    (target_lift : κ → Bool → Fin m → OneRateLayers.FlagLift F)
    (h : ∃ Es : ∀ i, PacketEvaluation C_source (family.test i),
      (∀ i, ChartFrameBackgroundEvaluation E hE (Es i)) ∧
      ∀ i sign j, (Es i).lift sign j = target_lift i sign j) :
    ∃ Es : ∀ i, PacketEvaluation C_target (family.test i),
      (∀ i, ChartFrameBackgroundEvaluation E hE (Es i)) ∧
      ∀ i sign j, (Es i).lift sign j = target_lift i sign j := by
  subst hC
  exact h

/-- Selecting packets by exact core identity from a common-response cohort
preserves their planned chart-frame seed conditions.
Source: 03-separation.tex:78–112; 04-calculus.tex:46–77,90–158. -/
theorem chartFrameLibrary_plannedSeeds_of_commonCohort
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    {β γ : Type} (Y : β → FrameAtom Q₀.core)
    (member : γ → PacketCore (OneRateLayers.FlagLift F) F n b)
    (select : β → γ) (hcore : ∀ x, (Y x).core = member (select x))
    (hresponse : ∀ (R : PacketRequest m n k b) (κ : Type)
      (A : ControlledPacketTests F b (Q₀.data.plan R).working κ),
      A.Covers (Q₀.data.plan R).comparisons → Q₀.data.familyRooms R κ A →
      ∀ Ev : ∀ i, PacketFlagEvaluation Q₀.core (A.test i),
      ∃ N : FlagPacketResponse A Ev, N.CoversSeedWindow ∧
        (∀ i, ChartFrameBackgroundEvaluation E Q₀.regular (N.evaluation i)) ∧
        (∀ i, OneRateLayers.ChartTestRooms E (N.family.test i)) ∧
        ∀ c : γ, ∃ Es : ∀ i, PacketEvaluation (member c) (N.family.test i),
          (∀ i, ChartFrameBackgroundEvaluation E Q₀.regular (Es i)) ∧
          ∀ i sign j, (Es i).lift sign j = (N.evaluation i).lift sign j) :
    FramePlannedSeeds Q₀.data
      (fun o : Option β => chartFrameSource E Q₀.regular
        (Option.elim o (FrameAtom.context Q₀.core) Y)) := by
  intro R κ A hcov hrooms Ev
  obtain ⟨N, window, hNbg, hNrooms, hNmember⟩ := hresponse R κ A hcov hrooms Ev
  refine ⟨N, window, ?_⟩
  intro o
  cases o with
  | none =>
    refine ⟨N.evaluation, ⟨fun i => ⟨hNbg i, hNrooms i⟩, fun _ _ _ => rfl⟩⟩
  | some x =>
    obtain ⟨Es, hEs⟩ :=
      chartFrameLibrary_plannedSeeds_transport E Q₀.regular (hcore x) N.family
        (fun i sign j => (N.evaluation i).lift sign j) (hNmember (select x))
    exact ⟨Es, ⟨fun i => ⟨hEs.1 i, hNrooms i⟩, hEs.2⟩⟩

end Hilbert16.Blueprint
