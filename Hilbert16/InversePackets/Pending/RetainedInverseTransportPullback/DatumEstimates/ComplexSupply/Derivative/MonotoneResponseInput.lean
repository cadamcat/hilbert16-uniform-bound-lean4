import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardRooms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.PacketCalculus.Pending.PolyPlannedEstimates
/-! # Literal source tests for monotone derivative plans

Source: 03-separation.tex:78–112; 04-calculus.tex:95–127,223–241.
-/

universe u

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

private def monotoneEvaluationCast {N : ℕ} {g g' : LiftedFunction Tag N} {D : Set ℂ}
    {input : ℂ → ComplexSpace N} (h : g = g') (e : LiftedEvaluation g D input) :
    LiftedEvaluation g' D input where
  lift := e.lift
  jet := e.jet
  locally_represented := by cases h; exact e.locally_represented

private theorem monotoneCastCancel {α β : Sort u} (h : α = β) (c : β) :
    cast h (cast h.symm c) = c := by
  cases h
  rfl

private theorem monotoneCoreFirstBand (K : DerivativeConstruction C S slot) :
    K.core.firstBand = C.firstBand :=
  Fin.ext (by rw [K.core.firstBand_zero, C.firstBand_zero])

private def derivFlagToBase (K : DerivativeConstruction C S slot)
    {S' Q' : PacketRequest m n k b} {T : PacketTest F n b (S'.overlay Q')}
    (E : PacketFlagEvaluation K.core T) :
    PacketFlagEvaluation C (derivativeForwardBaseTest (W := S') (Q := Q') T) where
  lift := E.lift
  root_lifts := by
    have h := monotoneCoreFirstBand K
    rw [← h]
    exact E.root_lifts
  background := fun sign j l =>
    monotoneEvaluationCast (congrFun (congrFun (congrFun K.restriction.background sign) j) l)
      (E.background sign j l)
  logarithm := fun sign j l =>
    monotoneEvaluationCast (congrFun (congrFun (congrFun K.restriction.logarithm sign) j) l)
      (E.logarithm sign j l)
  background_lift := fun sign j l => E.background_lift sign j l
  logarithm_lift := fun sign j l => E.logarithm_lift sign j l
  background_identity := fun sign j l z hz => E.background_identity sign j l z hz
  logarithm_identity := fun sign j l z hz => E.logarithm_identity sign j l z hz
  cutoffDomain := fun c => E.cutoffDomain (cast K.cutoffType.symm c)
  cutoff := fun c =>
    monotoneEvaluationCast
      ((K.cutoff_eq (cast K.cutoffType.symm c)).trans
        (congrArg C.cutoff (monotoneCastCancel K.cutoffType c)))
      (E.cutoff (cast K.cutoffType.symm c))

/-- The rooms the derivative data asks of a family on a derivative plan: the packet's rooms of
the family retyped to the base request's plan (the family the derivative hands to the packet's
planned response). Source: 03-separation.tex:91–105; 04-calculus.tex:46–52. -/
def derivativeMonotoneFamilyRooms (D : PacketData C) (K : DerivativeConstruction C S slot) :
    ∀ (R : PacketRequest m n k b) (ι : Type),
      ControlledPacketTests F b (derivativeMonotonePlan D K R).working ι → Prop :=
  fun R ι A => D.familyRooms (derivativeMonotoneBaseRequest D K R) ι
    (polyTestsRetype (S := (derivativeMonotoneControlPlan K R).working)
      (Q := (D.plan (derivativeMonotoneBaseRequest D K R)).working) A)

/-- The original family read at the packet's base plan. -/
def derivativeMonotoneBaseFamily (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b (derivativeMonotonePlan D K R).working ι) :
    ControlledPacketTests F b (D.plan (derivativeMonotoneBaseRequest D K R)).working ι :=
  polyTestsRetype A

/-- The same flag evaluations read on the packet's backgrounds and cutoffs. -/
def derivativeMonotoneBaseEvaluation (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b (derivativeMonotonePlan D K R).working ι)
    (E : ∀ i, PacketFlagEvaluation K.core (A.test i)) :
    ∀ i, PacketFlagEvaluation C ((derivativeMonotoneBaseFamily D K R A).test i) :=
  fun i => derivFlagToBase K (E i)

/-- The monotone derivative plan asks its responses on every family in the angular rooms of its
request that the derivative core evaluates: the base datum asks them on the same tests.
Source: `04-calculus.tex:34–52`; `03-separation.tex:91–99`. -/
theorem derivativeMonotoneFamilyRooms_angular (D : PacketData C)
    (K : DerivativeConstruction C S slot) (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (derivativeMonotonePlan D K R).working ι)
    (admission : FamilyAdmittedAt D.carrier A (D.familyReserve (derivativeMonotoneBaseRequest D K R)))
    (E : ∀ i, PacketFlagEvaluation K.core (A.test i)) :
    derivativeMonotoneFamilyRooms D K R ι A :=
  D.familyRooms_angular (derivativeMonotoneBaseRequest D K R) ι
    (derivativeMonotoneBaseFamily D K R A) (polyTestsRetype_admitted D.carrier admission)
    (derivativeMonotoneBaseEvaluation D K R A E)

/-- The actual base response whose bounds supply the differentiated response. -/
def derivativeMonotoneBaseResponse (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (derivativeMonotonePlan D K R).working ι)
    (h : A.Covers (derivativeMonotonePlan D K R).comparisons) (hr : derivativeMonotoneFamilyRooms D K R ι A)
    (E : ∀ i, PacketFlagEvaluation K.core (A.test i)) :
    FlagPacketResponse (derivativeMonotoneBaseFamily D K R A)
      (derivativeMonotoneBaseEvaluation D K R A E) :=
  D.planned_response (derivativeMonotoneBaseRequest D K R) ι
    (derivativeMonotoneBaseFamily D K R A) h hr (derivativeMonotoneBaseEvaluation D K R A E)

/-- Responses on every family of the fixed derivative plan. -/
abbrev DerivativeMonotoneResponse (D : PacketData C) (K : DerivativeConstruction C S slot) :=
  ∀ (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (derivativeMonotonePlan D K R).working ι),
    A.Covers (derivativeMonotonePlan D K R).comparisons → derivativeMonotoneFamilyRooms D K R ι A →
    ∀ E : ∀ i, PacketFlagEvaluation K.core (A.test i), FlagPacketResponse A E

/-- The plan's two exact truncations and all smaller-demand growth estimates. -/
def DerivativeMonotoneResponseEstimates (D : PacketData C) (K : DerivativeConstruction C S slot)
    (response : DerivativeMonotoneResponse D K) : Prop :=
  (∀ R ι A h hr E t ht, ((response R ι A h hr E).bounds.transition t ht).truncation =
    (derivativeMonotonePlan D K R).truncation t ht) ∧
  (∀ R ι A h hr E l sign j t ht matchAt,
    ((response R ι A h hr E).bounds.background_transition l sign j t ht matchAt).truncation =
      (derivativeMonotonePlan D K R).backgroundTruncation l sign j t ht matchAt) ∧
  (∀ R ι A h hr E (L : PacketRequest m n k b), L.GrowthExtension R →
    PacketLabelGrowth (response R ι A h hr E).family (response R ι A h hr E).evaluation L
      (derivativeMonotoneGrowthBound D K L))


end Hilbert16.InversePackets.DatumEstimates
