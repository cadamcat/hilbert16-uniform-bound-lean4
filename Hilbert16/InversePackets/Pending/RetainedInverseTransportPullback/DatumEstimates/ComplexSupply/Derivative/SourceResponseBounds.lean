import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DataPlan
import Hilbert16.IndependentDerivatives.Pending.DerivBoundsTransport
import Hilbert16.IndependentDerivatives.Pending.DerivEvaluate
import Hilbert16.IndependentDerivatives.Pending.DerivPlannedEstimates
import Hilbert16.IndependentDerivatives.Pending.DerivRoomFit
import Hilbert16.IndependentDerivatives.Pending.DerivativeCore
import Hilbert16.IndependentDerivatives.Pending.FringeTail
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeSourceOrigins
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.SourceFactorTransport
import Hilbert16.IndependentDerivatives.SourceControls.SourceWeightTransport
import Hilbert16.IndependentDerivatives.SourceControls.SymbolTailProduction
import Hilbert16.IndependentDerivatives.SourceControls.TailTransport
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardEstimates
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RestrictedDifferentiatedBounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RootSources
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceIntersection
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PreparedSourceFactors.Data
/-! # Bounds for the actual source-restricted response

Source: 03-separation.tex:91–112; 04-calculus.tex:95–127,223–241.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- The background-domain certificate retained by the concrete construction. -/
def DerivativeBackgroundDomains (K : DerivativeConstruction C S slot) : Prop :=
  ∀ R O h A E l sign α, (K.evaluationMap.evaluateOn R O h A E).backgroundRawDomain l sign α =
    E.backgroundRawDomain l sign α

private theorem derivativeResponse_mem_sum {Q : PacketCore Tag F n b}
    (a : PacketAtom Q) (fs : List (PacketFormula Q)) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    change a ∈ f.atoms ++ (PacketFormula.sum fs).atoms ↔ _
    simp only [List.mem_append, ih, List.mem_cons]
    aesop

theorem derivativeResponse_raw_transition {Q : PacketCore Tag F n b}
    (sign s : Bool) (j : Fin m) (α : Space j.val) (β : PacketLabel m) (terms : List ℝ) :
    PacketAtom.raw s β ∈ (PacketFormula.transition (C := Q) sign j α terms).atoms ↔
      (s = sign ∧ β = ⟨j.castSucc, α⟩) ∨
        ∃ a ∈ terms, s = sign ∧ β = PacketLabel.child j α a := by
  simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.atoms, derivativeResponse_mem_sum]

/-- Each main transition atom is demanded at the same point: parents are requested
band labels and children are explicit fringe uses of the actual output plan.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
theorem derivativeSourceResponse_transition_domains (D : PacketData C)
    (K : DerivativeConstruction C S slot)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) (hcut : DerivativeCutoffSources K) (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (derivPlan D K R).working ι)
    (h : A.Covers (derivPlan D K R).comparisons) (hr : derivFamilyRooms D K R ι A)
    (E : ∀ i, PacketFlagEvaluation K.core (A.test i))
    (t : TransitionRequest m) (ht : t ∈ (derivPlan D K R).working.transitions)
    (i : ι) (sign : Bool) (α : PacketLabel m)
    (ha : PacketAtom.raw sign α ∈ (PacketFormula.transition (C := K.core) t.sign t.band t.prefixValues
      ((derivativeForwardResponse D K hcover hcut (derivativeForwardBounds K) R ι A h hr E).bounds.transition t ht).truncation.terms.toList).atoms) :
    ∀ z ∈
    (((derivativeForwardResponse D K hcover hcut (derivativeForwardBounds K) R ι A h hr E).family.test i).geometry.room
      t.sign t.band).fringe,
        ((derivativeForwardResponse D K hcover hcut (derivativeForwardBounds K) R ι A h hr E).family.test i).MainDemandAt
    (derivPlan D K R).working sign α z := by
  rw [(derivativeForwardResponse_estimates D K hcover hcut _ (derivativeForwardBounds_spec K)).1
    R ι A h hr E t ht] at ha
  rcases (derivativeResponse_raw_transition t.sign sign t.band t.prefixValues α _).mp ha with
    ⟨rfl, rfl⟩ | ⟨a, hterm, rfl, rfl⟩
  · have hp : (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈
        (derivPlan D K R).working.labels :=
      (buildInitialSourcePlan K.core R).parent_requested t ht
    exact fun _ hz => Or.inl ⟨_, _, rfl, hp, BandRoom.fringe_subset_belowSide _ hz⟩
  · have hu := (derivPlan D K R).child_use t ht a (Finset.mem_toList.mp hterm)
    exact fun _ hz => Or.inr ⟨_, hu, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hz⟩

/-- Full differentiated bounds on the actual source-intersected response.
The background certificate is produced by the same concrete derivative
construction; the main-atom coverage is discharged by the actual plan.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
def derivativeSourceRestrictedResponseBounds (D : PacketData C)
    (K : DerivativeConstruction C S slot) (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) (hbg : DerivativeBackgroundDomains K)
    (hcut : DerivativeCutoffSources K)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (derivPlan D K R).working ι)
    (h : A.Covers (derivPlan D K R).comparisons) (hr : derivFamilyRooms D K R ι A)
    (E : ∀ i, PacketFlagEvaluation K.core (A.test i)) :
    DifferentiatedPacketBounds
      (derivativeForwardResponse D K hcover hcut (derivativeForwardBounds K) R ι A h hr E).family
      (derivativeSourceRestrictedResponseEvaluation D K R ι A h hr E) := by
  let source := derivPlannedBaseResponse D K R ι A h hr E
  let hO := PacketRequest.overlay_refines_right
    ((K.evaluationMap.refines _).trans (derivativeForward_refines D K R))
  let mapped := fun i => K.evaluationMap.evaluateOverlay
    (derivativeForward_refines D K R) (source.evaluation i)
  have hBG : ∀ i l sign α, (mapped i).backgroundRawDomain l sign α ⊆
      (source.evaluation i).backgroundRawDomain l sign α := by
    intro i l sign α
    exact (hbg _ _ (derivativeForward_refines D K R) _ (source.evaluation i) l sign α).le
  exact derivativeSourceIntersection_bounds hO rfl source.family source.evaluation mapped hBG
    (derivativeForwardResponse D K hcover hcut (derivativeForwardBounds K) R ι A h hr E).bounds
    source.bounds.threshold source.bounds.threshold_expressions source.bounds.coverage
    (fun t ht i sign α mem z hz =>
      derivativeSourceResponse_transition_domains D K hcover hcut R ι A h hr E t ht i sign α mem z
        (by
          change z ∈ (((source.family.test i).weaken hO).geometry.room t.sign t.band).fringe
          rwa [(source.family.test i).weaken_room_of_backstep hO rfl]))

end Hilbert16.InversePackets.DatumEstimates
