import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneAvailability
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardGrowth
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneHistories
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
/-! # Exact states and geometry of selected derivative histories

Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77,95–127,245–313.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.DerivativeMonotoneForward

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
  Hilbert16.IndependentDerivatives Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- Cast a one-point family across an equality of its request. -/
theorem cast_family_test {R R' : PacketRequest m n k b}
    (fam : ControlledPacketTests F b R Unit) (T : PacketTest F n b R')
    (hR : R = R') (hT : HEq (fam.test ()) T) : (hR ▸ fam).test () = T := by
  subst hR
  exact eq_of_heq hT

theorem cast_family_samePath {R R' : PacketRequest m n k b}
    (fam : ControlledPacketTests F b R Unit) (hR : R = R') :
    SamePacketPath (fam.test ()) ((hR ▸ fam).test ()) := by
  subst hR
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cast_family_anchor {R R' : PacketRequest m n k b}
    (fam : ControlledPacketTests F b R Unit) (hR : R = R') :
    (fam.test ()).workingAnchor = ((hR ▸ fam).test ()).workingAnchor := by
  subst hR
  rfl

theorem cast_family_epsilon {R R' : PacketRequest m n k b}
    (fam : ControlledPacketTests F b R Unit) (hR : R = R') (j : Fin m) :
    (fam.test ()).geometry.epsilon j = ((hR ▸ fam).test ()).geometry.epsilon j := by
  subst hR
  rfl

theorem cast_family_start {R R' : PacketRequest m n k b}
    (fam : ControlledPacketTests F b R Unit) (hR : R = R') (sign : Bool) (j : Fin m) :
    ((fam.test ()).geometry.room sign j).start =
      (((hR ▸ fam).test ()).geometry.room sign j).start := by
  subst hR
  rfl

theorem cast_family_good {R R' : PacketRequest m n k b}
    (fam : ControlledPacketTests F b R Unit) (hR : R = R') (sign : Bool) (j : Fin m) (u : ℝ) :
    ((fam.test ()).geometry.room sign j).good u =
      (((hR ▸ fam).test ()).geometry.room sign j).good u := by
  subst hR
  rfl

theorem cast_family_collar {R R' : PacketRequest m n k b}
    (fam : ControlledPacketTests F b R Unit) (hR : R = R') (sign : Bool) (j : Fin m) :
    ((fam.test ()).geometry.room sign j).collar =
      (((hR ▸ fam).test ()).geometry.room sign j).collar := by
  subst hR
  rfl

theorem pathState_eq_heq {Q : PacketCore Tag F n b} {s t : PacketPathState Q}
    (hr : s.request = t.request) (hf : HEq s.family t.family) (he : HEq s.evaluation t.evaluation)
    (hb : HEq s.bounds t.bounds) : s = t := by
  cases s
  cases t
  cases hr
  cases hf
  cases he
  cases hb
  rfl

/-- A path state whose request, family and evaluation match a one-point family is that
family's exact state. The bounds witness is the state's own bounds, read after the
request equality has identified the two family types. -/
theorem packetPathState_exact_of_heq {Q : PacketCore Tag F n b}
    {R : PacketRequest m n k b} (s : PacketPathState Q)
    (fam : ControlledPacketTests F b R Unit)
    (ev : ∀ u, PacketEvaluation Q (fam.test u))
    (hr : s.request = R) (hf : HEq s.family fam) (he : HEq s.evaluation ev) :
    ∃ bounds : DifferentiatedPacketBounds fam ev,
      s = { request := R, family := fam, evaluation := ev, bounds := bounds } := by
  cases s
  subst hr
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq he
  exact ⟨_, rfl⟩

/-- The weakened base family, read at one member, is the reindexed weakened family.
Substitution of the base state avoids rewriting under `DerivativeMonotoneHistory.family`. -/
theorem derivFamily_heq_of_base (D : PacketData C) (K : DerivativeConstruction C S slot)
    {r Q : PacketRequest m n k b} (s : PacketPathState C)
    (fam : ControlledPacketTests F b Q ℕ) (ev : ∀ i, PacketEvaluation C (fam.test i)) (q : ℕ)
    (B : DifferentiatedPacketBounds (fam.reindex (fun _ => q)) (fun _ => ev q))
    (hs : s = {
      request := Q
      family := fam.reindex (fun _ => q)
      evaluation := fun _ => ev q
      bounds := B })
    (hpr : (K.evaluationMap.prepare (derivativeMonotoneRaised D K r)).Refines Q)
    (hprS : (K.evaluationMap.prepare (derivativeMonotoneRaised D K r)).Refines s.request) :
    HEq (s.family.weaken (PacketRequest.overlay_refines_right
        ((K.evaluationMap.refines (derivativeMonotoneRaised D K r)).trans hprS)) rfl)
      ((fam.weaken (PacketRequest.overlay_refines_right
        ((K.evaluationMap.refines (derivativeMonotoneRaised D K r)).trans hpr)) rfl).reindex
        (fun (_ : Unit) => q)) := by
  cases hs
  rfl

/-- The overlay evaluation of a base state is the overlay evaluation of its one-point member.
Substitution of the base state avoids rewriting under `DerivativeMonotoneHistory.evaluation`. -/
theorem derivEval_heq_of_base (D : PacketData C) (K : DerivativeConstruction C S slot)
    {r Q : PacketRequest m n k b} (s : PacketPathState C)
    (fam : ControlledPacketTests F b Q ℕ) (ev : ∀ i, PacketEvaluation C (fam.test i)) (q : ℕ)
    (B : DifferentiatedPacketBounds (fam.reindex (fun _ => q)) (fun _ => ev q))
    (hs : s = {
      request := Q
      family := fam.reindex (fun _ => q)
      evaluation := fun _ => ev q
      bounds := B })
    (hpr : (K.evaluationMap.prepare (derivativeMonotoneRaised D K r)).Refines Q)
    (hprS : (K.evaluationMap.prepare (derivativeMonotoneRaised D K r)).Refines s.request) :
    HEq (fun u => K.evaluationMap.evaluateOverlay hprS (s.evaluation u))
      (fun _ : Unit => K.evaluationMap.evaluateOverlay hpr (ev q)) := by
  cases hs
  rfl

theorem derivState_anchor (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    (h : DerivativeMonotoneHistory D K) :
    (((derivativeMonotoneAvailability D K reads hcover).state h).family.test ()).workingAnchor =
      ((D.availability.state h.baseHistory).family.test ()).workingAnchor :=
  rfl

theorem derivState_epsilon (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    (h : DerivativeMonotoneHistory D K) (j : Fin m) :
    (((derivativeMonotoneAvailability D K reads hcover).state h).family.test ()).geometry.epsilon j =
      ((D.availability.state h.baseHistory).family.test ()).geometry.epsilon j :=
  rfl

theorem derivState_start (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    (h : DerivativeMonotoneHistory D K) (sign : Bool) (j : Fin m) :
    ((((derivativeMonotoneAvailability D K reads hcover).state h).family.test ()).geometry.room sign j).start =
      (((D.availability.state h.baseHistory).family.test ()).geometry.room sign j).start :=
  congrArg BandRoom.start (derivativeMonotoneHistory_room h sign j)

theorem derivState_good (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    (h : DerivativeMonotoneHistory D K) (sign : Bool) (j : Fin m) (u : ℝ) :
    ((((derivativeMonotoneAvailability D K reads hcover).state h).family.test ()).geometry.room sign j).good u =
      (((D.availability.state h.baseHistory).family.test ()).geometry.room sign j).good u :=
  rfl

theorem derivState_ordinary_value (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    (h : DerivativeMonotoneHistory D K) :
    (((derivativeMonotoneAvailability D K reads hcover).state h).family.test ()).ordinary.value =
      ((D.availability.state h.baseHistory).family.test ()).ordinary.value :=
  rfl

theorem derivState_room_domain (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    (h : DerivativeMonotoneHistory D K) (sign : Bool) (j : Fin m) :
    ((((derivativeMonotoneAvailability D K reads hcover).state h).family.test ()).geometry.room sign j).domain =
      (((D.availability.state h.baseHistory).family.test ()).geometry.room sign j).domain :=
  congrArg BandRoom.domain (derivativeMonotoneHistory_room h sign j)

theorem cast_test_ordinary_value {R R' : PacketRequest m n k b}
    (fam : ControlledPacketTests F b R Unit) (hR : R = R') :
    (fam.test ()).ordinary.value = ((hR ▸ fam).test ()).ordinary.value := by
  subst hR
  rfl

theorem cast_test_room_domain {R R' : PacketRequest m n k b}
    (fam : ControlledPacketTests F b R Unit) (hR : R = R') (sign : Bool) (j : Fin m) :
    ((fam.test ()).geometry.room sign j).domain =
      (((hR ▸ fam).test ()).geometry.room sign j).domain := by
  subst hR
  rfl

theorem derivState_collar (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    (h : DerivativeMonotoneHistory D K) (sign : Bool) (j : Fin m) :
    ((((derivativeMonotoneAvailability D K reads hcover).state h).family.test ()).geometry.room sign j).collar =
      (((D.availability.state h.baseHistory).family.test ()).geometry.room sign j).collar :=
  congrArg BandRoom.collar (derivativeMonotoneHistory_room h sign j)

theorem samePacketPath_symm {R S : PacketRequest m n k b}
    {A : PacketTest F n b R} {B : PacketTest F n b S} (h : SamePacketPath A B) :
    SamePacketPath B A := by
  rcases h with ⟨a1, a2, a3, a4, a5, a6⟩
  exact ⟨a1.symm, a2.symm, a3.symm, a4.symm, a5.symm, a6.symm⟩

theorem samePacketPath_trans {R S T : PacketRequest m n k b}
    {A : PacketTest F n b R} {B : PacketTest F n b S} {C : PacketTest F n b T}
    (hAB : SamePacketPath A B) (hBC : SamePacketPath B C) : SamePacketPath A C := by
  rcases hAB with ⟨a1, a2, a3, a4, a5, a6⟩
  rcases hBC with ⟨b1, b2, b3, b4, b5, b6⟩
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6⟩

/-- Raising the side weight keeps refinement (a copy of the private lemma of DerivHistories.lean). -/
theorem refines_raise_copy {L R : PacketRequest m n k b} (h : L.Refines R) (W : ℝ) :
    (L.raiseSideWeight W).Refines (R.raiseSideWeight W) := by
  rcases h with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hT, hb, hs, hg, hreq⟩
  exact ⟨hl, hj, hd, hu, max_le_max hw le_rfl, he, ht, hn, hjet, hT, hb, hs, hg, hreq⟩


end Hilbert16.InversePackets.DatumEstimates.DerivativeMonotoneForward
