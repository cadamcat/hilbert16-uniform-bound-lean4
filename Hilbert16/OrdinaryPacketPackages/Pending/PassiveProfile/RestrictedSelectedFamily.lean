import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Differentiated
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialStripData
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileCertificates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileHistories
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileTailStates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfiledValues
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveLabelGrowth
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.RestrictedHistoryFamily
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.StartFloorRestriction
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.StoredCertificate
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveRequestFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveWordFacts
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Filter
open scoped Topology

/- Push of a growth extension of the working request, with its ordinary room
replaced by the old room, is a growth extension of the old request and has the
shape of the push. -/
private theorem passiveNormalizedSource_growthExtension
    {m n q k : ℕ} {b : Space n} (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r))
    (W : PacketRequest m n k b)
    (hW : (passivePushRequest r R).Refines W)
    (X : PacketRequest m (n + q) k (Fin.append b r))
    (hX : X.GrowthExtension (passiveWorkingRequest r R W)) :
    ((passivePushRequest r X).withRoom W.ordinary).GrowthExtension W ∧
      ((passivePushRequest r X).withRoom W.ordinary).SameGrowthShape
        (passivePushRequest r X) := by
  let Nrm := (passivePushRequest r X).withRoom W.ordinary
  let WR := passiveWorkingRequest r R W
  obtain ⟨_, hpush, _, _, _, hpushpull, _, _, _, _, _⟩ := passiveWordFacts n q k
  have hWderiv := hW.2.2.1
  rcases hX.refines with ⟨hl, hj, _, hu, hw, he, ht, hn, hjet, hTaylor, hb, _, _, hreq⟩
  have hderiv : Nrm.derivatives ⊆ W.derivatives := by
    intro v hv
    have hvX : passiveLiftWord n q k v ∈ X.derivatives := (hpush _ v).1 hv
    have hvU : passiveLiftWord n q k v ∈
        passivePullWords (q := q) W.derivatives ∪ R.derivatives := by
      simpa [WR, passiveWorkingRequest, requestWithWordsRoom] using hX.derivatives hvX
    rcases Finset.mem_union.mp hvU with hL | hR
    · have hvW : v ∈ passivePushWords (passivePullWords (q := q) W.derivatives) :=
        (hpush _ v).2 hL
      simpa [hpushpull] using hvW
    · have hvR : v ∈ (passivePushRequest r R).derivatives := by
        simpa [passivePushRequest, requestWithWordsRoom] using (hpush R.derivatives v).2 hR
      exact hWderiv hvR
  have href : Nrm.Refines W := by
    refine ⟨?_, ?_, hderiv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hl
    · exact hj
    · intro u huX
      exact hu u huX
    · exact hw
    · intro j
      exact le_of_eq (congrFun hX.maximumJoinEpsilon j)
    · intro t htX
      exact ht t htX
    · exact hn
    · exact hjet
    · exact hTaylor
    · exact hb
    · exact subset_rfl
    · exact subset_rfl
    · intro U hU
      obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
      exact passiveWorkingRequest_requirement_project r R W hW (hreq V hV)
  refine ⟨?_, ⟨rfl, rfl, rfl, rfl⟩⟩
  exact ⟨href, hX.retainedJoins, hderiv, hX.maximumJoinEpsilon, hX.normalizations,
    hX.jetOrder, hX.taylorOrder, hX.backstep, hX.angularBufferPowers,
    hX.safeIntervalLength, hX.collarWindowConstant⟩

private theorem packetTest_workingAnchor_of_heq
    {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    {R R' : PacketRequest m n k b} (hR : R = R')
    {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (h : HEq T T') :
    T.workingAnchor = T'.workingAnchor := by
  subst hR
  cases eq_of_heq h
  rfl

/- Realize the supplied Q/L with the accepted restricted-history renderer.
Copy L.family and its evaluation/bounds; retain Q paths, thresholds and anchors.
Transfer forward/angular/rate data and use normalized old request shapes for growth.
Use the actual old histories and threshold equality for the source ImageAlong.
Construct transport and exact old-anchor synchronization from those histories.
Apply the stored scalar-certificate helper; sourceGrowth gives the separate GrowthAt. -/
/-- A supplied restricted profile lift over a certified source family gives
an actual selected passive family with synchronized retained scalar controls.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:46–77,288–304,746–784. -/
theorem passiveRestrictedProfileSelectedFamily_exists
    {Tag : Type} {m n k N : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (restriction : PacketStartRestrictionStatement P.core)
    (V : PacketAvailability (passiveCore P q r) (passivePlan P r))
    (e : PassiveStoredHistory P q r V₀ ≃ V.History)
    (state : ∀ h, V.state (e h) = h.state)
    (U₀ : UniformForwardAnchorProduction P.core P.data.plan V₀)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b)
    (hW : (passivePushRequest r R).Refines W)
    (S₀ : SelectedHistoryFamily V₀ U₀.rateConstant W)
    (certified : U₀.certified W S₀)
    (sourceGrowth : S₀.GrowthAt (passivePushRequest r R) U₀.growthBound)
    (cut : ℕ → ℝ)
    (cut_ge : ∀ a, (S₀.family.test a).geometry.commonStart ≤ cut a)
    (cut_before : ∀ a, cut a = (S₀.family.test a).workingAnchor - W.backstep)
    (Q : PacketFamilyStartRestriction S₀.family S₀.evaluation S₀.bounds cut
      (fun a => (S₀.family.test a).workingAnchor))
    (angular : UniformFamilyControls Q.controlled.family)
    (L : PassiveFamilyLift r Q.controlled.family R)
    (target : ℕ → Space (n + q))
    (scalar : ℕ → OrdinaryTest 1 (0 : Space 1) N)
    (controls : ScalarForwardRealControls scalar (fun a => (S₀.family.test a).workingAnchor - W.backstep))
    (lift_anchor : ∀ a, (L.lift a).anchor = (S₀.family.test a).workingAnchor)
    (value : ∀ a z, (L.lift a).ordinary.value z =
      profiledOrdinaryValue (Fin.append b r) (target a) ((scalar a).value z 0))
    (reference : ∀ a u j, (L.lift a).ordinary.real_reference u j =
      Fin.append b r j + (scalar a).real_reference u 0 * (target a j - Fin.append b r j))
    (domain : ∀ a, (L.lift a).ordinary.domain =
      (scalar a).domain ∩ (S₀.family.test a).ordinary.domain)
    (room : ScalarInitialRoomControls scalar
      (fun a sign j => ((Q.controlled.family.test a).geometry.room sign j).domain)
      (fun a => (Q.controlled.family.test a).geometry.commonStart))
    (K : ℝ) (hK : 0 ≤ K)
    (target_bound : ∀ a, ‖target a - Fin.append b r‖ ≤ K) :
    ∃ (S : SelectedHistoryFamily V U₀.rateConstant (passiveWorkingRequest r R W))
      (stored : ℕ → PassiveProfileHistory P q r V₀),
      S.family = L.family ∧ HEq S.evaluation (L.evaluation Q.evaluation) ∧
      (∀ a, S.history a = e (.profile (stored a))) ∧
      (∀ a, (stored a).old = S₀.history a ∧ (stored a).request = R ∧
        (stored a).target = target a ∧
        (stored a).scalar.domain = (scalar a).domain ∧
        (stored a).scalar.value = (scalar a).value ∧
        (stored a).scalar.real_reference = (scalar a).real_reference ∧
        (stored a).scalar.start = (scalar a).start ∧
        (stored a).scalar.halfWidth = (scalar a).halfWidth ∧
        (stored a).tail.cut = cut a ∧
        (stored a).tail.anchor = (S₀.family.test a).workingAnchor) ∧
      S₀.ImageAlong (fun h => (e.symm h).old) S ∧
      PassiveStoredControlledCertified P q r V₀ V e U₀ (passiveWorkingRequest r R W) S ∧
      S.GrowthAt R (fun X => U₀.growthBound (passivePushRequest r X)) := by
  obtain ⟨_, _, hPushGrowth, _⟩ :=
    passiveRequestFacts (m := m) (n := n) (q := q) (k := k) (b := b) r
  have hderiv : ∃ D : ℝ, ∀ a sign j z,
    z ∈ ((Q.controlled.family.test a).geometry.room sign j).domain →
      ‖deriv (scalar a).value z‖ ≤ D := by
    obtain ⟨_, D, hD⟩ := room
    exact ⟨D, hD⟩
  have hstateGrowth : ∀ a (Qreq : PacketRequest m (n + q) k (Fin.append b r)),
      Qreq.GrowthExtension R →
        PacketLabelGrowth (V₀.state (S₀.history a)).family
          (V₀.state (S₀.history a)).evaluation (passivePushRequest r Qreq)
          (U₀.growthBound (passivePushRequest r Qreq)) := by
    intro a Qreq hQ
    exact (sourceGrowth (passivePushRequest r Qreq) (hPushGrowth Qreq R hQ)).2 a
  obtain ⟨stored, hstored, hmem⟩ :=
    passiveRestrictedProfileHistoryFamily_exists P q r V₀ restriction V e state R W hW
      S₀.family cut (fun a => (S₀.family.test a).workingAnchor) cut_ge (fun _ => le_rfl)
      cut_before Q.controlled L target scalar controls lift_anchor value reference domain
      hderiv S₀.history S₀.request S₀.tests U₀.growthBound hstateGrowth
  have hpath : ∀ a, (L.family.test a).path = (S₀.family.test a).path :=
    fun a => (Q.controlled.tests a).path
  have hanchor : ∀ a, (L.family.test a).workingAnchor =
      (S₀.family.test a).workingAnchor := by
    intro a
    have hwa : (L.family.test a).workingAnchor = (L.lift a).anchor := rfl
    exact hwa.trans (lift_anchor a)
  have hwaQ : ∀ a, (L.family.test a).workingAnchor =
      (Q.controlled.family.test a).workingAnchor := by
    intro a
    rw [hanchor a]
    exact (Q.controlled.tests a).anchor.symm
  have hthresh : L.family.threshold = S₀.family.threshold := Q.controlled.threshold
  have hcmp : L.family.threshold.comparisons = S₀.family.threshold.comparisons :=
    congrArg RateThreshold.comparisons hthresh
  have hstartLe : ∀ a, (S₀.family.test a).geometry.commonStart ≤
      (L.family.test a).geometry.commonStart := by
    intro a
    have hcs : (L.family.test a).geometry.commonStart = cut a :=
      (Q.controlled.tests a).start
    rw [hcs]
    exact cut_ge a
  have hforward : L.family.UniformClockFreeThresholds := by
    intro H hfree hmemH bs hbs
    have hmem0 : ∀ e ∈ H.comparisons, ∃ t ∈ S₀.family.threshold.comparisons, e.1 = t.1 := by
      intro expr hexpr
      obtain ⟨t, ht, he1⟩ := hmemH expr hexpr
      exact ⟨t, hcmp ▸ ht, he1⟩
    obtain ⟨N, hN⟩ := S₀.forward H hfree hmem0 bs hbs
    exact ⟨N, fun q hq u hu => by
      have hu0 : (S₀.family.test q).workingAnchor - bs ≤ u := by rwa [hanchor q] at hu
      simpa [hpath q] using hN q hq u hu0⟩
  have hfar : Tendsto (fun q => (L.family.test q).workingAnchor) atTop atTop := by
    have hfun : (fun q => (L.family.test q).workingAnchor) =
        fun q => (S₀.family.test q).workingAnchor := funext hanchor
    rw [hfun]
    exact S₀.anchors_far
  have hrate : ∀ q (i : Fin m) (u : ℝ), (L.family.test q).geometry.commonStart < u →
      (L.family.test q).path.referenceLog i u ≤
        U₀.rateConstant * (L.family.test q).path.rate i u := by
    intro q i u hu
    have hu0 : (S₀.family.test q).geometry.commonStart < u := lt_of_le_of_lt (hstartLe q) hu
    simpa [hpath q] using S₀.rate q i u hu0
  let hcontrols : UniformFamilyControls L.family := {
    start := angular.start
    start_bound := fun q => by rw [hwaQ q]; exact angular.start_bound q
    path_bound := fun q => by rw [hwaQ q]; exact angular.path_bound q
    polylogPower := angular.polylogPower
    polylog_bound := angular.polylog_bound
    bufferPower := angular.bufferPower
    buffer_bound := angular.buffer_bound
    sideWeight := angular.sideWeight
    side_weight_bound := angular.side_weight_bound
    epsilon := angular.epsilon
    epsilon_positive := angular.epsilon_positive
    epsilon_fixed := angular.epsilon_fixed
  }
  let S : SelectedHistoryFamily V U₀.rateConstant (passiveWorkingRequest r R W) := {
    family := L.family
    evaluation := L.evaluation Q.evaluation
    bounds := passiveLiftDifferentiatedBounds L Q.evaluation Q.differentiated.bounds
    history := fun a => e (.profile (stored a))
    request := fun a => (hmem a).1
    tests := fun a => (hmem a).2.1
    lifts := fun a => (hmem a).2.2.1.trans ((S₀.lifts a).trans (Q.agreement a).lifts.symm)
    forward := hforward
    clock_split := fun expr hexpr => S₀.clock_split expr (hcmp ▸ hexpr)
    controls := hcontrols
    anchors_far := hfar
    rate := hrate
  }
  have hLabel : S.LabelGrowth (fun X => U₀.growthBound (passivePushRequest r X)) := by
    intro Lr hLr
    obtain ⟨hExt, hShape⟩ := passiveNormalizedSource_growthExtension r R W hW Lr hLr
    have hAtN := U₀.certified_growth W S₀ certified
      ((passivePushRequest r Lr).withRoom W.ordinary) hExt
    have hAtPush := PacketLabelGrowth.of_sameShape hShape.symm hAtN
    have hK := U₀.growthBound_sameShape _ _ hShape
    rw [hK] at hAtPush
    exact passiveLiftLabelGrowth L Q.evaluation Lr (Q.growth _ _ hAtPush)
  have hGrowthAt : S.GrowthAt R (fun X => U₀.growthBound (passivePushRequest r X)) := by
    intro Lr hLr
    have hPush : (passivePushRequest r Lr).GrowthExtension (passivePushRequest r R) :=
      hPushGrowth Lr R hLr
    refine ⟨passiveLiftLabelGrowth L Q.evaluation Lr
      (Q.growth _ _ ((sourceGrowth (passivePushRequest r Lr) hPush).1)), ?_⟩
    intro a
    exact (hmem a).2.2.2 Lr hLr
  have hImage : S₀.ImageAlong (fun h => (e.symm h).old) S := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      change (e.symm (e (.profile (stored a)))).old = S₀.history a
      rw [Equiv.symm_apply_apply]
      exact (hstored a).1
    · intro expr hexpr
      exact ⟨expr, hcmp.symm ▸ hexpr, rfl⟩
    · intro expr hexpr
      exact ⟨expr, hcmp ▸ hexpr, rfl⟩
  have hsync : ∀ a, (e.symm (S.history a)).anchor =
      ((V₀.state (e.symm (S.history a)).old).family.test ()).workingAnchor := by
    intro a
    have happ : e.symm (S.history a) = .profile (stored a) :=
      Equiv.symm_apply_apply e _
    rcases hstored a with ⟨hold, _, _, _, _, _, _, _, _, hanc⟩
    rw [happ]
    dsimp only [PassiveStoredHistory.anchor, PassiveStoredHistory.old]
    rw [hanc, hold]
    exact (packetTest_workingAnchor_of_heq (S₀.request a) (S₀.tests a)).symm
  have hStoredCert : PassiveStoredCertified P q r V₀ V e U₀
      (passiveWorkingRequest r R W) S :=
    ⟨⟨⟨W, S₀, hImage, certified⟩, hLabel⟩, hsync⟩
  have hdom : ∀ a, (stored a).scalar.domain = (scalar a).domain := by
    intro a
    rcases hstored a with ⟨_, _, _, h, _, _, _, _, _, _⟩
    exact h
  have hval : ∀ a, (stored a).scalar.value = (scalar a).value := by
    intro a
    rcases hstored a with ⟨_, _, _, _, h, _, _, _, _, _⟩
    exact h
  have hrefS : ∀ a, (stored a).scalar.real_reference = (scalar a).real_reference := by
    intro a
    rcases hstored a with ⟨_, _, _, _, _, h, _, _, _, _⟩
    exact h
  have hwidth : ∀ a, (stored a).scalar.halfWidth = (scalar a).halfWidth := by
    intro a
    rcases hstored a with ⟨_, _, _, _, _, _, _, h, _, _⟩
    exact h
  have htarget : ∀ a, ‖(stored a).target - Fin.append b r‖ ≤ K := by
    intro a
    rcases hstored a with ⟨_, _, h, _, _, _, _, _, _, _⟩
    simpa [h] using target_bound a
  have hcontrolled :=
    passiveProfile_controlledCertificate_of_scalarFamily P q r V₀ V e U₀
      (passiveWorkingRequest r R W) S stored
      (fun a => Equiv.symm_apply_apply e (.profile (stored a))) hStoredCert scalar
      (controls.mono (fun a => by
        change _ ≤ (Q.controlled.family.test a).geometry.commonStart
        rw [(Q.controlled.tests a).start, cut_before]))
      hdom hval hrefS hwidth K hK htarget room
  exact ⟨S, stored, rfl, HEq.rfl, fun _ => rfl, hstored, hImage, hcontrolled, hGrowthAt⟩

end Hilbert16.OrdinaryPacketPackages
