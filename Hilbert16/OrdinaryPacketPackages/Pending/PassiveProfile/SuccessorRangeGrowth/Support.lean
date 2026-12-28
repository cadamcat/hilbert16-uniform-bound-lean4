import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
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
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.RangeCertificates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileHistories
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileTailStates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfiledValues
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
import Hilbert16.OrdinaryPacketPackages.Pending.PassivePlanningTube
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.RetainedTail
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.TailGeometry
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages.SuccessorRangeGrowthProof
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem packetTest_fields_of_requestEq
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R₁ R₂ : PacketRequest m n k b} (hR : R₁ = R₂)
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂} (hT : HEq T₁ T₂) :
    T₁.path = T₂.path ∧
    T₁.geometry.epsilon = T₂.geometry.epsilon ∧
    T₁.geometry.room = T₂.geometry.room := by
  subst hR
  cases eq_of_heq hT
  exact ⟨rfl, rfl, rfl⟩

private theorem state_test_fields
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {st₁ st₂ : PacketPathState C} (hst : st₁ = st₂) :
    (st₁.family.test ()).path = (st₂.family.test ()).path ∧
    (st₁.evaluation ()).lift = (st₂.evaluation ()).lift ∧
    (st₁.family.test ()).geometry.epsilon = (st₂.family.test ()).geometry.epsilon ∧
    (st₁.family.test ()).geometry.room = (st₂.family.test ()).geometry.room := by
  cases hst
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem evaluation_at_lift_of_heq
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {fam fam' : ControlledPacketTests F b R ℕ} (hfam : fam = fam')
    {E : ∀ i, PacketEvaluation C (fam.test i)}
    {E' : ∀ i, PacketEvaluation C (fam'.test i)}
    (hE : HEq E E') (a : ℕ) : (E a).lift = (E' a).lift := by
  revert E
  rw [hfam]
  intro E hE
  exact congrArg PacketEvaluation.lift (congrFun (eq_of_heq hE) a)

private theorem determination_logarithm_eq {m k : ℕ} {F : FlagSignature m k}
    {P₁ P₂ : FreePath F} {G₁ : AngularGeometry P₁} {G₂ : AngularGeometry P₂}
    (hP : P₁ = P₂) (hd : HEq G₁.determination G₂.determination)
    (sign : Bool) (j l : Fin m) (z : ℂ) :
    (G₁.determination sign j).logarithm l z = (G₂.determination sign j).logarithm l z := by
  cases hP
  have h : G₁.determination = G₂.determination := eq_of_heq hd
  rw [h]

/-- A later source request refining the pushed outer room stays inside the
passive half-slack tube. -/
theorem sourceTube_subset {m n q k : ℕ} {b : Space n} (r : Space q)
    (R₀ : PacketRequest m (n + q) k (Fin.append b r))
    (W W' : PacketRequest m n k b)
    (hPushRefines : (passivePushRequest r R₀).Refines W)
    (hLaterW : LaterRequestExtension W W') :
    W'.ordinary.larger ⊆ passivePushLarger r R₀.ordinary := by
  rcases hLaterW.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hLargeW', _⟩
  rcases hPushRefines with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hLargeW, _⟩
  exact (hLargeW'.trans hLargeW).trans (passivePlanningLarger_subset_tube r R₀.ordinary)

/-- Growth at the outer-room-restored request transfers to the later request at
the same pushed request growth constants. -/
theorem growthAt_of_withRoom
    {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (V : PacketAvailability (passiveCore P q r) (passivePlan P r))
    (U₀ : UniformForwardAnchorProduction P.core P.data.plan V₀)
    (R₀ R' R'' : PacketRequest m (n + q) k (Fin.append b r))
    (S' : SelectedHistoryFamily V U₀.rateConstant R'')
    (hGrowthOuter : S'.GrowthAt (R'.withRoom R₀.ordinary)
      (fun X => U₀.growthBound (passivePushRequest r X))) :
    S'.GrowthAt R' (fun X => U₀.growthBound (passivePushRequest r X)) := by
  intro L hL
  let Y := L.withRoom R₀.ordinary
  rcases hL.refines with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, _, _, hreq⟩
  have hRefY : Y.Refines (R'.withRoom R₀.ordinary) :=
    ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, subset_rfl, subset_rfl, hreq⟩
  have hY : Y.GrowthExtension (R'.withRoom R₀.ordinary) :=
    ⟨hRefY, hL.retainedJoins, hL.derivatives, hL.maximumJoinEpsilon, hL.normalizations,
      hL.jetOrder, hL.taylorOrder, hL.backstep, hL.angularBufferPowers,
      hL.safeIntervalLength, hL.collarWindowConstant⟩
  obtain ⟨hFamY, hMemY⟩ := hGrowthOuter Y hY
  have hShapeLY : L.SameGrowthShape Y := ⟨rfl, rfl, rfl, rfl⟩
  have hShapePush : (passivePushRequest r L).SameGrowthShape (passivePushRequest r Y) :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hBoundEq : U₀.growthBound (passivePushRequest r L) =
      U₀.growthBound (passivePushRequest r Y) :=
    U₀.growthBound_sameShape _ _ hShapePush
  refine ⟨?_, fun a => ?_⟩
  · dsimp only at hFamY ⊢
    rw [hBoundEq]
    exact PacketLabelGrowth.of_sameShape hShapeLY hFamY
  · have hMemYa := hMemY a
    dsimp only at hMemYa ⊢
    rw [hBoundEq]
    exact PacketLabelGrowth.of_sameShape hShapeLY hMemYa

/-- Uniform horizontal-phase bounds survive start restriction and passive lift. -/
theorem uniformHorizontalPhase_of_lift
    {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (r : Space q)
    (V : PacketAvailability (passiveCore P q r) (passivePlan P r))
    (rateConstant : ℝ)
    {W' : PacketRequest m n k b}
    {B_fam : ControlledPacketTests F b W' ℕ}
    (hBPhase : UniformHorizontalPhase B_fam)
    {cut anchor : ℕ → ℝ}
    (Qc : ControlledPacketStartRestriction B_fam cut anchor)
    {outer : PacketRequest m (n + q) k (Fin.append b r)}
    (L : PassiveFamilyLift r Qc.family outer)
    (S' : SelectedHistoryFamily V rateConstant (passiveWorkingRequest r outer W'))
    (hS'Fam : S'.family = L.family) :
    UniformHorizontalPhase S'.family := by
  obtain ⟨c, U, hPhase⟩ := hBPhase
  refine ⟨c, U, fun a sign j z hz hU => ?_⟩
  rw [hS'Fam] at hz ⊢
  have hzQ : z ∈ ((Qc.family.test a).geometry.room sign j).domain := hz
  rw [(Qc.tests a).domains sign j] at hzQ
  have hLogFun :
      (fun w => ((((L.family.test a).geometry.determination sign j).logarithm j w).im)) =
        (fun w => ((((B_fam.test a).geometry.determination sign j).logarithm j w).im)) := by
    funext w
    exact congrArg Complex.im
      (determination_logarithm_eq (Qc.tests a).path (Qc.tests a).determination sign j j w)
  have hPathEq : (L.family.test a).path = (B_fam.test a).path := (Qc.tests a).path
  rw [hLogFun, hPathEq]
  exact hPhase a sign j z hzQ.1 hU

/-- Retained path, lift and geometry links between a certified profile family
and its underlying source family. -/
theorem storedCurrent_bridge
    {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (V : PacketAvailability (passiveCore P q r) (passivePlan P r))
    (e : PassiveStoredHistory P q r V₀ ≃ V.History)
    (state : ∀ h, V.state (e h) = h.state)
    (rateConstant : ℝ)
    (R : PacketRequest m (n + q) k (Fin.append b r))
    (S : SelectedHistoryFamily V rateConstant R)
    (W : PacketRequest m n k b)
    (S₀ : SelectedHistoryFamily V₀ rateConstant W)
    (stored : ℕ → PassiveProfileHistory P q r V₀)
    (hMembers : ∀ a, e.symm (S.history a) = .profile (stored a))
    (hOld : ∀ a, (stored a).old = S₀.history a) (a : ℕ) :
    (S.family.test a).path = (S₀.family.test a).path ∧
    (S.evaluation a).lift = (S₀.evaluation a).lift ∧
    (S.family.test a).geometry.epsilon = (S₀.family.test a).geometry.epsilon ∧
    (∀ sign j, ((S₀.family.test a).geometry.room sign j).start ≤
      ((S.family.test a).geometry.room sign j).start) ∧
    (∀ sign j, ((S.family.test a).geometry.room sign j).good =
      ((S₀.family.test a).geometry.room sign j).good) ∧
    (∀ sign j z, z ∈ ((S.family.test a).geometry.room sign j).collar ↔
      z ∈ ((S₀.family.test a).geometry.room sign j).collar ∧
        ((S.family.test a).geometry.room sign j).start < z.re) := by
  let h := stored a
  have hState : V.state (S.history a) = h.tail.toState := by
    have hst := state (e.symm (S.history a))
    rw [Equiv.apply_symm_apply, hMembers a] at hst
    exact hst
  have hSFields := packetTest_fields_of_requestEq (S.request a) (S.tests a)
  have hStFields := state_test_fields hState
  have hRet := passiveProfileTailState_retained h.tail
  have hGeom := passiveProfileTailState_geometry h.tail
  have hOldFields := state_test_fields (congrArg V₀.state (hOld a))
  have hS₀Fields := packetTest_fields_of_requestEq (S₀.request a) (S₀.tests a)
  have hRoomS : (S.family.test a).geometry.room = (h.tail.toState.family.test ()).geometry.room :=
    hSFields.2.2.symm.trans hStFields.2.2.2
  have hRoomS₀ : (S₀.family.test a).geometry.room =
      ((V₀.state h.old).family.test ()).geometry.room :=
    hS₀Fields.2.2.symm.trans hOldFields.2.2.2.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hSFields.1.symm.trans (hStFields.1.trans (hRet.1.trans (hOldFields.1.trans hS₀Fields.1)))
  · exact (S.lifts a).symm.trans
      (hStFields.2.1.trans (hRet.2.2.1.trans (hOldFields.2.1.trans (S₀.lifts a))))
  · exact hSFields.2.1.symm.trans
      (hStFields.2.2.1.trans (hGeom.2.1.trans (hOldFields.2.2.1.trans hS₀Fields.2.1)))
  · intro sign j
    rw [hRoomS, hRoomS₀]
    exact hGeom.1 sign j
  · intro sign j
    rw [hRoomS, hRoomS₀]
    exact hGeom.2.2.1 sign j
  · intro sign j z
    rw [hRoomS, hRoomS₀]
    exact hGeom.2.2.2 sign j z

/-- Assemble the passive `SelectedHistoryFamily.Successor` relation from the
source successor, restricted family `Q` and lifted family `L`. -/
theorem successor_of_exactLift
    {Tag : Type} {m n q k N : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (V : PacketAvailability (passiveCore P q r) (passivePlan P r))
    (e : PassiveStoredHistory P q r V₀ ≃ V.History)
    (state : ∀ h, V.state (e h) = h.state)
    (rateConstant : ℝ)
    (R₀ : PacketRequest m (n + q) k (Fin.append b r))
    (W W' : PacketRequest m n k b)
    (S : SelectedHistoryFamily V rateConstant (passiveWorkingRequest r R₀ W))
    (S₀ : SelectedHistoryFamily V₀ rateConstant W)
    (stored : ℕ → PassiveProfileHistory P q r V₀)
    (hMembers : ∀ a, e.symm (S.history a) = .profile (stored a))
    (hOld : ∀ a, (stored a).old = S₀.history a)
    (shift : ℝ)
    (B : SelectedHistoryFamily V₀ rateConstant W')
    (hBSucc : S₀.Successor shift B)
    (cut : ℕ → ℝ)
    (hCutGe : ∀ a, (B.family.test a).geometry.commonStart ≤ cut a)
    (Q : PacketFamilyStartRestriction B.family B.evaluation B.bounds cut
      (fun a => (B.family.test a).workingAnchor))
    (hQAnchor : ∀ a, (Q.controlled.family.test a).workingAnchor =
      (S.family.test a).workingAnchor + shift)
    (outer : PacketRequest m (n + q) k (Fin.append b r))
    (L : PassiveFamilyLift r Q.controlled.family outer)
    (hLAnchor : ∀ a, (L.lift a).anchor = (Q.controlled.family.test a).workingAnchor)
    (scalar : ℕ → OrdinaryTest 1 (0 : Space 1) N)
    (hSValue : ∀ a z, (S.family.test a).ordinary.value z =
      profiledOrdinaryValue (Fin.append b r) (stored a).target ((scalar a).value z 0))
    (hLValue : ∀ a z, (L.lift a).ordinary.value z =
      profiledOrdinaryValue (Fin.append b r) (stored a).target ((scalar a).value z 0))
    (S' : SelectedHistoryFamily V rateConstant (passiveWorkingRequest r outer W'))
    (hS'Fam : S'.family = L.family)
    (hS'Eval : HEq S'.evaluation (L.evaluation Q.evaluation)) :
    S.Successor shift S' := by
  intro a
  obtain ⟨hPathS, hLiftS, hEpsS, hStartS, hGoodS, hCollarS⟩ :=
    storedCurrent_bridge P r V₀ V e state rateConstant
      (passiveWorkingRequest r R₀ W) S W S₀ stored hMembers hOld a
  obtain ⟨hBSame, _, hBLift, hBJoins⟩ := hBSucc a
  have hPathS' : (S'.family.test a).path = (B.family.test a).path := by
    rw [hS'Fam]
    exact (Q.controlled.tests a).path
  have hOrdEq : (S.family.test a).ordinary.value = (S'.family.test a).ordinary.value := by
    funext z
    rw [hS'Fam]
    change (S.family.test a).ordinary.value z = (L.lift a).ordinary.value z
    rw [hSValue a z, hLValue a z]
  have hSamePath : SamePacketPath (S.family.test a) (S'.family.test a) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hOrdEq⟩
    · rw [hPathS, hPathS']; exact hBSame.1
    · rw [hPathS, hPathS']; exact hBSame.2.1
    · rw [hPathS, hPathS']; exact hBSame.2.2.1
    · rw [hPathS, hPathS']; exact hBSame.2.2.2.1
    · rw [hPathS, hPathS']; exact hBSame.2.2.2.2.1
  have hAnchorEq : (S'.family.test a).workingAnchor =
      (S.family.test a).workingAnchor + shift := by
    rw [hS'Fam]
    change (L.lift a).anchor = _
    rw [hLAnchor a, hQAnchor a]
  have hEvalLift : (S'.evaluation a).lift = (Q.evaluation a).lift :=
    evaluation_at_lift_of_heq hS'Fam hS'Eval a
  have hLiftEq : (S'.evaluation a).lift = (S.evaluation a).lift :=
    hEvalLift.trans ((Q.agreement a).lifts.trans (hBLift.trans hLiftS.symm))
  have hEpsL : (S'.family.test a).geometry.epsilon =
      (Q.controlled.family.test a).geometry.epsilon := by
    rw [hS'Fam]; rfl
  have hRoomL : (S'.family.test a).geometry.room =
      (Q.controlled.family.test a).geometry.room := by
    rw [hS'Fam]; rfl
  refine ⟨hSamePath, hAnchorEq, hLiftEq, ?_⟩
  intro sign j hj
  obtain ⟨hBeps, hBgood, hBcollar⟩ := hBJoins sign j hj
  refine ⟨?_, ?_, ?_⟩
  · rw [hEpsL, (Q.controlled.tests a).epsilon, hBeps, hEpsS]
  · intro u huS' huS
    rw [hRoomL, (Q.controlled.family.test a).geometry.common_start sign j,
      (Q.controlled.tests a).start] at huS'
    have hBStart : ((B.family.test a).geometry.room sign j).start ≤ cut a := by
      rw [(B.family.test a).geometry.common_start sign j]
      exact hCutGe a
    have huB : ((B.family.test a).geometry.room sign j).start < u :=
      lt_of_le_of_lt hBStart huS'
    have huS₀ : ((S₀.family.test a).geometry.room sign j).start < u :=
      lt_of_le_of_lt (hStartS sign j) huS
    rw [hRoomL, ((Q.controlled.tests a).rooms sign j).2.1, hBgood u huB huS₀, hGoodS sign j]
  · intro z hzS' hStartSz
    rw [hRoomL, (Q.controlled.tests a).collars sign j] at hzS'
    have hStartS₀z : ((S₀.family.test a).geometry.room sign j).start < z.re :=
      lt_of_le_of_lt (hStartS sign j) hStartSz
    exact (hCollarS sign j z).mpr ⟨hBcollar z hzS'.1 hStartS₀z, hStartSz⟩

end Hilbert16.OrdinaryPacketPackages.SuccessorRangeGrowthProof
