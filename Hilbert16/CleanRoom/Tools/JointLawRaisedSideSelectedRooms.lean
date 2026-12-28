import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
import Hilbert16.CleanRoom.Calculus.SharedRoomTests
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawContextAngularCut
import Hilbert16.CleanRoom.Tools.JointLawFullRoomTaylorReadback
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideAnchorMargins
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideGeometry
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideRooms
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideSelectedFamily
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.RequestRooms.AngularRooms
/-! # Common raised rooms for selected history families -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.RateFamilyPreparation
open private geometry_value from Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {plan : ∀ Q, PlannedPacketRequest C Q} {V : PacketAvailability C plan} {rate : ℝ}

set_option maxHeartbeats 1500000 in
/-- A cofinal tail of the selected family admits one inward raised side at
the requested backward cut. The ordinary and free functions, working
anchors, band flags and good contours are retained.
Source: 02-flags.tex:581–630; 03-separation.tex:91–112,142–147,191–205,1335–1392;
04-calculus.tex:34–77,95–158,717–785. -/
theorem selectedFamily_onRaisedSideRooms (S : SelectedHistoryFamily V rate W)
    (fit : R.Refines W) (spare : R.backstep + 2 ≤ W.backstep)
    (ordinary : RateGapOrdinaryGrowth S.family)
    (taylor : OrdinaryTaylorControl S.family R.taylorOrder) :
    ∃ (N : ℕ) (B : ControlledPacketTests F b R ℕ) (E : ∀ q, PacketFlagEvaluation C (B.test q)),
      B.InAngularRooms ∧ Nonempty (OrdinaryTaylorControl B R.taylorOrder) ∧ RateGapOrdinaryGrowth B ∧
      (∀ q, (B.test q).geometry.sidePower = (S.family.test (q + N)).geometry.sidePower) ∧
      B.threshold = S.family.threshold ∧
      ∀ q, (S.family.test (q + N)).SameInputs (B.test q) ∧
        (B.test q).workingAnchor = (S.family.test (q + N)).workingAnchor ∧
        (S.family.test (q + N)).geometry.commonStart ≤ (B.test q).geometry.commonStart ∧
        (E q).lift = (S.evaluation (q + N)).lift ∧
        (B.test q).geometry.epsilon = (S.family.test (q + N)).geometry.epsilon ∧
        (B.test q).ordinary.domain = (S.family.test (q + N)).ordinary.domain ∧
        (∀ sign j, ((B.test q).geometry.room sign j).domain ⊆ ((S.family.test (q + N)).geometry.room sign j).domain) ∧
        ∀ sign j u, (B.test q).geometry.commonStart < u →
          ((B.test q).geometry.room sign j).good u = ((S.family.test (q + N)).geometry.room sign j).good u := by
  let base := fullRoomWeakenFamily S.family fit S.family.commonBound le_rfl
  let w := S.controls.sideWeight + 1
  have raised (q : ℕ) : (S.family.test q).geometry.sideWeight + 1 ≤ w := by
    dsimp [w]
    linarith only [S.controls.side_weight_bound q]
  have weight : 0 ≤ w := (S.family.test 0).geometry.sideWeight_positive.le.trans (by linarith [raised 0])
  have paidWeight : R.minimumSideWeight ≤ w := (base.test 0).side_weight_guard.trans (by
    change (S.family.test 0).geometry.sideWeight ≤ w
    linarith [raised 0])
  have nonempty : (Finset.univ : Finset (Fin m)).Nonempty := ⟨C.firstBand, Finset.mem_univ _⟩
  let eps := Finset.univ.inf' nonempty S.controls.epsilon
  have positive : 0 < eps := (Finset.lt_inf'_iff nonempty).mpr fun j _ => S.controls.epsilon_positive j
  have angles q j : eps ≤ (S.family.test q).geometry.epsilon j :=
    (Finset.inf'_le S.controls.epsilon (Finset.mem_univ j)).trans_eq (S.controls.epsilon_fixed q j).symm
  obtain ⟨power, powerLarge, N, tail⟩ :=
    raisedSides_on_selected_family_with_margins S ordinary weight positive angles raised spare
  let c := max (2 * S.family.commonBound) (max 256 (48 * Real.exp 1))
  have big (q : ℕ) : 2 * (S.family.test q).geometry.constant ≤ c :=
    (mul_le_mul_of_nonneg_left (S.family.geometry_bound q) (by norm_num)).trans (le_max_left _ _)
  have cutInside q : (S.family.test (q + N)).geometry.commonStart <
      (S.family.test (q + N)).workingAnchor - R.backstep := by
    rw [(S.family.test (q + N)).geometry_backstep]
    linarith
  have oldPower q : (S.family.test (q + N)).geometry.bufferPower ≤ power :=
    (S.family.buffer_bound (q + N)).trans ((le_max_left _ _).trans powerLarge)
  have chosen (q : ℕ) :=
    exists_inwardSideRooms (S.family.test (q + N)).geometry (cutInside q) (by linarith [raised (q + N)])
      (big (q + N)) ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
      (oldPower q) (tail (q + N) (by omega)).1 (tail (q + N) (by omega)).2
  let rooms (q : ℕ) := (chosen q).choose
  let A := base.reindex (fun q => q + N)
  let G (q : ℕ) : AngularGeometry (A.test q).path := (rooms q).geometry
  have cut q : (G q).commonStart = (A.test q).geometry.commonStart := rfl
  have inside q sign j : ((G q).room sign j).domain ⊆ ((A.test q).geometry.room sign j).domain := by
    intro z hz
    exact (S.family.test (q + N)).mem_weaken_domain fit ((rooms q).domain_subset sign j hz)
      ((rooms q).start sign j ▸ hz.1)
  have errorBound q u (past : (G q).commonStart ≤ u) : (G q).error.value u ≤ A.geometry_error.value u :=
    A.geometry_error_bound q u ((A.test q).geometry_backstep ▸ (cut q ▸ past))
  obtain ⟨B, tests, threshold, _, newTaylor⟩ :=
    Hilbert16.CleanRoom.ControlledPacketTests.onSubgeometry_with_side_guard A G (fun q => (cut q).ge) inside
      (fun _ => rfl) (fun _ => paidWeight) (fun _ => rfl) (fun _ => rfl) A.geometry_error errorBound
      (fun _ => rfl) c (fun _ => le_max_right _ _) power (fun _ => le_rfl)
  have read (q : ℕ) {Z : Type} (f : ∀ {P : FreePath F}, AngularGeometry P → Z) :
      f (B.test q).geometry = f (G q) := geometry_value (tests q).1 (tests q).2.2.1 f
  have anchor q : (B.test q).workingAnchor = (S.family.test (q + N)).workingAnchor := by
    rw [(tests q).2.2.2, cut q, (A.test q).geometry_backstep]
    change (S.family.test (q + N)).workingAnchor - R.backstep + R.backstep = _
    ring
  have same q : (S.family.test (q + N)).SameInputs (B.test q) := by
    unfold PacketTest.SameInputs
    rw [(tests q).2.1, (tests q).1]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have subroom q sign j :
      ((B.test q).geometry.room sign j).domain ⊆ ((S.family.test (q + N)).geometry.room sign j).domain :=
    (read q (fun D => (D.room sign j).domain)).symm ▸ (rooms q).domain_subset sign j
  let E (q : ℕ) : PacketFlagEvaluation C (B.test q) :=
    Hilbert16.CleanRoom.PacketFlagEvaluation.onRetainedSubrooms (S.evaluation (q + N)).flag
      (funext (same q).input_eq) (subroom q)
      (fun sign j l z => by rw [read q (fun D => (D.determination sign j).background z l)]; rfl)
      (fun sign j l z => by rw [read q (fun D => (D.determination sign j).logarithm l z)]; rfl)
  have params : B.InAngularRooms := by
    refine ⟨⟨w, S.controls.epsilon⟩, paidWeight, fun q => ⟨?_, read q (fun D => D.sideWeight), ?_, ?_, ?_⟩⟩
    · intro j
      exact (read q (fun D => D.epsilon j)).trans (S.controls.epsilon_fixed (q + N) j)
    · intro sign j u past
      rw [read q (fun D => (D.room sign j).start)] at past
      have widths := (chosen q).choose_spec.1 sign j u (((rooms q).start sign j) ▸ past)
      rw [read q (fun D => (D.room sign j).upper u), read q (fun D => (D.room sign j).side u),
        read q (fun D => (D.room sign j).sideWidth u), read q (fun D => D.constant),
        read q (fun D => D.bufferPower), (tests q).1]
      refine ⟨widths.1.le, ?_⟩
      change ((rooms q).room sign j).sideWidth u ≤ 2 / (c * (A.test q).path.rate j u *
        (1 + (A.test q).path.referenceLog j u) ^ power)
      rw [widths.2]
      apply div_le_div_of_nonneg_right (by norm_num)
      have before : ((S.family.test (q + N)).geometry.room sign j).start < u :=
        ((S.family.test (q + N)).geometry.common_start sign j).trans_lt
          ((cutInside q).trans ((rooms q).start sign j ▸ past))
      have rpos := (S.family.test (q + N)).geometry.rates_positive sign j u before
      have lpos := (S.family.test (q + N)).geometry.reference_positive sign j j u before
      change 0 ≤ c * (S.family.test (q + N)).path.rate j u *
        (1 + (S.family.test (q + N)).path.referenceLog j u) ^ power
      positivity
    · rw [read q (fun D => D.sidePower), read q (fun D => D.bufferPower)]
      change (S.family.test (q + N)).geometry.sidePower + 2 ≤ (power : ℝ)
      have h : (6 : ℝ) ≤ (power : ℝ) := by exact_mod_cast (le_max_right _ _).trans powerLarge
      linarith [(S.family.test (q + N)).geometry.sidePower_upper]
    · intro sign j first u past
      rw [read q (fun D => (D.room sign j).start)] at past
      rw [read q (fun D => (D.room sign j).lower u), (tests q).1]
      exact (chosen q).choose_spec.2 sign j first u ((rooms q).start sign j ▸ past)
  have preparedTaylor := ordinaryTaylor_on_fullRoomWeaken_same_order S.family fit taylor
  let taylorA : OrdinaryTaylorControl A R.taylorOrder := {
    constant := preparedTaylor.constant
    constant_positive := preparedTaylor.constant_positive
    smallJets := preparedTaylor.smallJets
    real_jet_bound := fun q => preparedTaylor.real_jet_bound (q + N)
    positive_jet_small := fun L q => preparedTaylor.positive_jet_small L (q + N)
    comparison := fun q => preparedTaylor.comparison (q + N) }
  have ordinaryB : RateGapOrdinaryGrowth B := by
    obtain ⟨H, numerical, K, bound⟩ := ordinary
    refine ⟨H, numerical, K, fun q sign j z hz past ready => ?_⟩
    have scale : ((B.test q).geometry.determination sign j).scale j z =
        ((S.family.test (q + N)).geometry.determination sign j).scale j z :=
      read q (fun D => (D.determination sign j).scale j z)
    rw [← (same q).2.2.2.2.2, scale, (tests q).1]
    have oldPast : (S.family.test (q + N)).workingAnchor - W.backstep ≤ z.re := by
      rw [anchor q] at past
      exact (sub_le_sub_left fit.2.2.2.2.2.2.2.2.2.2.1 _).trans past
    exact bound (q + N) sign j z (subroom q sign j hz) oldPast
      (RateThreshold.ready_congr (same q).2.1.symm (same q).2.2.2.2.1.symm ready)
  have ordinaryDomain (q : ℕ) :
      (B.test q).ordinary.domain = (S.family.test (q + N)).ordinary.domain := by
    rw [(tests q).2.1]
    rfl
  refine ⟨N, B, E, params, newTaylor R.taylorOrder taylorA, ordinaryB,
    fun q => read q (fun D => D.sidePower), threshold, fun q => ?_⟩
  refine ⟨same q, anchor q, ?_, rfl, read q (fun D => D.epsilon), ordinaryDomain q, subroom q, fun sign j u past => ?_⟩
  · rw [(S.family.test (q + N)).geometry_backstep, (B.test q).geometry_backstep, anchor q]
    exact sub_le_sub_left fit.2.2.2.2.2.2.2.2.2.2.1 _
  · rw [read q (fun D => (D.room sign j).good u)]
    rw [read q (fun D => D.commonStart), cut q] at past
    exact (rooms q).good sign j u past

#print axioms selectedFamily_onRaisedSideRooms

end Hilbert16.CleanRoom.JointGrowth
