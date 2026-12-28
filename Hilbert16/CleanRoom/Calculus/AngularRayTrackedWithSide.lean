import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRayReceipt
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.RayAgreement
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.RequestRooms.AngularRooms
/-! # Tracking given bounded ordinary strips on the same free rays -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination RateFamilyPreparation
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {R W : PacketRequest m n k b} {ι κ : Type}
  {V : ServedChart C} {near : Set (ComplexSpace n)} {O : StripTests n b ι} {box : Set (ComplexSpace n)}

/-- The rooms of a chart along far real rays, carried to other path objects with the same free logarithms, anchors and marks,
and with the same backgrounds after the starts of the rooms. The carried tests are tracked.
Source: `02-flags.tex:288–364,581–697`; `03-separation.tex:78–112`; `04-calculus.tex:34–77,223–241,663–694,795–855`. -/
theorem _root_.Hilbert16.CleanRoom.RoomRays.exists_windowTrackedRays_withSide {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁}
    {A₁ : ControlledPacketTests F b₁ R₁ ι} {far : RateThreshold m} {gap : ℝ} (Y : RoomRays V.chart V.mark V.power W A₁ O far gap)
    (compact : IsCompact box) (inside : box ⊆ near) (range : ∀ i, MapsTo (O.value i) (interpolationStrip O.width) box)
    (slow : O.SlowAbout (fun i => (A₁.test i).path.anchor) (fun i => (A₁.test i).workingAnchor - R₁.backstep)) (point : κ → RealPoint V.chart A₁ O far gap)
    (Q : κ → FreePath F)
    (agrees : ∀ a, AgreesAfter (Y.actual.test (point a)).path (Q a) (Y.actual.test (point a)).geometry.commonStart)
    (start : ∀ a, (Q a).start ≤ (Y.actual.test (point a)).geometry.commonStart) (whole : ∀ a, (Q a).domain = univ) :
    ∃ (B : ControlledPacketTests F b W κ) (E : ∀ a, PacketFlagEvaluation C (B.test a)),
      WindowTrackedPathRays V near B (O.reindex fun a => (point a).member) box ∧ B.InAngularRooms ∧
        Nonempty (OrdinaryTaylorControl B W.taylorOrder) ∧ CommonFar B B.threshold ∧
        ∀ a, (B.test a).path = Q a ∧
          (B.test a).geometry.commonStart = (Y.actual.test (point a)).geometry.commonStart ∧
          (B.test a).geometry.epsilon = W.maximumJoinEpsilon ∧ (B.test a).geometry.sidePower = V.power ∧
          (E a).lift = (Y.seed (point a)).lift ∧
          (B.test a).geometry.sideWeight = (Y.actual.test (point a)).geometry.sideWeight := by
  let U := Y.actual.reindex point
  obtain ⟨B₀, tests, _⟩ := ControlledPacketTests.exists_onRays U Q agrees start whole
  obtain ⟨H, numerical, growth⟩ :=
    rateGapOrdinaryGrowth_of_first_vertical B₀ (firstVerticalComparison_of_derivativeTaylor B₀)
  let B := rateGapInput B₀ H numerical growth
  have test (a : κ) : B.test a = (U.test a).onRay (agrees a) (start a) (whole a) := tests a
  let E (a : κ) : PacketFlagEvaluation C (B.test a) := (test a).symm ▸
    Seed.onFrame V.background.symm V.logarithm.symm
      ((Y.seed (point a)).onRay (agrees a) (start a) (whole a)) ((Y.seed (point a)).lift true V.chart.firstBand)
  have lifts (a : κ) : (E a).lift = (Y.seed (point a)).lift := by
    have move : ∀ {T₁ T₂ : PacketTest F n b W} (same : T₁ = T₂) (e : PacketFlagEvaluation C T₁),
        (same ▸ e : PacketFlagEvaluation C T₂).lift = e.lift := by
      rintro _ _ rfl _
      rfl
    exact move (test a).symm _
  have cuts (a : κ) : (B.test a).workingAnchor - W.backstep = (U.test a).geometry.commonStart := by
    rw [test a]
    exact (U.test a).geometry_backstep.symm
  refine ⟨B, E, ?_, ?_, ?_, rateGapInput_rates B₀ numerical growth, fun a => ?_⟩
  · refine ⟨fun a => ?_, fun a t past => ?_, compact, inside, fun a => range _, ?_, fun a => ?_, fun a => ?_⟩
    · rw [test a]
      exact whole a
    · rw [cuts a] at past
      have old := Y.references (point a) t ((U.test a).geometry_backstep ▸ past)
      have source : packetRealSourcePath (B.test a) t = packetRealSourcePath (U.test a) t := by
        rw [test a]
        change Fin.append ((U.test a).ordinary.real_reference t) (fun l => (Complex.exp ((Q a).freeLog t l)).re) = _
        rw [(agrees a).free]
        rfl
      rw [source, test a]
      exact ⟨old.1, ((agrees a).background t past).trans old.2⟩
    · have eq : (fun a => (B.test a).path.anchor) = fun a => (A₁.test (point a).member).path.anchor := by
        funext a
        rw [test a]
        exact (agrees a).anchor.trans (Y.anchor (point a))
      rw [eq]
      refine (slow.reindex fun a => (point a).member).later fun a => ?_
      rw [cuts a]
      exact (point a).cut.trans (Y.started (point a))
    · rw [test a]
      exact Y.ordinary (point a)
    · rw [cuts a]
      exact (point a).started.trans (Y.started (point a))
  · obtain ⟨p, large, rooms⟩ := Y.angular
    refine ⟨p, large, fun a => ?_⟩
    obtain ⟨eps, side, upper, buffer, first⟩ := rooms (point a)
    rw [test a]
    have past {sign : Bool} {j : Fin m} {u : ℝ} (late : ((U.test a).geometry.room sign j).start < u) :
        (U.test a).geometry.commonStart < u := ((U.test a).geometry.common_start sign j).ge.trans_lt late
    refine ⟨eps, side, fun sign j u late => ?_, buffer, fun sign j root u late => ?_⟩
    · have h := upper sign j u late
      change _ ∧ _ ≤ 2 / (_ * (Q a).rate j u * (1 + (Q a).referenceLog j u) ^ _)
      rw [(agrees a).rate j (past late), (agrees a).logs j u (past late)]
      exact h
    · have h := first sign j root u late
      change -(1 / (Q a).rate j u) ≤ _
      rw [(agrees a).rate j (past late)]
      exact h
  · obtain ⟨H⟩ := Y.taylor
    refine ⟨⟨H.constant, H.constant_positive, H.smallJets, ?_, ?_, ?_⟩⟩
    · intro a j r low u hu late
      rw [test a] at hu late ⊢
      exact H.real_jet_bound (point a) j r low u hu late
    · intro L a j r positive low u hu late close
      rw [test a] at hu late close ⊢
      exact H.positive_jet_small L (point a) j r positive low u hu late
        (by rw [← (agrees a).anchor]; exact close)
    · intro a sign j l u v hz late
      rw [test a] at hz late ⊢
      exact H.comparison (point a) sign j l u v hz late
  · refine ⟨by rw [test a]; rfl, by rw [test a]; rfl, ?_, ?_, lifts a, ?_⟩
    · rw [test a]
      exact Y.joins (point a)
    · rw [test a]
      exact Y.side_power (point a)
    · rw [test a]
      rfl

/-- The carried tests over explicit path objects.
Source: `02-flags.tex:288–364,581–697`; `03-separation.tex:78–112`; `04-calculus.tex:34–77,223–241,663–694,795–855`. -/
theorem _root_.Hilbert16.CleanRoom.RoomRays.exists_windowTracked_withSide {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁}
    {A₁ : ControlledPacketTests F b₁ R₁ ι} {far : RateThreshold m} {gap : ℝ} (Y : RoomRays V.chart V.mark V.power W A₁ O far gap)
    (compact : IsCompact box) (inside : box ⊆ near) (range : ∀ i, MapsTo (O.value i) (interpolationStrip O.width) box)
    (slow : O.SlowAbout (fun i => (A₁.test i).path.anchor) (fun i => (A₁.test i).workingAnchor - R₁.backstep)) (point : κ → RealPoint V.chart A₁ O far gap)
    (Q : κ → FreePath F)
    (agrees : ∀ a, AgreesAfter (Y.actual.test (point a)).path (Q a) (Y.actual.test (point a)).geometry.commonStart)
    (start : ∀ a, (Q a).start ≤ (Y.actual.test (point a)).geometry.commonStart) (whole : ∀ a, (Q a).domain = univ)
    (explicit : ∀ a, ExplicitPath (Q a) (Y.actual.test (point a)).geometry.commonStart) :
    ∃ (B : ControlledPacketTests F b W κ) (E : ∀ a, PacketFlagEvaluation C (B.test a)),
      WindowTrackedPath V near B (O.reindex fun a => (point a).member) box ∧ B.InAngularRooms ∧
        Nonempty (OrdinaryTaylorControl B W.taylorOrder) ∧ CommonFar B B.threshold ∧
        ∀ a, (B.test a).path = Q a ∧
          (B.test a).geometry.commonStart = (Y.actual.test (point a)).geometry.commonStart ∧
          (B.test a).geometry.epsilon = W.maximumJoinEpsilon ∧ (B.test a).geometry.sidePower = V.power ∧
          (E a).lift = (Y.seed (point a)).lift ∧
          (B.test a).geometry.sideWeight = (Y.actual.test (point a)).geometry.sideWeight := by
  obtain ⟨B, E, rays, angular, taylor, common, data⟩ := Y.exists_windowTrackedRays_withSide compact inside range slow point Q agrees start
    whole
  refine ⟨B, E, { rays with explicit := fun a => ?_ }, angular, taylor, common, data⟩
  rw [← (B.test a).geometry_backstep, (data a).2.1, (data a).1]
  exact explicit a

#print axioms Hilbert16.CleanRoom.RoomRays.exists_windowTracked_withSide

end Hilbert16.CleanRoom.JointGrowth
