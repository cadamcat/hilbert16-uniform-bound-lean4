import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FrameMembers
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Members on trials with earlier starts

The strip tests of trials with earlier starts differ from the original ones only in the declared start, which bounds
the forward domain. A member built on the trials with earlier starts whose rooms begin after the original start is a
member on the original trials: its test keeps its path, geometry and values and takes the original declared start.
Source: `04-calculus.tex:46–77,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The same ordinary test with another declared start. -/
def _root_.Hilbert16.Blueprint.OrdinaryTest.withDeclaredStart {N : ℕ} (O : OrdinaryTest n b N) (s : ℝ)
    (forward : ∀ z : ℂ, s < z.re → |z.im| < O.halfWidth → z ∈ O.domain) : OrdinaryTest n b N :=
  { O with start := s, forward_domain := forward }

/-- Restarting a restarted test at the start of the original test gives the original test. -/
theorem _root_.Hilbert16.Blueprint.OrdinaryTest.withDeclaredStart_eq_of {N : ℕ} {O O' : OrdinaryTest n b N} {s' : ℝ}
    {forward' : ∀ z : ℂ, s' < z.re → |z.im| < O'.halfWidth → z ∈ O'.domain} (h : O = O'.withDeclaredStart s' forward')
    (forward : ∀ z : ℂ, O'.start < z.re → |z.im| < O.halfWidth → z ∈ O.domain) : O.withDeclaredStart O'.start forward = O' := by
  subst h
  rfl

/-- The strip tests with other starts are the restarted strip tests. -/
theorem StripTests.withStart_test {ι : Type} (O : StripTests n b ι) (start : ι → ℝ) (N : ℕ) (i : ι) :
    ∃ forward, (O.withStart start).test N i = (O.test N i).withDeclaredStart (start i) forward :=
  ⟨_, rfl⟩

/-- A test with its ordinary test restarted no later than its cut. -/
def _root_.Hilbert16.Blueprint.PacketTest.withDeclaredStart {R : PacketRequest m n k b} (T : PacketTest F n b R) (s : ℝ)
    (forward : ∀ z : ℂ, s < z.re → |z.im| < T.ordinary.halfWidth → z ∈ T.ordinary.domain)
    (early : s ≤ T.workingAnchor - R.backstep) : PacketTest F n b R :=
  { T with
    ordinary := T.ordinary.withDeclaredStart s forward
    full_ordinary_range := T.full_ordinary_range
    backstep_room := early }

/-- The flag evaluations of a test are those of the restarted test. -/
def _root_.Hilbert16.Blueprint.PacketFlagEvaluation.withDeclaredStart {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketFlagEvaluation C T) (s : ℝ)
    (forward : ∀ z : ℂ, s < z.re → |z.im| < T.ordinary.halfWidth → z ∈ T.ordinary.domain)
    (early : s ≤ T.workingAnchor - R.backstep) : PacketFlagEvaluation C (T.withDeclaredStart s forward early) where
  lift := E.lift
  root_lifts := E.root_lifts
  background := E.background
  logarithm := E.logarithm
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  cutoffDomain := E.cutoffDomain
  cutoff := E.cutoff

/-- A member on the trials with earlier starts whose rooms begin after the original start is a member on the original
trials. Source: `04-calculus.tex:46–77,795–855`. -/
def FrameMember.ofEarlier {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
    {W : PacketRequest m n k b} {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} {Y : FrameTrials C near order A}
    {start : ι → ℝ} {early : ∀ i, start i ≤ Y.start i} {after : ∀ i, (A.test i).workingAnchor - R₁.backstep ≤ start i}
    {slow : Y.tests.SlowAfter start}
    {real : ∀ i (t : ℝ), start i < t → freePathInput (A.test i).path (Y.tests.reference i) t ∈ C.realDomain}
    {i : ι} {weight constant bound : ℝ} {polylog : ℕ} {error : VanishingModulus}
    (M : FrameMember C mark power W (Y.earlier start early after slow real) i weight constant bound polylog error)
    (late : Y.start i ≤ M.test.geometry.commonStart) :
    FrameMember C mark power W Y i weight constant bound polylog error :=
  have forward : ∀ z : ℂ, (Y.tests.test W.jetOrder i).start < z.re → |z.im| < M.test.ordinary.halfWidth →
      z ∈ M.test.ordinary.domain := by
    rw [M.ordinary]
    exact (Y.tests.test W.jetOrder i).forward_domain
  have early' : (Y.tests.test W.jetOrder i).start ≤ M.test.workingAnchor - W.backstep := by
    rw [Y.tests.test_start, ← M.test.geometry_backstep]
    exact (Y.tests_started i).trans late
  { test := M.test.withDeclaredStart _ forward early'
    evaluation := M.evaluation.withDeclaredStart _ forward early'
    background := M.background
    ordinary := by
      obtain ⟨forward', same⟩ := StripTests.withStart_test Y.tests start W.jetOrder i
      exact OrdinaryTest.withDeclaredStart_eq_of (M.ordinary.trans same) forward
    free_log := M.free_log
    anchor := M.anchor
    rules := M.rules
    marks := M.marks
    real := M.real
    started := late
    before := M.before
    values := M.values
    usable := M.usable
    clear := M.clear
    constant_le := M.constant_le
    power_le := M.power_le
    buffer_le := M.buffer_le
    error_le := M.error_le
    side_power := M.side_power
    epsilon_eq := M.epsilon_eq
    angular := M.angular
    thin := M.thin
    controls := M.controls
    references := M.references
    lift := M.lift
    real_lift := M.real_lift }

theorem FrameMember.ofEarlier_test {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {power : ℝ} {W : PacketRequest m n k b} {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} {Y : FrameTrials C near order A}
    {start : ι → ℝ} {early : ∀ i, start i ≤ Y.start i} {after : ∀ i, (A.test i).workingAnchor - R₁.backstep ≤ start i}
    {slow : Y.tests.SlowAfter start}
    {real : ∀ i (t : ℝ), start i < t → freePathInput (A.test i).path (Y.tests.reference i) t ∈ C.realDomain}
    {i : ι} {weight constant bound : ℝ} {polylog : ℕ} {error : VanishingModulus}
    (M : FrameMember C mark power W (Y.earlier start early after slow real) i weight constant bound polylog error)
    (late : Y.start i ≤ M.test.geometry.commonStart) :
    (M.ofEarlier late).test.geometry.commonStart = M.test.geometry.commonStart ∧
      (M.ofEarlier late).test.path = M.test.path :=
  ⟨rfl, rfl⟩

#print axioms Hilbert16.Blueprint.OrdinaryTest.withDeclaredStart_eq_of
#print axioms FrameMember.ofEarlier
#print axioms FrameMember.ofEarlier_test

end Hilbert16.CleanRoom
