import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.CleanRoom.Calculus.FrameMembers
import Hilbert16.CleanRoom.Calculus.RoomTrials
/-! # Members on trials with earlier starts

The strip tests of trials with earlier starts differ from the original ones only in the declared start, which bounds
the forward domain. A member built on the trials with earlier starts whose rooms begin after the original start is a
member on the original trials: its test keeps its path, geometry and values and takes the original declared start.
Source: `04-calculus.tex:46–77,795–855`. -/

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

end Hilbert16.CleanRoom
