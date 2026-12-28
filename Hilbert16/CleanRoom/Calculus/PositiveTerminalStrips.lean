import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.PositiveBoundedWindow
import Hilbert16.CleanRoom.Calculus.PositiveInsideWindow
import Hilbert16.CleanRoom.Calculus.PositiveTerminalShift
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.Separation.SuccessorFamilies
/-! # Ordinary strip control for the terminal placement arguments -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Topology Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
  {R : PacketRequest m n k b} {T : ControlledTerminalFamily V p ell a last}

inductive TerminalStripMode
  | slow
  | bounded

/-- The bounded angular read uses one lead, including for estimates at a prescribed accuracy. -/
def TerminalStripMode.fixedLead : TerminalStripMode → Bool
  | .slow => false
  | .bounded => true

/-- The selected point supply for the ordinary strip control in use. -/
def TerminalStripMode.through (mode : TerminalStripMode) (D : PacketData C)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  match mode with
  | .slow => CertifiedThrough D mark
  | .bounded => CertifiedBoundedThrough D mark

/-- Controlled inputs for the selected point supply. -/
def TerminalStripMode.familyWithin (mode : TerminalStripMode) {ι : Type} (A : ControlledPacketTests F b R ι) : Prop :=
  match mode with
  | .slow => ∃ K : FamilyControls m, A.WithinControls K
  | .bounded => ∃ K : FamilyControls m, A.WithinWindowControls K

/-- The slow construction identifies the tuning and working anchors.
A bounded strip is used at its working cut without a comparison to its tuning anchor. -/
def TerminalStripMode.anchors (mode : TerminalStripMode) (A : ControlledPacketTests F b R ℕ) : Prop :=
  match mode with
  | .slow => ∀ q, (A.test q).path.anchor = (A.test q).workingAnchor
  | .bounded => True

/-- The left edge at which the selected ordinary strip is available. -/
def TerminalStripMode.stripStart (mode : TerminalStripMode) (test : PacketTest F n b R) : ℝ :=
  match mode with
  | .slow => test.workingAnchor
  | .bounded => test.workingAnchor - R.backstep

def TerminalStripMode.tests (mode : TerminalStripMode) (test : ℕ → PacketTest F n b R) : Prop :=
  match mode with
  | .slow => SlowTests test
  | .bounded => BoundedTestStrips test

def TerminalStripMode.certified (mode : TerminalStripMode) (S : ControlledHistoryFamily D R) : Prop :=
  match mode with
  | .slow => S.SlowStrips
  | .bounded => BoundedTestStrips S.family.test

def TerminalStripMode.carried (mode : TerminalStripMode) (T : ControlledTerminalFamily V p ell a last) : Prop :=
  match mode with
  | .slow => SlowCarried T
  | .bounded => BoundedWindowCarried T

theorem TerminalStripMode.tests_of_certified {mode : TerminalStripMode} {S : ControlledHistoryFamily D R}
    (h : mode.certified S) : mode.tests S.family.test := by
  cases mode
  · exact SlowTests.of_slowStrips h
  · exact h

theorem TerminalStripMode.carried_reindex {mode : TerminalStripMode} (h : mode.carried T)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) : mode.carried (ControlledTerminalFamily.reindex T σ hσ) := by
  cases mode
  · exact SlowCarried.reindex h hσ
  · exact BoundedWindowCarried.reindex h hσ

/-- A terminal family uses the selected strip when its left backstep still lies in that strip. -/
theorem TerminalStripMode.carried_of_same {mode : TerminalStripMode} {test : ℕ → PacketTest F n b R}
    (strip : mode.tests test) (N : ℕ) (same : ∀ q, SamePacketPath (test (q + N)) (T.isolated q).next.test)
    (behind : ∀ q, mode.stripStart (test (q + N)) + T.backstep ≤ T.anchor q) :
    mode.carried T := by
  cases mode
  · exact ⟨R, fun q => test (q + N), SlowTests.comp strip (tendsto_add_atTop_nat N), same, behind⟩
  · obtain ⟨width, M, width_pos, M_nonneg, atStrip⟩ := strip
    refine ⟨R, fun q => test (q + N), ⟨width, M, width_pos, M_nonneg, fun q => atStrip (q + N)⟩, same, ?_⟩
    intro q
    have past := behind q
    change (test (q + N)).workingAnchor - R.backstep + T.backstep ≤ T.anchor q at past
    linarith

/-- Both strip controls give a local ordinary window and the two terminal limits on a subsequence
of the given columns. Source: `03-separation.tex:1168–1209,1335–1392`. -/
theorem TerminalStripMode.exists_localWindow {mode : TerminalStripMode} (h : mode.carried T) :
    ∃ (σ : ℕ → ℕ) (hσ : StrictMono σ) (t : Space n),
      TerminalLocalOrdinaryWindow (ControlledTerminalFamily.reindex T σ hσ.tendsto_atTop) t ∧
      TerminalWindowLimits (ControlledTerminalFamily.reindex T σ hσ.tendsto_atTop) t := by
  cases mode
  · obtain ⟨σ, hσ, t, window, limits⟩ := SlowCarried.exists_window h
    exact ⟨σ, hσ, t, ⟨window.target_room, fun ε ε_pos =>
      ⟨1, one_pos, le_rfl, window.slow_window 1 ε one_pos ε_pos⟩⟩, limits⟩
  · exact BoundedWindowCarried.exists_localWindow h

#print axioms TerminalStripMode.carried_of_same
#print axioms TerminalStripMode.exists_localWindow

end Hilbert16.CleanRoom
