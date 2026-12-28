import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.MatchingCount.MatchingCount
import Hilbert16.Preparation.Isolation
import Hilbert16.Preparation.Statements
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum

/-!
# `matching_count`

One declaration of `Hilbert16.Blueprint.Interfaces`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

/-- Counting a finite matching atlas from its component bounds and exceptional
orbit bound. Source: 11-counting.tex:1000–1015. -/
theorem matching_count {d : ℕ} (A : MatchingAtlas d)
    (hcomponents : ∀ i, (A.system i).UniformComponentBound) :
    HyperbolicSquareBound d := by apply (config := {allowSynthFailures := true}) @_root_.Hilbert16.Blueprint.Packages.matching_count_proof <;> assumption
