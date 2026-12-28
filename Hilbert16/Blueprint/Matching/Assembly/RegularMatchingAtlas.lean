import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Elimination.AbsoluteClosure
import Hilbert16.Blueprint.Matching.WordData.ComponentSeparation
import Hilbert16.Blueprint.Matching.WordData.OpenWordAtlas
import Hilbert16.Blueprint.Matching.WordData.TargetRegular
import Hilbert16.Blueprint.Matching.WordData.WordMatchingSystem
import Hilbert16.Blueprint.Systems
import Hilbert16.MatchingSystems.Atlas

/-!
# `regular_matching_atlas`

One declaration of `Hilbert16.Blueprint.Matching.Assembly`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

/-- Select the finitely many maximal minors, retain their determinant margins
and original equations, and choose target representatives. Generated absolute
zeros pass to these charts. Component separation supplies the orbit injection.
Source: 11-counting.tex:475–538,611–702. -/
theorem regular_matching_atlas {d : ℕ} (A : OpenWordAtlas d)
    (hregular : A.TargetRegular) (hcomponents : A.ComponentSeparation)
    (hzero : ∀ j, (A.word j).system.AbsoluteZeroClosure) :
    ∃ B : MatchingAtlas d, B.AbsoluteZero := by apply (config := {allowSynthFailures := true}) @_root_.Hilbert16.Blueprint.Packages.regular_matching_atlas_proof <;> assumption
