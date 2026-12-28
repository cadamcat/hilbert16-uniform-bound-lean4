import Hilbert16.Blueprint.Matching.WordData.OpenWordAtlas
import Hilbert16.Blueprint.Matching.WordData.TargetRegular
import Hilbert16.Blueprint.Terminal.Assembly
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.MatchingSystems.TargetRank

/-!
# `matching_target_rank`

One declaration of `Hilbert16.Blueprint.Matching.WordData`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

namespace Packages

/-- The cyclic transverse matrix is invertible when the return multiplier
differs from one; auxiliary graph equations contribute an invertible block.
Source: 11-counting.tex:447–503. -/
theorem matching_target_rank {d : ℕ} (A : OpenWordAtlas d) : A.TargetRegular := by apply @_root_.Hilbert16.Blueprint.Packages.matching_target_rank_proof <;> assumption
