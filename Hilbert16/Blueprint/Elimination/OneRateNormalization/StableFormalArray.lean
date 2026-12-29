import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableSlowPoint

/-!
# `StableFormalArray`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

abbrev StableFormalArray (S : StableSpec) := ℕ → ℕ → StableSlowPoint S → ℂ
