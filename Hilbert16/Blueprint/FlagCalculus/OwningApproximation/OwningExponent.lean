import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Retest.PrefixSupport

/-!
# `owningExponent`

One declaration of `Hilbert16.Blueprint.FlagCalculus.OwningApproximation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

def owningExponent (a : ℝ) : Retest.FlagExponent 1 := toLex (a, PUnit.unit)
