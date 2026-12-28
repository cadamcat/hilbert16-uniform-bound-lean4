import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.CoefficientFiber

/-!
# `PacketFunctionRestriction`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Analytic`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A cofinal restriction of the same actual function and coefficient tree.
It retains the primitive determination when taking a common free domain.
Source: 04-calculus.tex:34–42,623–650. -/
structure PacketFunctionRestriction (C D : PacketCore Tag F n b)
    extends PacketRestriction C D where
  atlas : D.toPacketAtlas = C.toPacketAtlas
  primitive_type : D.PrimitiveLift = C.PrimitiveLift
  primitive_lift : ∀ t, HEq (D.primitiveLift t) (C.primitiveLift t)
  cutoff_type : D.Cutoff = C.Cutoff
  cutoff_functions : HEq D.cutoff C.cutoff
