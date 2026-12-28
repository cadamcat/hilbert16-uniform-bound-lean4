import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.RawTaylorCoefficientTails.RawTaylorCoefficientTail
import Hilbert16.Blueprint.FlagCalculus.RawTaylorSupport
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets

/-!
# `RawTaylorTailFactory`

One declaration of `Hilbert16.Blueprint.FlagCalculus.RawTaylorCoefficientTails`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- A finite raw Taylor operation acts on actual old tails, not on a
surrogate central holomorphic packet. Its valid prefix precedes all
finite numerical requests.
Source: 04-calculus.tex:245–402,1068–1105. -/
structure RawTaylorTailFactory (S : RealSquarePacketSystem P) where
  construct : ∀ (start : Fin (m + 1))
    (V : LaterTailAtlas Tag F (n + q) (Fin.append b root) start),
    LaterTailData S.context V → ∀ (band : Fin m) (oldPrefix : Space band.val),
      IsLaterTailLabel start ⟨band.castSucc, oldPrefix⟩ → ∀ a : ℝ,
        Nonempty (RawTaylorCoefficientTail S V band oldPrefix a)
