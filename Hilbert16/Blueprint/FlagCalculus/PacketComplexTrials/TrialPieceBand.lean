import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LocalTubeSheets
import Hilbert16.Blueprint.FlagCalculus.OldTrialConstruction
import Hilbert16.Blueprint.FlagCalculus.RealSubrooms
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagCalculus.TrialReference
import Hilbert16.Blueprint.FlagCalculus.TubeCoherence
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.TestedSheets

/-!
# `trialPieceBand`

One declaration of `Hilbert16.Blueprint.FlagCalculus.PacketComplexTrials`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

def trialPieceBand (band : Fin m) (a : Fin (band.val + 1)) : Fin m :=
  ⟨a.val, lt_of_lt_of_le a.isLt (Nat.succ_le_of_lt band.isLt)⟩
