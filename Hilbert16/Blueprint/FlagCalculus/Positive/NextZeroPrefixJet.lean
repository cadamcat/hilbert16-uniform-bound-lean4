import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `nextZeroPrefixJet`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Positive`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- At the last band the next zero-prefix value is the ordinary zero
coefficient, so no fictitious band or free input is introduced. -/
def nextZeroPrefixJet {T : PacketTest F n b R} (E : PacketEvaluation C T)
    (limit : ComplexSpace n → ℂ) (sign : Bool) (j : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  if h : j.val + 1 < m then
    (E.raw sign ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩).jet word z
  else complexIndependentJet word (ordinaryCoefficientExtension limit) (T.input z)
