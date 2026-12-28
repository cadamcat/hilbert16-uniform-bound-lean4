import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems

/-!
# `monomialPacketTupleEvalMap`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Symbols`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

namespace Packages

end Packages

/-- Factor evaluation maps for `monomialPacketTuple`: identity on `C` at slot `0`
and `M.evaluationMap` at slot `1`. -/
def monomialPacketTupleEvalMap (C : PacketCore Tag F n b) (D : PacketData C)
    (V : PacketPathSupply C D) {γ : Space m} (M : MonomialPacket C γ) :
    ∀ i, PreparedPacketEvaluationMap C ((monomialPacketTuple C D V M).core i) :=
  Fin.cases (PreparedPacketEvaluationMap.identity C) (fun _ => M.evaluationMap)
