import Hilbert16.CleanRoom.Calculus.ChronologyDatumSwap
/-! # Retaining the retest comparisons after replacement of installed data -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  (datum : PacketData P.core) (paths : PacketPathSupply P.core datum)

@[simp] theorem Endpoint.input_replaceRootDatum (E : Endpoint origin) :
    (E.replaceRootDatum datum paths).input = E.input :=
  (E.history.chain.replaceRootDatum_observations datum paths).1

@[simp] theorem Endpoint.index_replaceRootDatum (E : Endpoint origin) :
    (E.replaceRootDatum datum paths).index = E.index :=
  congrArg Prod.snd (E.history.chain.replaceRootDatum_observations datum paths).2.1

@[simp] theorem Endpoint.oldNode_replaceRootDatum (E : Endpoint origin) :
    (E.replaceRootDatum datum paths).oldNode = E.oldNode :=
  congrArg Prod.fst (E.history.chain.replaceRootDatum_observations datum paths).2.1

@[simp] theorem Endpoint.path_replaceRootDatum (E : Endpoint origin) :
    (E.replaceRootDatum datum paths).path = E.path.map (Position.replaceRootDatum datum paths) :=
  E.history.chain.path_replaceRootDatum datum paths

namespace Retention

variable {E D : Endpoint origin}

end Retention

end Hilbert16.CleanRoom
