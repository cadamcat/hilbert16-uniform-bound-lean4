import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.TaylorSliceSelHit
/-! # Chosen families which hold the original free inputs

The frozen family of the comparisons always holds the original free inputs of
the base: the source fixes them and moves the added free scales. The original
free inputs alone and the whole family both qualify.
Source: `05-elimination.tex:84–98,495–506`. -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- A chosen family of the free inputs of a chart which holds its original
free inputs. -/
class Endpoint.CoversRoot (X : Endpoint source) {kF : ℕ} (fr : Fin kF → Fin X.k) : Prop where
  covers : ∀ j, ∃ l, fr l = X.oldFree j

instance Endpoint.coversRoot_oldFree (X : Endpoint source) : X.CoversRoot X.oldFree :=
  ⟨fun j => ⟨j, rfl⟩⟩

instance Endpoint.coversRoot_id (X : Endpoint source) : X.CoversRoot id :=
  ⟨fun j => ⟨X.oldFree j, rfl⟩⟩

end Hilbert16.CleanRoom
