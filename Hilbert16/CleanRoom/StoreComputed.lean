import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReuseSlot
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawGrowthReaders
/-! # A common product room for a new expression and all earlier slots -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core}

namespace StageHistory

variable (H : StageHistory source Y B)

/-- A calculation can shorten the free domain. Reindex the old
history first, then use the restriction property at the precise
tail which lies in the new room. No whole-domain inclusion in
the opposite direction is needed.
Source: `04-calculus.tex:223–241,623–652`, `05-elimination.tex:48–58`. -/
theorem canStore_of_computed
    (cuts : ∀ E : Endpoint source, E.history.Restrictions)
    (f : PacketFormula (d + 1) N M K) (ok : (H.packet f).isSome) :
    Stage.canStore Y B f ok :=
  JointGrowth.ordinary_store (H.packet_result f (Option.some_get ok).symm)

/-- After formula evaluation the common room and the ordinary
limit are consequences of restriction and the packet calculation.
Source: `04-calculus.tex:197–205,223–241,561–586`. -/
theorem formed_of_computed (cuts : ∀ E : Endpoint source, E.history.Restrictions)
    (f : PacketFormula (d + 1) N M K) (ok : (H.packet f).isSome) : H.Formed f :=
  ⟨ok,H.packet_result f (Option.some_get ok).symm,
    fun pos => ⟨H.canStore_of_computed cuts f ok, H.formula_limit f ok pos⟩⟩

#print axioms canStore_of_computed
#print axioms formed_of_computed

end StageHistory
end Hilbert16.CleanRoom
