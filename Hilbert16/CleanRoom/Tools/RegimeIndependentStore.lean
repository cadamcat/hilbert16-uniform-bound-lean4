import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RegimeIndependentCalculation
/-! # The same stored fields on a selected anchor regime -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Stage
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  (Y : Fin (d+1) → RealPacketField Tag F n b) (A B : PacketRegimeWitness (Y 0).core)
  (f : PacketFormula (d+1) n m k)
  (okA : (f.interpret Y A).isSome) (okB : (f.interpret Y B).isSome)

theorem interpreted_regime_irrel : (f.interpret Y A).get okA = (f.interpret Y B).get okB := by
  apply Option.some.inj
  exact (Option.some_get okA).trans ((PacketFormula.interpret_regime_irrel Y A B f).trans (Option.some_get okB).symm)

/-- The extra slot is literally the same field on either regime. -/
theorem stored_regime_irrel : stored Y A f okA = stored Y B f okB := by
  unfold stored
  rw [interpreted_regime_irrel Y A B f okA okB]

theorem canStore_regime_irrel : canStore Y A f okA ↔ canStore Y B f okB := by
  unfold canStore
  rw [stored_regime_irrel Y A B f okA okB,interpreted_regime_irrel Y A B f okA okB]

private theorem cut_congr {d : ℕ} {Y Z : Fin (d+1) → RealPacketField Tag F n b}
    {U V : Set (Space n)} {W X : Set (Space k)} (eq : Y=Z) (hU : U=V) (hW : W=X)
    (okY : cuttable Y U W) (okZ : cuttable Z V X) : cut Y U W okY = cut Z V X okZ := by
  subst Z; subst V; subst X; rfl

/-- The calculated room and the entire stored slot list are preserved
when only the anchor regime has changed. -/
theorem store_regime_irrel (canA : canStore Y A f okA) (canB : canStore Y B f okB) :
    store Y A f okA canA = store Y B f okB canB := by
  exact cut_congr (stored_regime_irrel Y A B f okA okB)
    (congrArg (fun R : RealPacketField Tag F n b => R.core.ordinaryDomain) (interpreted_regime_irrel Y A B f okA okB))
    (congrArg (fun R : RealPacketField Tag F n b => R.core.freeDomain) (interpreted_regime_irrel Y A B f okA okB)) _ _

#print axioms interpreted_regime_irrel
#print axioms stored_regime_irrel
#print axioms canStore_regime_irrel
#print axioms store_regime_irrel

end Hilbert16.CleanRoom.Stage
