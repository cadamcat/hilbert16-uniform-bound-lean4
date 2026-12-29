import Hilbert16.Blueprint.Controls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetainedStore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
/-! # Preserving a formula on the scheduled storage cut -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.FlagSequences Hilbert16.LocalElimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

private theorem map_new_base_slot {d n₁ m₁ k₁ d' n' m' k' : ℕ}
    (f : PacketFormula d n₁ m₁ k₁) (base : Fin d → Fin d') (ord : Fin n₁ → Fin n')
    (free : Fin k₁ → Fin k') (scales : Space m₁ → Space m') :
    (f.map base ord free scales).map Fin.castSucc id id id =
      f.map (Fin.castSucc ∘ base) ord free scales := by
  induction f <;> simp only [PacketFormula.map, id_eq, Function.comp_apply, *]

/-- The retained operand is the same formula on the product selected
by a subsequent store. All its ambient derivatives are therefore read
on that same product.
Source: `04-calculus.tex:197–241,1121–1133`; `05-elimination.tex:264–281`. -/
theorem ScheduledPreparedRetention.afterStore_formula_value
    (D I : ScheduledPreparedEndpoint source) (retain : ScheduledPreparedRetention D I)
    {g : PacketFormula (I.d + 1) I.n I.m I.k} (valid : Stage.wellFormed I.slots I.anchors g)
    (store : ScheduledPreparedState.Reading I.slots I.anchors (value I.slots g))
    (positive : (store.next.fields store.slot).Positive)
    (f : PacketFormula (D.d + 1) D.n D.m D.k) :
    let out := ScheduledPreparedRetention.afterStore I.chain retain valid store positive
    EqOn (value store.stored (out.raise f)) (value I.slots (retain.raise f))
      (store.stored 0).core.realDomain := by
  intro out
  have same : out.raise f = (retain.raise f).map Fin.castSucc id id id :=
    (map_new_base_slot f retain.slot retain.ordinary retain.free (extendScaleCoefficient retain.node)).symm
  rw [same]
  exact store.replayed_formula_value (retain.raise f)

end Hilbert16.CleanRoom.Route
