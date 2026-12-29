import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedList
import Hilbert16.CleanRoom.Calculus.ScheduledNonnegativeChildren
import Hilbert16.CleanRoom.Calculus.ScheduledScalarGaps
/-! # The common geometry at the actual positive occurrences

Only nonterminal negative children need the extra marked reading.
The same scalar gap estimates supply the equations of a regular
square and the operands of an analytic expression, including repeated
uses of one occurrence.
Source: `04-calculus.tex:197–241,494–537,623–652,795–869,927–939`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open JointGrowth JointGrowth.LaterWordsDraft JointGrowth.ReserveDraft Series Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C}
  {order : ℕ} {near : ℕ → Set (ComplexSpace n)} {Y : Fin v → FrameAtom C}

def ChildReading (V : ServedChart C) (K : PacketCore Tag F n b) : Prop :=
  ∃ (D : PacketData K) (_ : RoomComplexPathSupply K D) (r : ℝ),
    0 < r ∧ DatumReceipts D ∧ CarriedOn D V.chart V.power ∧ CommonChildSelections D V.mark r

def ScalarGeometry (V : ServedChart C) (K : PacketCore Tag F n b) : Prop :=
  CommonGapSelections K V ∧ (¬ NonnegativeInnerChildren K.tree → ChildReading V K)

theorem ScheduledSourcedChart.readChildren (H : ScheduledSourcedChart V near order Y)
    (e : Fin v) (positive : (Y e).core.tree.array.IsPositive)
    (geometry : ScalarGeometry V (Y e).core) : ChildReading V (Y e).core := by
  by_cases clean : NonnegativeInnerChildren (Y e).core.tree
  · obtain ⟨r, low, carried, selected⟩ := H.fixedChildren e positive clean
    exact ⟨H.datum e, H.paths e, r, low, H.data e, carried, selected⟩
  exact geometry.2 clean

theorem ScheduledSourcedOn.childrenAt {X : Fin s → PacketCore Tag F n b}
    (stored : ScheduledSourcedOn V near order X)
    (geometry : ∀ i, (X i).tree.array.IsPositive → ScalarGeometry V (X i)) :
    ∀ i, (X i).tree.array.IsPositive → ChildReading V (X i) := by
  obtain ⟨_, _, index, same, ⟨H⟩⟩ := stored
  intro i positive
  have data := geometry i positive
  rw [← same i] at positive data ⊢
  exact H.readChildren (index i) positive data

theorem ScheduledSourcedChart.operandGeometry (H : ScheduledSourcedChart V near order Y)
    (pick : Fin s → Fin v) {T : PacketTuple C s} (eq : ∀ i, (Y (pick i)).core = T.core i)
    (positive : ∀ i, (T.core i).tree.array.IsPositive)
    (geometry : ∀ e, (Y e).core.tree.array.IsPositive → ScalarGeometry V (Y e).core) :
    (∀ i, CommonGapSelections (T.core i) V) ∧
    ∀ i, ∃ (D : PacketData (T.core i)) (r : ℝ), 0 < r ∧
      CarriedOn D V.chart V.power ∧ CommonChildSelections D V.mark r := by
  have pos (i) : (Y (pick i)).core.tree.array.IsPositive := by rw [eq]; exact positive i
  constructor
  · intro i
    rw [← eq i]
    exact (geometry _ (pos i)).1
  intro i
  rw [← eq i]
  obtain ⟨D, _, r, low, _, carried, selected⟩ := H.readChildren _ (pos i) (geometry _ (pos i))
  exact ⟨D, r, low, carried, selected⟩

end Hilbert16.CleanRoom.Route
