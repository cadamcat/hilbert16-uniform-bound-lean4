import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EnteringRawPayments
import Hilbert16.CleanRoom.Calculus.EnteringWindowReply
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.OwningSymbols.ColumnPoints
/-! # The common price of old column reads

One old joint reply supplies every occurrence at a matched column.
The size bound is enlarged to one constant for the tuple. The
existing defect bound of each marked representative is retained.
Source: `03-separation.tex:149–205`;
`04-calculus.tex:101–127,223–241,1077–1086`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.OwningSymbols

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : ListRequest m n k v b} {ι : Type}
  {A : ControlledPacketTests F b R.controls ι} {L : Fin v → FrameAtom C}
  {i : ι} {u : ℝ} {sign : Bool} {j : Fin m} {z : ℂ} {mark : Tag} {x : ComplexSpace (n + k)}
  {d : ℕ} {mass size : ℝ}

/-- The bounds of the joint old reply replace the ordinary-jet
bounds of all its main and background occurrences at the same
marked point. -/
theorem joint_column_raw_payments (J : OwnEstimates R A L)
    (safe : ∀ e, SafeColumn (J.evaluation e i) (J.bounds e).threshold (J.bounds e).constant u)
    (words : ∀ (e : Fin v) w, w.length ≤ d → w ∈ (R.member e).derivatives)
    (below : z ∈ ((A.test i).geometry.room sign j).belowSide)
    (ready : ∀ e, (A.test i).InWindow (J.bounds e).threshold z.re)
    (point : ColumnPoint (A.test i) u sign j z)
    (tag : ∀ e, (J.evaluation e i).lift sign j = mark) (input : (A.test i).input z = x) :
    let K := ∑ e, |(J.bounds e).constant|
    let M := Real.exp (K * (((A.test i).geometry.determination sign j).scale j z).re)
    (∀ e (α : Space j.val), (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ (R.member e).labels →
      LiftedBound ((L e).core.raw sign ⟨j.castSucc, α⟩) mark x d size mass →
        LiftedBound ((L e).core.raw sign ⟨j.castSucc, α⟩) mark x d M mass) ∧
    ∀ e l (α : Space j.val), bandUse l sign j α ∈ (R.member e).domainUses →
      LiftedBound (((L e).core.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩) mark x d size mass →
        LiftedBound (((L e).core.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩) mark x d M mass := by
  intro K M
  have large (e : Fin v) :
      Real.exp ((J.bounds e).constant * (((A.test i).geometry.determination sign j).scale j z).re) ≤ M := by
    apply Real.exp_le_exp.mpr
    have le : (J.bounds e).constant ≤ K := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun e => |(J.bounds e).constant|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e))
    exact mul_le_mul_of_nonneg_right le ((A.test i).geometry.scale_re_positive le_rfl below.1).le
  have each (e : Fin v) := column_raw_payments (size := size) (mass := mass) (J.bounds e).toUniformPacketBounds (safe e)
    (words e) below (ready e) point (tag e) input
  exact ⟨fun e α asked prior => ((each e).1 α asked prior).mono le_rfl (large e) le_rfl,
    fun e l α asked prior => ((each e).2 l α asked prior).mono le_rfl (large e) le_rfl⟩

#print axioms joint_column_raw_payments

end Hilbert16.CleanRoom.Series
