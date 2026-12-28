import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.SafeSheetPayments
import Hilbert16.OwningSymbols.ColumnPoints
/-! # Old raw bounds in an active entering window

The old safe column replaces just the bound on the ordinary jets of
each raw germ. The earlier evaluation continues to pay its defect.
Source: `03-separation.tex:149–205`;
`04-calculus.tex:101–127,1077–1086`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.CleanRoom.ScaleLoss Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} (U : UniformPacketBounds A E)
  {i : ι} {u : ℝ} {sign : Bool} {j : Fin m} {z : ℂ} {L : Tag} {x : ComplexSpace (n + k)}
  {d : ℕ} {size mass : ℝ}

/-- Replace the size of the old germ on the chosen column or its
active entering window, retaining the defect bound. -/
theorem column_raw_payments (safe : SafeColumn (E i) U.threshold U.constant u)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ R.derivatives)
    (below : z ∈ ((A.test i).geometry.room sign j).belowSide)
    (ready : (A.test i).InWindow U.threshold z.re) (point : ColumnPoint (A.test i) u sign j z)
    (tag : (E i).lift sign j = L) (atPoint : (A.test i).input z = x) :
    let M := Real.exp (U.constant * (((A.test i).geometry.determination sign j).scale j z).re)
    (∀ α : Space j.val, (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ R.labels →
      LiftedBound (C.raw sign ⟨j.castSucc, α⟩) L x d size mass →
        LiftedBound (C.raw sign ⟨j.castSucc, α⟩) L x d M mass) ∧
    ∀ l (α : Space j.val), bandUse l sign j α ∈ R.domainUses →
      LiftedBound ((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩) L x d size mass →
        LiftedBound ((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩) L x d M mass := by
  subst x
  let T := A.test i
  refine ⟨fun α asked prior => ?_, fun l α used prior => ?_⟩
  · have demand : T.MainDemandAt R sign ⟨j.castSucc, α⟩ z := Or.inl ⟨j, α, rfl, asked, below⟩
    exact raw_paid_at_safe_input U words ready demand tag prior (fun w hw =>
      columnPoint_raw safe sign j α w hw below ready demand point)
  · have demand : T.BackgroundDemandAt R l sign ⟨j.castSucc, α⟩ z := ⟨_, used, rfl, rfl, rfl, Or.inl rfl, below⟩
    have label : RequestedBackgroundLabel R sign j α l := ⟨_, used, rfl, rfl, rfl, Or.inl rfl⟩
    exact background_paid_at_safe_input U words ready demand tag prior (fun w hw =>
      columnPoint_background safe sign j α l label w hw below ready demand point)

/-- Every requested main and background raw gets the improved size
at the same complex input and lift in the entering collar. -/
theorem entering_raw_payments (safe : SafeColumn (E i) U.threshold U.constant u)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ R.derivatives)
    (positive : 0 < j.val)
    (active : (A.test i).path.scale j u / Real.rpow ((A.test i).path.referenceLog j u) ((A.test i).geometry.sidePower + 3) <
      (A.test i).path.enteringExceptional j)
    (collar : z ∈ ((A.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar)
    (ready : (A.test i).InWindow U.threshold z.re)
    (window :
      |(A.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
        (A.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
          R.collarWindowConstant * Real.log (2 + (A.test i).path.enteringExceptional j))
    (tag : (E i).lift sign j = L) (atPoint : (A.test i).input z = x) :
    let M := Real.exp (U.constant * (((A.test i).geometry.determination sign j).scale j z).re)
    (∀ α : Space j.val, (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ R.labels →
      LiftedBound (C.raw sign ⟨j.castSucc, α⟩) L x d size mass →
        LiftedBound (C.raw sign ⟨j.castSucc, α⟩) L x d M mass) ∧
    ∀ l (α : Space j.val), bandUse l sign j α ∈ R.domainUses →
      LiftedBound ((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩) L x d size mass →
        LiftedBound ((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩) L x d M mass := by
  let T := A.test i
  let p : Fin m := ⟨j.val - 1, by omega⟩
  have next : p.val + 1 < m := by dsimp [p]; omega
  have index : (⟨p.val + 1, next⟩ : Fin m) = j := Fin.ext (by dsimp [p]; omega)
  have below := fringe_below_next T next (collar_subset_fringe T sign p collar)
  rw [index] at below
  exact column_raw_payments U safe words below ready (Or.inr ⟨positive, active, collar, window⟩) tag atPoint

#print axioms column_raw_payments
#print axioms entering_raw_payments

end Hilbert16.CleanRoom.Series
