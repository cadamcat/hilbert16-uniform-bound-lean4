import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.SafeSheetPayments
/-! # Old raw bounds in an active entering window

The old safe column replaces just the bound on the ordinary jets of
each raw germ. The earlier evaluation continues to pay its defect.
Source: `03-separation.tex:149–205`;
`04-calculus.tex:101–127,1077–1086`. -/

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

end Hilbert16.CleanRoom.Series
