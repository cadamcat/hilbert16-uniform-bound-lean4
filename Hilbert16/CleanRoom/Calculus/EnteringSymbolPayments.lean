import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.SafeSheetPayments
import Hilbert16.CleanRoom.Calculus.SymbolReads
import Hilbert16.IndependentDerivatives.SourceControls.SharedTailBounds
import Hilbert16.OwningSymbols.ColumnPoints
/-! # Owning symbols at the old safe columns

The same safe column of the context pays each of its owning tails.
The tail's own demand and comparison threshold determine where the
jet bound can replace the earlier size estimate.
Source: `03-separation.tex:149–205,1380–1392`;
`04-calculus.tex:101–127,245–313,356–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R S : PacketRequest m n k b} {ι : Type}
  {V : PacketAtlas Tag F n b} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {B : DifferentiatedPacketBounds A E}
  {L : ∀ i, TailEvalOn S V (E i)}

theorem tail_paid_at_safe_column (X : Blueprint.TailBoundsOn S V A E B L)
    (columns : SymbolPointwiseBounds B X) (backstep : S.backstep = R.backstep)
    {i : ι} {u : ℝ} (safe : SafeColumn (E i) B.threshold B.constant u) {sign : Bool} {j : Fin m}
    {α : Space j.val} {z : ℂ} (below : z ∈ ((A.test i).geometry.room sign j).belowSide)
    (ready : (A.test i).InWindow X.threshold z.re) (point : ColumnPoint (A.test i) u sign j z)
    (label : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ S.labels)
    {d : ℕ} (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ S.derivatives)
    {mark : Tag} (tag : (E i).lift sign j = mark) {x : ComplexSpace (n + k)} (input : (A.test i).input z = x)
    {size mass : ℝ} (prior : LiftedBound (V.raw sign ⟨j.castSucc, α⟩) mark x d size mass) :
    LiftedBound (V.raw sign ⟨j.castSucc, α⟩) mark x d
      (Real.exp (X.constant * (((A.test i).geometry.determination sign j).scale j z).re)) mass := by
  have window : ((A.test i).onTail S (L i).room).InWindow X.threshold z.re := by
    change (A.test i).workingAnchor - S.backstep ≤ z.re ∧ X.threshold.Ready (A.test i).path z.re
    exact ⟨backstep.symm ▸ ready.1, ready.2⟩
  have demand : (A.test i).MainDemandAt S sign ⟨j.castSucc, α⟩ z := Or.inl ⟨j, α, rfl, label, below⟩
  have band := band_onTail (L i).room backstep below
  have use : ((A.test i).onTail S (L i).room).MainDemandAt S sign ⟨j.castSucc, α⟩ z := Or.inl ⟨j, α, rfl, label, band⟩
  have inside := X.coverage i sign _ z window demand
  exact prior.with_jet_bound ((L i).raw sign ⟨j.castSucc, α⟩) inside ((L i).lift sign j α |>.trans tag) input
    (fun w hw => norm_le_of_logPlus (columns.safe_columns i u safe sign j α w (words w hw) z ⟨⟨band, window⟩, use⟩ point))

#print axioms tail_paid_at_safe_column

end Hilbert16.CleanRoom.Series
