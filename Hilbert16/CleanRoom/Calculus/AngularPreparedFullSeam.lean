import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreparedSelectedSeam
import Hilbert16.CleanRoom.Calculus.AngularSelectedCollarRemainder
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierNumbers
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The finite sibling seam at any prefix

All earlier children of the finite budget are scheduled at their own
collars. Every other child has the ordinary later gap. This holds at
an earlier negative prefix as well as at the zero prefix.
Source: 03-separation.tex:1053–1115,1211–1255;
04-calculus.tex:504–534.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {D : PacketData C}
  {p : Fin m} {ell : Space m}

/-- The gap and the full catalogue of preceding children exhaust the
finite transition, so the collar needs no additional raw estimates. -/
theorem preparedSuccessorCollarControl_fullEarlier
    (R : PacketRequest m n k b) (a : ℝ) (hp : p.val + 1 < m)
    (ε δ κ bound : ℝ) (δ0 : 0 < δ) (κ0 : 0 < κ)
    (gap : ∀ sign z, z ∈ C.tree.children sign p (prefixCoefficients ell p) → a < z →
      z < max 0 (childBudget a) + 1 → a + δ ≤ z)
    (numbers : ℝ → EarlierUpgradeNumbers)
    (schedule : ∀ c ∈ earlierChildSet C p ell a, 2 * ε ≤ (numbers c).angle ∧
      4 * (a - c) * ε ≤ (numbers c).precision ∧ κ ≤ (5 / 8) * (numbers c).precision ∧
      (numbers c).clock ≤ bound) :
    let keys := (earlierChildSet_finite C p ell a).toFinset
    PreparedSuccessorCollarControlAtContours (V := V) (near := near) (growth := growth)
      R (childRequestAt C R p ell a 1 one_pos) p ell a hp ε δ κ bound bound
      (SelectedEarlierReady keys numbers : TerminalWorkingPrefix D p ell → Prop) := by
  classical
  dsimp only
  let keys := (earlierChildSet_finite C p ell a).toFinset
  have earlier (c : ℝ) (hc : c ∈ keys) : c ∈ earlierChildSet C p ell a :=
    (Set.Finite.mem_toFinset _).mp hc
  refine preparedSuccessorCollarControl_atContours R a hp keys (fun c hc => (earlier c hc).2)
    numbers one_pos ε δ κ bound bound δ0 κ0 (fun c hc => ?_) ?_
  · obtain ⟨vertical, precision, kappa, clock⟩ := schedule c (earlier c hc)
    exact ⟨vertical, precision, kappa, clock, clock⟩
  · intro W _ S _ _ _ _
    refine ⟨1, one_pos, Eventually.of_forall fun x ready forward sign t child different absent tooClose budget z collar re domain => ?_⟩
    have before : t < a := lt_of_le_of_ne (le_of_not_gt (fun after =>
      (not_lt_of_ge (gap sign t child after budget)) tooClose)) different
    have present : t ∈ earlierChildSet C p ell a := by
      refine ⟨?_, before⟩
      cases sign
      · exact Or.inr child
      · exact Or.inl child
    exact (absent ((Set.Finite.mem_toFinset _).mpr present)).elim

#print axioms preparedSuccessorCollarControl_fullEarlier

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
