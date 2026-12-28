import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledPhaseChoices
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
/-! # The announced parent labels of a scheduled transition

Both lateral labels of the parent are present before the next
transition is requested. At a positive band the preceding child
request already paid for these two labels.
Source: `03-separation.tex:91–112,142–147,1053–1115`;
`04-calculus.tex:34–77,223–241,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {growth : PacketRequest m n k b → ℝ} {P : ScheduledScalarData carrier Out growth}

theorem ScheduledPrefix.parentLabels {seed parent : P.Answer} {ell : Space m} {p : Fin m}
    (steps : ScheduledPrefix P seed ell p parent) (sign : Bool) :
    (sign, (⟨p.castSucc, prefixCoefficients ell p⟩ : PacketLabel m)) ∈ (P.working parent).labels := by
  classical
  cases steps with
  | first root =>
    apply root.refines.1
    have rootLabel : (⟨Out.firstBand.castSucc, prefixCoefficients ell Out.firstBand⟩ : PacketLabel m) =
        PacketLabel.root m := by
      have empty (j : Fin m) (first : j.val = 0) :
          (⟨j.castSucc, prefixCoefficients ell j⟩ : PacketLabel m) = PacketLabel.root m := by
        rcases j with ⟨val, lt⟩
        change val = 0 at first
        subst val
        exact congrArg (fun x : Space 0 => (⟨0, x⟩ : PacketLabel m)) (Subsingleton.elim _ _)
      exact empty _ Out.firstBand_zero
    rw [rootLabel]
    exact Finset.mem_union.mpr (Or.inr (Hilbert16.RootTargets.rootLabels_mem m sign))
  | @advance j old hj _ _ along =>
    have coeff : prefixCoefficients ell ⟨j.val + 1, hj⟩ = Fin.snoc (prefixCoefficients ell j) (ell j) := by
      funext i
      refine Fin.lastCases ?_ (fun u => ?_) i
      · rw [Fin.snoc_last]
        rfl
      · rw [Fin.snoc_castSucc]
        rfl
    apply along.refines.1
    rw [coeff]
    refine Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl ?_)))
    change (sign, PacketLabel.child j (prefixCoefficients ell j) (ell j)) ∈ _
    cases sign <;> simp

#print axioms ScheduledPrefix.parentLabels

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
