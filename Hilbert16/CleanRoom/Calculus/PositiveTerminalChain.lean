import Hilbert16.Separation.Pending.ChildRequestRoomFits
import Hilbert16.Blueprint.FlagCalculus.ActualSourceFormulas
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.ZeroTargets.PrelimPackage
import Hilbert16.Separation.Pending.UniformEarlierUpgrades
import Hilbert16.Separation.Pending.UniformTerminalFamily
import Hilbert16.Separation.UniformRootFamily
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.Blueprint.Pending.ResponseDeterminations
import Hilbert16.FramePolynomial.ResponseWindows
import Hilbert16.Separation.FirstLeafItemRoom
/-! # One controlled terminal family along a certified family, at a leaf with zero earlier children

Along one certified controlled family of selected histories with no retained joins, anchored at its working anchors,
with its ordinary room inside a compact terminal room, the chain to any leaf whose earlier children have zero subtrees
ends in one controlled terminal family, anchored at any given anchors which recede from the working anchors. Its
selected tests run on the paths of the family with the same lifts, and the terminal coupled domains lie in the windows
of their bounds. This is the composition used for the inside supplies, at the zero leaf and at a dummy leaf.
Source: `03-separation.tex:1128–1147,1211–1299,1336–1427`; `04-calculus.tex:561–605`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- A zero subtree at a child of the last prefix gives a zero coefficient at the leaf with that last exponent. -/
theorem coeff_update_eq_zero_of_zeroSubtree {p : Fin m} {ell : Space m} {c : ℝ}
    (hz : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c)) (sign : Bool) :
    (C.tree.array sign).coeff (exponentOfCoordinates m (Function.update ell p c)) = 0 := by
  refine hz sign _ (fun i => ?_)
  rw [exponentCoordinates_ofCoordinates]
  have key : ∀ i : Fin (p.val + 1), Function.update ell p c ⟨i.val, by omega⟩ =
      Fin.snoc (α := fun _ => ℝ) (prefixCoefficients ell p) c i := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc]
      have hne : (⟨(Fin.castSucc i').val, by omega⟩ : Fin m) ≠ p := by
        intro h
        have h1 := congrArg Fin.val h
        simp only [Fin.val_castSucc] at h1
        have := i'.isLt
        omega
      rw [Function.update_of_ne hne]
      rfl
    · simp only [Fin.snoc_last]
      have heq : (⟨(Fin.last p.val).val, by omega⟩ : Fin m) = p := Fin.ext (by simp)
      rw [heq]
      simp
  exact key i

end Hilbert16.CleanRoom
