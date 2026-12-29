import Hilbert16.PackageProofs.TerminalIsolation.PreparedData
import Hilbert16.Blueprint.Pending.BackstepFamilyBounds
import Hilbert16.Separation.WideRectanglePackage
import Hilbert16.Separation.WeightedMaximumPackage
import Hilbert16.FlagPaths.FiniteCapControl
/-!
# Downward induction on zero subtrees

Every fixed preliminary real order uses finitely many child transitions.
Their depth is bounded by the number of scales, while their breadth and
return times can depend on the order. The original coupling and its source
list remain fixed before applying any weighted maximum estimate.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The generic controlled coupling is realized on the selected complete
paths that admit later finite requests. Its common estimates are separate
from each path's individual future return times.
Source: 03-separation.tex:78–112,1211–1287,1335–1354. -/
structure SelectedCoupledFamily (V : PacketPathSupply C D)
    (G : CoupledFamily A E p ell) where
  selected : ι → SelectedCoupledPrefix V p ell
  request : ∀ i, (selected i).request = R
  tests : ∀ i, HEq (selected i).test (A.test i)
  values : ∀ i sign, ((selected i).coupled.packet () sign).value = (G.packet i sign).value
  lifts : ∀ i, ((selected i).evaluation ()).lift = (E i).lift

namespace SelectedCoupledFamily

/-- One selected prefix is already a family with its own finite bounds. -/
def singleton (G : SelectedCoupledPrefix V p ell) : SelectedCoupledFamily V G.coupled where
  selected := fun _ => G
  request := fun _ => rfl
  tests := by intro i; cases i; rfl
  values := by intro i sign; cases i; rfl
  lifts := by intro i; cases i; rfl

end SelectedCoupledFamily

/-- The whole terminal subtree at the current selected prefix vanishes. -/
def CoupledSubtreeZero (C : PacketCore Tag F n b) (p : Fin m) (ell : Space m) : Prop :=
  ZeroSubtree C.tree ⟨p.castSucc, prefixCoefficients ell p⟩

/-- Appending one exponent gives exactly the next selected prefix label. -/
theorem child_label_next_prefix (p : Fin m) (ell : Space m) (a : ℝ)
    (hp : p.val + 1 < m) :
    PacketLabel.child p (prefixCoefficients ell p) a =
      ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
        prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩ := by
  classical
  have hcoeff : Fin.snoc (prefixCoefficients ell p) a =
      prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩ := by
    funext j
    refine Fin.lastCases ?_ ?_ j
    · rw [Fin.snoc_last]
      change a = Function.update ell p a p
      simp
    · intro i
      rw [Fin.snoc_castSucc]
      have hne : (⟨i.val, lt_trans i.isLt p.isLt⟩ : Fin m) ≠ p := by
        intro heq
        have hv : i.val = p.val := congrArg Fin.val heq
        exact (ne_of_lt i.isLt) hv
      change ell ⟨i.val, lt_trans i.isLt p.isLt⟩ =
        Function.update ell p a ⟨i.val, lt_trans i.isLt p.isLt⟩
      simp only [Function.update_of_ne hne]
  change (⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
    Fin.snoc (prefixCoefficients ell p) a⟩ : PacketLabel m) = _
  rw [hcoeff]

namespace Packages

end Packages

end Hilbert16.Blueprint
