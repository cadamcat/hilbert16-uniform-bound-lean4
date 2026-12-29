import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.PieceValues
/-!
# The actual pieces on either side of a new child join

At the current band the new formula multiplies its original raw prefix
by the chosen current factor. At the next band it is exactly the actual
raw child. Their difference is the scalar isolation defect at the
unchanged current background.
Source: 03-separation.tex:1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- Changing the new coordinate preserves all earlier raw prefixes. -/
theorem leaf_prefix_update_before (ell : Space m) (p : Fin m) (a : ℝ)
    (j : Fin m) (hj : j ≤ p) :
    prefixCoefficients (Function.update ell p a) j = prefixCoefficients ell j := by
  classical
  funext i
  have hne : (⟨i.val, lt_trans i.isLt j.isLt⟩ : Fin m) ≠ p := by
    intro heq
    have hi : i.val < p.val := lt_of_lt_of_le i.isLt hj
    have he := congrArg Fin.val heq
    change i.val = p.val at he
    omega
  exact Function.update_of_ne hne _ _

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
