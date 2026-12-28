import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
open Hilbert16.Blueprint
variable {m : ℕ}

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


end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
