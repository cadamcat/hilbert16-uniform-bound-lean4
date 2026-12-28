import Hilbert16.Blueprint.FlagGeometry
/-!
# The last free coordinate

The last node has no later coordinate on which to depend, so its logarithm
is the same holomorphic free logarithm in every band.
Source: 02-flags.tex:33–49; 03-separation.tex:1065–1116,1226–1238.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalIsolation

open Hilbert16.Blueprint

/-- The last node of the flag is free. -/
theorem terminalLevel_free {m k : ℕ} (F : FlagSignature m k)
    (p : Fin m) (last : p.val + 1 = m) :
    ∃ lf : Fin k, F.freeNode lf = p := by
  by_contra hcon
  have hmem : p ∉ Set.range F.freeNode := fun ⟨lf, hlf⟩ => hcon ⟨lf, hlf⟩
  obtain ⟨j, hlt, _, _⟩ := F.leading p hmem
  have hj := j.isLt
  rw [Fin.lt_def] at hlt
  omega

/-- Every determination of the last scale is the original free scale. -/
theorem terminal_scale_eq_free {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) {p : Fin m} {lf : Fin k}
    (hlf : F.freeNode lf = p) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ (geometry.room sign j).domain) :
    (geometry.determination sign j).scale p z = Complex.exp (P.freeLog z lf) := by
  unfold BandDetermination.scale
  rw [← hlf, (geometry.determination sign j).free_identity z
    (geometry.domain_inside sign j hz) lf]

end Hilbert16.PackageProofs.TerminalIsolation
