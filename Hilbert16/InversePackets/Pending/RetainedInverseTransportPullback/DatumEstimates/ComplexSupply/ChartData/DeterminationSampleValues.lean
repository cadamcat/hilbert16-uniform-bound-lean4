import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.OneRateLayers.Pending.FlagLogUnique
/-! # Logarithm values at matched background samples -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Set Hilbert16.Blueprint Hilbert16.OneRateLayers
variable {m k : ℕ} {F : FlagSignature m k}

/-- Equal free formulas and equal background values determine every
logarithm at a point in both actual domains. This asserts no equality of
complex germs or derivatives.
Source: 02-flags.tex:338–364; 04-calculus.tex:141–158,223–241. -/
theorem sameFreeLog_determination_values_at (old path : FreePath F)
    (free : path.freeLog = old.freeLog) (D : BandDetermination old)
    (E : BandDetermination path) (z : ℂ) (oldDomain : z ∈ D.domain)
    (domain : z ∈ E.domain) (background : E.background z = D.background z) :
    ∀ j, E.logarithm j z = D.logarithm j z := by
  have oldSolution := flagLogVector_unique F (D.background z) (old.freeLog z)
    (fun j => D.logarithm j z) (D.free_identity z oldDomain)
    (D.dependency_identity z oldDomain)
  have newSolution : (fun j => E.logarithm j z) =
      flagLogVector F (D.background z) (old.freeLog z) := by
    apply flagLogVector_unique
    · intro l
      rw [E.free_identity z domain l, free]
    · intro j dependent
      rw [E.dependency_identity z domain j dependent, background]
  intro j
  exact congrFun (newSolution.trans oldSolution.symm) j

end Hilbert16.InversePackets.DatumEstimates
