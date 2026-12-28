import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.TerminalIsolation.InnerBandCoverage
/-!
# The terminal good-contour domain

Both good contours bound the open inner domain. Cutting it by a left column
retains an open set whose closure remains inside the original path and the
full coupled domain.
Source: 03-separation.tex:450–475,1065–1147.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

def terminalGoodDomain (geometry : AngularGeometry P) (p : Fin m) : Set ℂ :=
  {z | geometry.commonStart < z.re ∧
    ∀ sign, signedHeight sign z < (geometry.room sign p).good z.re}

def terminalGoodSlab (geometry : AngularGeometry P) (p : Fin m) (left : ℝ) : Set ℂ :=
  terminalGoodDomain geometry p ∩ {z | left < z.re}

theorem terminalGoodDomain_isOpen (geometry : AngularGeometry P) (p : Fin m) :
    IsOpen (terminalGoodDomain geometry p) := by
  have heq : terminalGoodDomain geometry p = {z : ℂ | geometry.commonStart < z.re} ∩
      ⋂ sign : Bool, {z | signedHeight sign z < (geometry.room sign p).good z.re} := by
    ext z
    simp only [terminalGoodDomain, mem_inter_iff, mem_setOf_eq, mem_iInter]
  rw [heq]
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_iInter_of_finite fun sign : Bool =>
      isOpen_lt (continuous_const.mul Complex.continuous_im)
        ((geometry.room sign p).continuous_good.comp Complex.continuous_re))

theorem terminalGoodSlab_isOpen (geometry : AngularGeometry P) (p : Fin m) (left : ℝ) :
    IsOpen (terminalGoodSlab geometry p left) :=
  (terminalGoodDomain_isOpen geometry p).inter
    (isOpen_lt continuous_const Complex.continuous_re)

end Hilbert16.PackageProofs.TerminalIsolation
