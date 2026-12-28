import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitFactory
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.LiftedRawTaylorCoefficients
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.RawTaylorFibers
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Support and exact extraction of actual raw Taylor coefficients

The possible new children come from the complete original raw support
plus the positive increment semigroup. This support is left finite, and
the actual fixed coefficient vanishes at every absent exponent.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set
open scoped Pointwise

variable {m d : ℕ} {c : Space d} (T : PacketTree m d c)
  (S : PositiveImplicitSeeds 1) (sign : Bool) (band : Fin m) (oldPrefix : Space band.val)

/-- The full possible child set; zero coefficients may remain in the
raw tree, rather than being silently discarded.
Source: 04-calculus.tex:245–277,1068–1073. -/
def rawOwningTaylorChildren : Set ℝ :=
  Retest.headSupport (rawOwningSupport T sign band oldPrefix +
    (AddSubmonoid.closure (implicitPositiveClosure S) : Set (Retest.FlagExponent 1)))

theorem rawOwningTaylorChildren_left_finite (M : ℝ) :
    (rawOwningTaylorChildren T S sign band oldPrefix ∩ Iic M).Finite :=
  ((rawOwningSupport_left_finite T sign band oldPrefix).add
    ((implicitSeedGeometry S).prefixLeftFinite.addSubmonoid_closure
      (implicitSeedGeometry S).positive)).1 M

/-- Every actual Taylor collision belongs to the generated child set. -/
theorem rawOwningTaylorFiber_child {g : ℝ}
    {p : Retest.FlagExponent 1 × List (Retest.FlagExponent 1)}
    (hp : p ∈ rawOwningTaylorFiber T S sign band oldPrefix g) :
    g ∈ rawOwningTaylorChildren T S sign band oldPrefix := by
  have hf := (mem_rawOwningTaylorFiber T S sign band oldPrefix g p).mp hp
  have hsum : p.2.sum ∈ (AddSubmonoid.closure (implicitPositiveClosure S) : Set (Retest.FlagExponent 1)) := by
    rw [AddSubmonoid.closure_eq_image_sum]
    exact ⟨p.2, hf.2.1, rfl⟩
  exact ⟨owningExponent g,
    ⟨p.1, (rawOwningSupport_mem T sign band oldPrefix p.1).mpr hf.1, p.2.sum, hsum, hf.2.2⟩, rfl⟩

variable {Tag : Type} {n k q : ℕ} {F : FlagSignature m k} {b : Space n} {root : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b root}
  {C : RawCoefficientFamily Tag m (n + q) k (Fin.append b root)} {sign : Bool} {band : Fin m}
  {oldPrefix : Space band.val} {g : ℝ}

/-- The actual finite coefficient is precisely the Retest collision
extraction, with its representative's actual weights on that fiber. -/
theorem OwningRawTaylorRepresentative.extraction
    (R : OwningRawTaylorRepresentative P C sign band oldPrefix g)
    (v : ComplexSpace ((n + q) + k)) :
    R.value v = rawOwningTaylorCoefficient C.tree (fullOwningSeeds P sign band) sign band oldPrefix
      (fun p => if hp : p ∈ rawOwningTaylorFiber C.tree (fullOwningSeeds P sign band) sign band oldPrefix g
        then R.weight ⟨p, hp⟩ v else 0) g := by
  classical
  rw [rawOwningTaylorCoefficient_sum, ← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with hp
  · rfl
  · exact False.elim (hp p.property)

/-- The fixed actual coefficient has no raw value outside the generated
support, before any root or path substitution. -/
theorem OwningRawTaylorRepresentative.absent
    (R : OwningRawTaylorRepresentative P C sign band oldPrefix g)
    (hg : g ∉ rawOwningTaylorChildren C.tree (fullOwningSeeds P sign band) sign band oldPrefix)
    (v : ComplexSpace ((n + q) + k)) : R.value v = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro p _
  exact False.elim (hg (rawOwningTaylorFiber_child C.tree (fullOwningSeeds P sign band)
    sign band oldPrefix p.property))

#print axioms rawOwningTaylorChildren
#print axioms rawOwningTaylorChildren_left_finite
#print axioms rawOwningTaylorFiber_child
#print axioms OwningRawTaylorRepresentative.extraction
#print axioms OwningRawTaylorRepresentative.absent

end Hilbert16.Blueprint
