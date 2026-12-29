import Hilbert16.Blueprint.FlagCalculus.LiftedRawTaylorCoefficients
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

end Hilbert16.Blueprint
