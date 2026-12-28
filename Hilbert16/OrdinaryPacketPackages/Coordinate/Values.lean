import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PacketEvaluationRecovery
import Hilbert16.Blueprint.FlagCalculus.SourceCapabilities
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.TaylorGerm
/-!
# Values and tree of the ordinary coordinate leaf

The coordinate leaf `t ↦ t j` has the coordinate as value on every zero
prefix and zero on every other label. Its tree is the constant tree of the
coordinate germ: every prefix has the single child `0`.
Source: 04-calculus.tex:95–158,210–285,623–652.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {m n k : ℕ}

/-- The raw value of the coordinate leaf at a label: the coordinate on zero
prefixes, zero elsewhere. -/
def coordinateValue (k : ℕ) (j : Fin n) (α : PacketLabel m) : ComplexSpace (n + k) → ℂ :=
  fun x => if α.2 = 0 then x (Fin.castAdd k j) else 0

/-- The terminal coefficient of the coordinate leaf at an exponent tuple. -/
def coordinateCoefficientValue (j : Fin n) (ν : Space m) : ComplexSpace n → ℂ :=
  fun w => if ν = 0 then w j else 0

/-- The germ of the ordinary coordinate `t ↦ t j` at `b`. -/
def coordinateGerm (b : Space n) (j : Fin n) : ComplexOrdinaryGerm b :=
  realCoefficientGerm (fun t : Space n => t j)
    ((ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt b)

/-- The constant coefficient array of the coordinate germ. -/
def coordinateArray (b : Space n) (j : Fin n) : PairedArray m n b :=
  fun _ => Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b) (coordinateGerm b j)

/-- Facts about the coordinate coefficients needed by the coordinate tree and
atlas: the constant array vanishes off the zero exponent tuple, and the
terminal coefficients are entire with the array coefficients as germs.
Source: 04-calculus.tex:210–285. -/
structure CoordinateTreeFacts (m n : ℕ) (b : Space n) (j : Fin n) : Prop where
  absent_leaf : ∀ (sign : Bool) (ν : Space m) (i : Fin m), ν i ∉ ({0} : Set ℝ) →
    (coordinateArray (m := m) b j sign).coeff (exponentOfCoordinates m ν) = 0
  coefficient_analytic : ∀ ν : Space m,
    AnalyticOnNhd ℂ (coordinateCoefficientValue j ν) Set.univ
  coefficient_germ : ∀ (sign : Bool) (ν : Space m),
    ((fun t : Space n => coordinateCoefficientValue j ν (fun i => (t i : ℂ))) :
        Germ (𝓝 b) ℂ) =
      (((coordinateArray (m := m) b j sign).coeff (exponentOfCoordinates m ν) :
        ComplexOrdinaryGerm b) : Germ (𝓝 b) ℂ)

/-- Facts about the coordinate values needed by the coordinate atlas and core:
smoothness, analyticity of the coordinate, independence of free inputs, the
root, child and leaf values.
Source: 04-calculus.tex:95–109,210–285. -/
structure CoordinateValueFacts (m n k : ℕ) (j : Fin n) : Prop where
  value_smooth : ∀ (α : PacketLabel m) (s : Set (ComplexSpace (n + k))),
    ContDiffOn ℝ ⊤ (coordinateValue k j α) s
  coordinate_smooth : ∀ s : Set (ComplexSpace (n + k)),
    ContDiffOn ℝ ⊤ (fun x : ComplexSpace (n + k) => x (Fin.castAdd k j)) s
  coordinate_analytic : ∀ s : Set (ComplexSpace (n + k)),
    AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) => x (Fin.castAdd k j)) s
  value_independent : ∀ (α : PacketLabel m) (x y : ComplexSpace (n + k)),
    (∀ i : Fin n, x (Fin.castAdd k i) = y (Fin.castAdd k i)) →
      coordinateValue k j α x = coordinateValue k j α y
  root_value : ∀ x : ComplexSpace (n + k),
    coordinateValue k j (PacketLabel.root m) x = x (Fin.castAdd k j)
  child_value : ∀ (i : Fin m) (α : Space i.val) (a : ℝ), a ∉ ({0} : Set ℝ) →
    ∀ x : ComplexSpace (n + k), coordinateValue k j (PacketLabel.child i α a) x = 0
  leaf_value : ∀ (ν : Space m) (x : ComplexSpace (n + k)),
    coordinateValue k j (PacketLabel.leaf m ν) x =
      coordinateCoefficientValue j ν (fun i => x (Fin.castAdd k i))
  real_analytic : AnalyticOnNhd ℝ (fun x : Space (n + k) => (x (Fin.castAdd k j) : ℂ)) Set.univ

/-- The constant tree of the coordinate germ: the single child `0` at every
prefix. Its absent leaves vanish by `CoordinateTreeFacts.absent_leaf`. -/
def coordinateTree (b : Space n) (j : Fin n) (h : CoordinateTreeFacts m n b j) :
    PacketTree m n b where
  children := fun _ _ _ => {0}
  children_left_finite := fun _ _ _ _ =>
    (Set.finite_singleton 0).subset Set.inter_subset_left
  array := coordinateArray b j
  absent_leaf := fun sign ν i hν => h.absent_leaf sign ν i hν

/-- The terminal coefficients of the coordinate leaf: the coordinate at the
zero exponent tuple and zero elsewhere, on the whole ordinary space. -/
def coordinateCoefficient (b : Space n) (j : Fin n) (h : CoordinateTreeFacts m n b j)
    (sign : Bool) (ν : Space m) :
    OrdinaryCoefficient n b
      ((coordinateArray (m := m) b j sign).coeff (exponentOfCoordinates m ν)) where
  domain := Set.univ
  domain_open := isOpen_univ
  contains_germ := Set.mem_univ _
  value := coordinateCoefficientValue j ν
  analytic := h.coefficient_analytic ν
  coefficient_germ := h.coefficient_germ sign ν

end Hilbert16.OrdinaryPacketPackages
