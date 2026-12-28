import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedCoefficients
/-! # Formal coefficients of the actual owning-band arithmetic -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols
open Set Classical Hilbert16.Blueprint Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val+1 < m}

/-- Read one sign as a Hahn series, respecting the actual paired-array
arithmetic of the coefficient tails. -/
def signedHahn (sign : Bool) : PairedArray m n b →+* HahnSeries (Retest.FlagExponent m) (ComplexOrdinaryGerm b) :=
  Retest.CoefficientArray.toHahnSeriesHom.comp (Pi.evalRingHom _ sign)

/-- The selected finite sum of coefficient tails reads as a finite sum
of their formal series, independently of the local representatives. -/
theorem CoefTail.sum_series {p : Fin m} {π : Space p.val} (s : List (CoefTail C D p π))
    (sign : Bool) :
    ((CoefTail.sum s).tail.atlas.tree.array sign).toHahnSeries =
      (s.map fun t => (t.tail.atlas.tree.array sign).toHahnSeries).sum := by
  change signedHahn sign (CoefTail.sum s).tail.atlas.tree.array = _
  rw [CoefTail.sum_array,map_list_sum,List.map_map]
  rfl

namespace TailSeries

/-- The full formal coefficient of an owning-band series at one
extracted exponent, including the prefix of that coefficient. -/
def hahnCoefficient (x : TailSeries C D i hi) (a : ℝ) (sign : Bool) :=
  ((x.coef a).tail.atlas.tree.array sign).toHahnSeries

theorem hahnCoefficient_absent (x : TailSeries C D i hi) {a : ℝ} (h : a ∉ x.support) (sign : Bool) :
    x.hahnCoefficient a sign = 0 := by
  unfold hahnCoefficient
  rw [x.absent_array a h]
  exact Retest.CoefficientArray.toHahnSeries_zero

theorem hahnCoefficient_zero (a : ℝ) (sign : Bool) :
    (zero C D i hi).hahnCoefficient a sign = 0 :=
  hahnCoefficient_absent _ (Set.notMem_empty a) sign

theorem hahnCoefficient_add (x y : TailSeries C D i hi) (a : ℝ) (sign : Bool) :
    (add x y).hahnCoefficient a sign = x.hahnCoefficient a sign + y.hahnCoefficient a sign := by
  change signedHahn sign ((x.coef a).add (y.coef a)).tail.atlas.tree.array = _
  rw [CoefTail.add_array,map_add]
  rfl

/-- The coefficient of the selected product is its actual finite
convolution. The local estimates in each product have no effect on
this coefficient identity. -/
theorem hahnCoefficient_mul (x y : TailSeries C D i hi) (control : x.ProductControl y)
    (a : ℝ) (sign : Bool) :
    (mul x y control).hahnCoefficient a sign =
      ∑ q ∈ (pairs_finite x y a).toFinset,
        x.hahnCoefficient q.1 sign * y.hahnCoefficient q.2 sign := by
  classical
  unfold hahnCoefficient
  change ((CoefTail.sum _).tail.atlas.tree.array sign).toHahnSeries = _
  rw [CoefTail.sum_series,List.map_map]
  simp only [Function.comp_def,CoefTail.cast_array,CoefTail.mul_array,Pi.mul_apply,
    Retest.CoefficientArray.toHahnSeries_mul]
  rw [List.attach_map_val (l := (pairs_finite x y a).toFinset.toList)
    (f := fun q => ((x.coef q.1).tail.atlas.tree.array sign).toHahnSeries *
      ((y.coef q.2).tail.atlas.tree.array sign).toHahnSeries)]
  exact Finset.sum_map_toList _ _

/-- A locally finite sum uses the exact finite range determined by its
positive support bound. -/
theorem hahnCoefficient_locSum (s : ℕ → TailSeries C D i hi) (δ : ℝ) (hδ : 0 < δ)
    (hs : ∀ n, ∀ a ∈ (s n).support, n * δ ≤ a) (a : ℝ) (sign : Bool) :
    (locSum s δ hδ hs).hahnCoefficient a sign =
      ∑ j ∈ Finset.range (⌊a / δ⌋₊+1), (s j).hahnCoefficient a sign := by
  unfold hahnCoefficient
  change ((CoefTail.sum _).tail.atlas.tree.array sign).toHahnSeries = _
  rw [CoefTail.sum_series,List.map_map]
  let f := fun j => ((s j).coef a).tail.atlas.tree.array sign |>.toHahnSeries
  change ((List.range (⌊a/δ⌋₊+1)).map f).sum = ∑ j ∈ Finset.range (⌊a/δ⌋₊+1), f j
  generalize ⌊a/δ⌋₊+1 = N
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]; simp

end TailSeries

#print axioms CoefTail.sum_series
#print axioms TailSeries.hahnCoefficient_mul
#print axioms TailSeries.hahnCoefficient_locSum

end Hilbert16.OwningSymbols
