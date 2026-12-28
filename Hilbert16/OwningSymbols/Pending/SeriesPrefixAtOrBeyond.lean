import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.ConstantProductControl
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.ArithmeticPrefixAtOrBeyond
import Hilbert16.OwningSymbols.Pending.CoefficientTailPrefixes
import Hilbert16.OwningSymbols.Pending.PreparedPrefixAtOrBeyond
import Hilbert16.OwningSymbols.Pending.SeriesRequestPrefixes
import Hilbert16.OwningSymbols.Pending.TailConst
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
/-! # The common prefixes of the finite coefficient preparations of a band series

Source: 04-calculus.tex:245–268,280–304,356–390.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i j : Fin m} {hi : i.val + 1 < m}

namespace TailSeries

/-- Each actual coefficient preparation keeps the zero prefix at an earlier
band. The condition also applies to the zero coefficients outside the support. -/
def PreservesZeroRequestPrefixAtOrBeyond (x : TailSeries C D i hi) (j : Fin m) : Prop :=
  ∀ a, (x.coef a).tail.PreservesRequestPrefixAtOrBeyond j 0

private def coefKeepsZeroPrefix {p : Fin m} {q : Space p.val} (j : Fin m)
    (x : CoefTail C D p q) : Prop :=
  x.tail.PreservesRequestPrefixAtOrBeyond j 0

open private next_le child_zero ordinaryRoot_underZeroPrefix from Hilbert16.OwningSymbols.Pending.SeriesRequestPrefixes

theorem zero_preservesZeroRequestPrefixAtOrBeyond (earlier : j ≤ i) :
    (zero C D i hi).PreservesZeroRequestPrefixAtOrBeyond j :=
  fun a => (coefTailZero_preservesRequestPrefix (childRoot_underZeroPrefix earlier a)).atOrBeyond

theorem add_preservesZeroRequestPrefixAtOrBeyond (earlier : j ≤ i) {x y : TailSeries C D i hi}
    (left : x.PreservesZeroRequestPrefixAtOrBeyond j) (right : y.PreservesZeroRequestPrefixAtOrBeyond j) :
    (x.add y).PreservesZeroRequestPrefixAtOrBeyond j :=
  fun a => sumTailCoreOf_preservesRequestPrefixAtOrBeyond _ _ (left a) (right a)
    (childRoot_underZeroPrefix earlier a)

theorem listSum_preservesZeroRequestPrefixAtOrBeyond (earlier : j ≤ i) (xs : List (TailSeries C D i hi))
    (each : ∀ x ∈ xs, x.PreservesZeroRequestPrefixAtOrBeyond j) :
    (listSum C D i hi xs).PreservesZeroRequestPrefixAtOrBeyond j := by
  induction xs with
  | nil => exact zero_preservesZeroRequestPrefixAtOrBeyond earlier
  | cons x xs ih =>
    exact add_preservesZeroRequestPrefixAtOrBeyond earlier (each x List.mem_cons_self)
      (ih fun y hy => each y (List.mem_cons_of_mem _ hy))

theorem later_preservesZeroRequestPrefixAtOrBeyond (earlier : j ≤ i)
    {x : CoefTail C D (⟨i.val + 1, hi⟩ : Fin m) 0}
    (kept : x.tail.PreservesRequestPrefixAtOrBeyond j 0) : (later x).PreservesZeroRequestPrefixAtOrBeyond j := by
  intro a
  change coefKeepsZeroPrefix j ((later x).coef a)
  dsimp only [later]
  split
  · exact coefTailCast_preservesRequestPrefixAtOrBeyond x _ kept
  · exact (coefTailZero_preservesRequestPrefix (childRoot_underZeroPrefix earlier a)).atOrBeyond

theorem constant_preservesZeroRequestPrefixAtOrBeyond (earlier : j ≤ i) (c : ℂ) :
    (constant C D i hi c).PreservesZeroRequestPrefixAtOrBeyond j :=
  later_preservesZeroRequestPrefixAtOrBeyond earlier
    (coefTailConst_preservesRequestPrefix c (ordinaryRoot_underZeroPrefix earlier)).atOrBeyond

private theorem constantMul_preservesZeroRequestPrefixAtOrBeyond (earlier : j ≤ i) (c : ℂ) {a : ℝ}
    (nonneg : 0 ≤ a) {x : CoefTail C D (⟨i.val + 1, hi⟩ : Fin m) (childPrefix i a)}
    (kept : x.tail.PreservesRequestPrefixAtOrBeyond j 0) :
    (((CoefTail.const C D _ 0 c).mul x (zero_nonneg_prefix _)
      (childPrefix_nonneg i nonneg) (constantProductControl 0 c x.tail)).cast
      (zero_add _)).tail.PreservesRequestPrefixAtOrBeyond j 0 := by
  apply coefTailCast_preservesRequestPrefixAtOrBeyond
  exact productTailCoreOf_preservesZeroRequestPrefixAtOrBeyond _ _ _ _ (constantProductControl 0 c x.tail)
    (next_le (hi := hi) earlier) (fun _ => rfl) (child_zero (hi := hi) earlier a)
    (coefTailConst_preservesRequestPrefix c (ordinaryRoot_underZeroPrefix earlier)).atOrBeyond kept

theorem scale_preservesZeroRequestPrefixAtOrBeyond (earlier : j ≤ i) (c : ℂ) {x : TailSeries C D i hi}
    (kept : x.PreservesZeroRequestPrefixAtOrBeyond j) : (x.scale c).PreservesZeroRequestPrefixAtOrBeyond j := by
  intro a
  change coefKeepsZeroPrefix j ((x.scale c).coef a)
  dsimp only [scale]
  split
  · next mem => exact constantMul_preservesZeroRequestPrefixAtOrBeyond earlier c (x.nonneg a mem) (kept a)
  · exact (coefTailZero_preservesRequestPrefix (childRoot_underZeroPrefix earlier a)).atOrBeyond

theorem posPart_preservesZeroRequestPrefixAtOrBeyond (earlier : j ≤ i) {x : TailSeries C D i hi}
    (kept : x.PreservesZeroRequestPrefixAtOrBeyond j) : x.posPart.PreservesZeroRequestPrefixAtOrBeyond j := by
  intro a
  change coefKeepsZeroPrefix j (x.posPart.coef a)
  dsimp only [posPart]
  split
  · exact (coefTailZero_preservesRequestPrefix (childRoot_underZeroPrefix earlier a)).atOrBeyond
  · exact kept a

theorem euler_preservesZeroRequestPrefixAtOrBeyond (earlier : j ≤ i) {x : TailSeries C D i hi}
    (kept : x.PreservesZeroRequestPrefixAtOrBeyond j) : x.euler.PreservesZeroRequestPrefixAtOrBeyond j := by
  intro a
  change coefKeepsZeroPrefix j (x.euler.coef a)
  dsimp only [euler]
  split
  · next mem => exact constantMul_preservesZeroRequestPrefixAtOrBeyond earlier a (x.nonneg a mem.1) (kept a)
  · exact (coefTailZero_preservesRequestPrefix (childRoot_underZeroPrefix earlier a)).atOrBeyond

theorem mul_preservesZeroRequestPrefixAtOrBeyond (earlier : j ≤ i) {x y : TailSeries C D i hi}
    (control : x.ProductControl y)
    (left : x.PreservesZeroRequestPrefixAtOrBeyond j) (right : y.PreservesZeroRequestPrefixAtOrBeyond j) :
    (x.mul y control).PreservesZeroRequestPrefixAtOrBeyond j := by
  intro a
  simp only [mul]
  apply coefTailSum_preservesRequestPrefixAtOrBeyond _ _ (childRoot_underZeroPrefix earlier a)
  intro z mem
  obtain ⟨pair, _, rfl⟩ := List.mem_map.mp mem
  have support := (Set.Finite.mem_toFinset _).mp (Finset.mem_toList.mp pair.2)
  apply coefTailCast_preservesRequestPrefixAtOrBeyond
  exact productTailCoreOf_preservesZeroRequestPrefixAtOrBeyond _ _ _ _
    (control _ support.1 _ support.2.1) (next_le (hi := hi) earlier)
    (child_zero (hi := hi) earlier pair.1.1) (child_zero (hi := hi) earlier pair.1.2)
    (left _) (right _)

theorem pow_preservesZeroRequestPrefixAtOrBeyond (earlier : j ≤ i) {x : TailSeries C D i hi}
    (kept : x.PreservesZeroRequestPrefixAtOrBeyond j) (d : ℕ) (control : x.PowerControl d) :
    (x.pow d control).PreservesZeroRequestPrefixAtOrBeyond j := by
  induction d with
  | zero => exact constant_preservesZeroRequestPrefixAtOrBeyond earlier 1
  | succ d ih =>
    rw [pow_succ]
    exact mul_preservesZeroRequestPrefixAtOrBeyond earlier _ (ih control.1) kept

theorem locSum_preservesZeroRequestPrefixAtOrBeyond (earlier : j ≤ i) (x : ℕ → TailSeries C D i hi)
    (each : ∀ d, (x d).PreservesZeroRequestPrefixAtOrBeyond j)
    (δ : ℝ) (positive : 0 < δ) (support : ∀ d, ∀ a ∈ (x d).support, d * δ ≤ a) :
    (locSum x δ positive support).PreservesZeroRequestPrefixAtOrBeyond j := by
  intro a
  simp only [locSum]
  apply coefTailSum_preservesRequestPrefixAtOrBeyond _ _ (childRoot_underZeroPrefix earlier a)
  intro z mem
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp mem
  exact each d a

theorem geom_preservesZeroRequestPrefixAtOrBeyond (earlier : j ≤ i) {x : TailSeries C D i hi}
    (kept : x.PreservesZeroRequestPrefixAtOrBeyond j) (positive : x.Positive)
    (control : ∀ d, x.PowerControl d) : (x.geom positive control).PreservesZeroRequestPrefixAtOrBeyond j :=
  locSum_preservesZeroRequestPrefixAtOrBeyond earlier _ (fun d => pow_preservesZeroRequestPrefixAtOrBeyond earlier kept d
    (control d)) _ _ _

theorem exp_preservesZeroRequestPrefixAtOrBeyond (earlier : j ≤ i) {x : TailSeries C D i hi}
    (kept : x.PreservesZeroRequestPrefixAtOrBeyond j) (positive : x.Positive)
    (control : ∀ d, x.PowerControl d) : (x.exp positive control).PreservesZeroRequestPrefixAtOrBeyond j :=
  locSum_preservesZeroRequestPrefixAtOrBeyond earlier _ (fun d => scale_preservesZeroRequestPrefixAtOrBeyond earlier _
    (pow_preservesZeroRequestPrefixAtOrBeyond earlier kept d (control d))) _ _ _

#print axioms geom_preservesZeroRequestPrefixAtOrBeyond
#print axioms exp_preservesZeroRequestPrefixAtOrBeyond

end TailSeries
end Hilbert16.OwningSymbols
