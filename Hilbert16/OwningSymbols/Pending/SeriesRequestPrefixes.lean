import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.ConstantProductControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.ArithmeticDemandUnderPrefix
import Hilbert16.OwningSymbols.Pending.CoefficientTailPrefixes
import Hilbert16.OwningSymbols.Pending.TailConst
import Hilbert16.OwningSymbols.PrefixLabels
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
def PreservesZeroRequestPrefix (x : TailSeries C D i hi) (j : Fin m) : Prop :=
  ∀ a, (x.coef a).tail.PreservesRequestPrefix j 0

private def coefKeepsZeroPrefix {p : Fin m} {q : Space p.val} (j : Fin m)
    (x : CoefTail C D p q) : Prop :=
  x.tail.PreservesRequestPrefix j 0

private theorem next_le (earlier : j ≤ i) : j ≤ (⟨i.val + 1, hi⟩ : Fin m) :=
  Fin.le_iff_val_le_val.mpr ((Fin.le_iff_val_le_val.mp earlier).trans (Nat.le_succ _))

private theorem child_zero (earlier : j ≤ i) (a : ℝ) (x : Fin j.val) :
    childPrefix i a (Fin.castLE (Fin.le_iff_val_le_val.mp (next_le (hi := hi) earlier)) x) = 0 := by
  let y := Fin.castLE (Fin.le_iff_val_le_val.mp earlier) x
  have eq : Fin.castLE (Fin.le_iff_val_le_val.mp (next_le (hi := hi) earlier)) x = y.castSucc :=
    Fin.ext rfl
  rw [eq, childPrefix, Fin.snoc_castSucc]
  rfl

theorem childRoot_underZeroPrefix (earlier : j ≤ i) (a : ℝ) :
    UnderPrefix j 0 (⟨(⟨i.val + 1, hi⟩ : Fin m).castSucc, childPrefix i a⟩ : PacketLabel m) :=
  ⟨Fin.le_iff_val_le_val.mp (next_le (hi := hi) earlier), child_zero (hi := hi) earlier a⟩

private theorem ordinaryRoot_underZeroPrefix (earlier : j ≤ i) :
    UnderPrefix j 0 (⟨(⟨i.val + 1, hi⟩ : Fin m).castSucc, 0⟩ : PacketLabel m) :=
  ⟨Fin.le_iff_val_le_val.mp (next_le (hi := hi) earlier), fun _ => rfl⟩

theorem zero_preservesZeroRequestPrefix (earlier : j ≤ i) :
    (zero C D i hi).PreservesZeroRequestPrefix j :=
  fun a => coefTailZero_preservesRequestPrefix (childRoot_underZeroPrefix earlier a)

theorem add_preservesZeroRequestPrefix (earlier : j ≤ i) {x y : TailSeries C D i hi}
    (left : x.PreservesZeroRequestPrefix j) (right : y.PreservesZeroRequestPrefix j) :
    (x.add y).PreservesZeroRequestPrefix j :=
  fun a => sumTailCoreOf_preservesRequestPrefix _ _ (left a) (right a)
    (childRoot_underZeroPrefix earlier a)

theorem listSum_preservesZeroRequestPrefix (earlier : j ≤ i) (xs : List (TailSeries C D i hi))
    (each : ∀ x ∈ xs, x.PreservesZeroRequestPrefix j) :
    (listSum C D i hi xs).PreservesZeroRequestPrefix j := by
  induction xs with
  | nil => exact zero_preservesZeroRequestPrefix earlier
  | cons x xs ih =>
    exact add_preservesZeroRequestPrefix earlier (each x List.mem_cons_self)
      (ih fun y hy => each y (List.mem_cons_of_mem _ hy))

theorem later_preservesZeroRequestPrefix (earlier : j ≤ i)
    {x : CoefTail C D (⟨i.val + 1, hi⟩ : Fin m) 0}
    (kept : x.tail.PreservesRequestPrefix j 0) : (later x).PreservesZeroRequestPrefix j := by
  intro a
  change coefKeepsZeroPrefix j ((later x).coef a)
  dsimp only [later]
  split
  · exact coefTailCast_preservesRequestPrefix x _ kept
  · exact coefTailZero_preservesRequestPrefix (childRoot_underZeroPrefix earlier a)

theorem constant_preservesZeroRequestPrefix (earlier : j ≤ i) (c : ℂ) :
    (constant C D i hi c).PreservesZeroRequestPrefix j :=
  later_preservesZeroRequestPrefix earlier
    (coefTailConst_preservesRequestPrefix c (ordinaryRoot_underZeroPrefix earlier))

private theorem constantMul_preservesZeroRequestPrefix (earlier : j ≤ i) (c : ℂ) {a : ℝ}
    (nonneg : 0 ≤ a) {x : CoefTail C D (⟨i.val + 1, hi⟩ : Fin m) (childPrefix i a)}
    (kept : x.tail.PreservesRequestPrefix j 0) :
    (((CoefTail.const C D _ 0 c).mul x (zero_nonneg_prefix _)
      (childPrefix_nonneg i nonneg) (constantProductControl 0 c x.tail)).cast
      (zero_add _)).tail.PreservesRequestPrefix j 0 := by
  apply coefTailCast_preservesRequestPrefix
  exact productTailCoreOf_preservesZeroRequestPrefix _ _ _ _ (constantProductControl 0 c x.tail)
    (next_le (hi := hi) earlier) (fun _ => rfl) (child_zero (hi := hi) earlier a)
    (coefTailConst_preservesRequestPrefix c (ordinaryRoot_underZeroPrefix earlier)) kept

theorem scale_preservesZeroRequestPrefix (earlier : j ≤ i) (c : ℂ) {x : TailSeries C D i hi}
    (kept : x.PreservesZeroRequestPrefix j) : (x.scale c).PreservesZeroRequestPrefix j := by
  intro a
  change coefKeepsZeroPrefix j ((x.scale c).coef a)
  dsimp only [scale]
  split
  · next mem => exact constantMul_preservesZeroRequestPrefix earlier c (x.nonneg a mem) (kept a)
  · exact coefTailZero_preservesRequestPrefix (childRoot_underZeroPrefix earlier a)

theorem posPart_preservesZeroRequestPrefix (earlier : j ≤ i) {x : TailSeries C D i hi}
    (kept : x.PreservesZeroRequestPrefix j) : x.posPart.PreservesZeroRequestPrefix j := by
  intro a
  change coefKeepsZeroPrefix j (x.posPart.coef a)
  dsimp only [posPart]
  split
  · exact coefTailZero_preservesRequestPrefix (childRoot_underZeroPrefix earlier a)
  · exact kept a

theorem euler_preservesZeroRequestPrefix (earlier : j ≤ i) {x : TailSeries C D i hi}
    (kept : x.PreservesZeroRequestPrefix j) : x.euler.PreservesZeroRequestPrefix j := by
  intro a
  change coefKeepsZeroPrefix j (x.euler.coef a)
  dsimp only [euler]
  split
  · next mem => exact constantMul_preservesZeroRequestPrefix earlier a (x.nonneg a mem.1) (kept a)
  · exact coefTailZero_preservesRequestPrefix (childRoot_underZeroPrefix earlier a)

theorem mul_preservesZeroRequestPrefix (earlier : j ≤ i) {x y : TailSeries C D i hi}
    (control : x.ProductControl y)
    (left : x.PreservesZeroRequestPrefix j) (right : y.PreservesZeroRequestPrefix j) :
    (x.mul y control).PreservesZeroRequestPrefix j := by
  intro a
  simp only [mul]
  apply coefTailSum_preservesRequestPrefix _ _ (childRoot_underZeroPrefix earlier a)
  intro z mem
  obtain ⟨pair, _, rfl⟩ := List.mem_map.mp mem
  have support := (Set.Finite.mem_toFinset _).mp (Finset.mem_toList.mp pair.2)
  apply coefTailCast_preservesRequestPrefix
  exact productTailCoreOf_preservesZeroRequestPrefix _ _ _ _
    (control _ support.1 _ support.2.1) (next_le (hi := hi) earlier)
    (child_zero (hi := hi) earlier pair.1.1) (child_zero (hi := hi) earlier pair.1.2)
    (left _) (right _)

theorem pow_preservesZeroRequestPrefix (earlier : j ≤ i) {x : TailSeries C D i hi}
    (kept : x.PreservesZeroRequestPrefix j) (d : ℕ) (control : x.PowerControl d) :
    (x.pow d control).PreservesZeroRequestPrefix j := by
  induction d with
  | zero => exact constant_preservesZeroRequestPrefix earlier 1
  | succ d ih =>
    rw [pow_succ]
    exact mul_preservesZeroRequestPrefix earlier _ (ih control.1) kept

theorem locSum_preservesZeroRequestPrefix (earlier : j ≤ i) (x : ℕ → TailSeries C D i hi)
    (each : ∀ d, (x d).PreservesZeroRequestPrefix j)
    (δ : ℝ) (positive : 0 < δ) (support : ∀ d, ∀ a ∈ (x d).support, d * δ ≤ a) :
    (locSum x δ positive support).PreservesZeroRequestPrefix j := by
  intro a
  simp only [locSum]
  apply coefTailSum_preservesRequestPrefix _ _ (childRoot_underZeroPrefix earlier a)
  intro z mem
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp mem
  exact each d a

theorem geom_preservesZeroRequestPrefix (earlier : j ≤ i) {x : TailSeries C D i hi}
    (kept : x.PreservesZeroRequestPrefix j) (positive : x.Positive)
    (control : ∀ d, x.PowerControl d) : (x.geom positive control).PreservesZeroRequestPrefix j :=
  locSum_preservesZeroRequestPrefix earlier _ (fun d => pow_preservesZeroRequestPrefix earlier kept d
    (control d)) _ _ _

theorem exp_preservesZeroRequestPrefix (earlier : j ≤ i) {x : TailSeries C D i hi}
    (kept : x.PreservesZeroRequestPrefix j) (positive : x.Positive)
    (control : ∀ d, x.PowerControl d) : (x.exp positive control).PreservesZeroRequestPrefix j :=
  locSum_preservesZeroRequestPrefix earlier _ (fun d => scale_preservesZeroRequestPrefix earlier _
    (pow_preservesZeroRequestPrefix earlier kept d (control d))) _ _ _

#print axioms geom_preservesZeroRequestPrefix
#print axioms exp_preservesZeroRequestPrefix

end TailSeries
end Hilbert16.OwningSymbols
