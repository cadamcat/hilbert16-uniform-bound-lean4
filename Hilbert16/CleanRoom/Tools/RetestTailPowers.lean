import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestTailArithmetic
import Hilbert16.CleanRoom.Tools.RetestTailArithmeticCompare
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedCoefficients
/-! # Retaining the positive-power series of an owning symbol -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols.TailSeries
open Set Classical Hilbert16.Blueprint Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val+1 < m}

private theorem constantTail_zeroPrefix (c : ℂ) (sign : Bool) :
    ((CoefTail.const C D ⟨i.val+1,hi⟩ 0 c).tail.atlas.tree.array sign).toHahnSeries =
      HahnSeries.single 0 (ComplexOrdinaryGerm.ofFun (fun _ : Space n => c) analyticAt_const) := by
  change ((retainedConstCoef C D ⟨i.val+1,hi⟩ 0 c).tail.atlas.tree.array sign).toHahnSeries = _
  rw [retainedConstCoef_array]
  have zero : (fun j : Fin m => if h : j.val < (⟨i.val+1,hi⟩ : Fin m).val then
      (0 : Space (i.val+1)) ⟨j.val,h⟩ else 0) = 0 := by
    funext j
    split_ifs <;> rfl
  rw [zero,exponentOfCoordinates_zero]

theorem hahnCoefficient_constant (c : ℂ) (a : ℝ) (sign : Bool) :
    (constant C D i hi c).hahnCoefficient a sign =
      if a = 0 then HahnSeries.single 0 (ComplexOrdinaryGerm.ofFun (fun _ : Space n => c) analyticAt_const) else 0 := by
  classical
  by_cases ha : a = 0
  · subst a
    rw [if_pos rfl]
    simp only [hahnCoefficient,constant,later]
    erw [dif_pos (show (0 : ℝ) = 0 from rfl)]
    rw [CoefTail.cast_array]
    exact constantTail_zeroPrefix c sign
  · rw [if_neg ha]
    exact hahnCoefficient_absent _ ha sign

theorem hahnCoefficient_scale (c : ℂ) (x : TailSeries C D i hi) (a : ℝ) (sign : Bool) :
    (scale c x).hahnCoefficient a sign =
      HahnSeries.single 0 (ComplexOrdinaryGerm.ofFun (fun _ : Space n => c) analyticAt_const) * x.hahnCoefficient a sign := by
  classical
  by_cases ha : a ∈ x.support
  · simp only [hahnCoefficient,scale]
    erw [dif_pos ha]
    rw [CoefTail.cast_array]
    erw [CoefTail.mul_array]
    change (((CoefTail.const C D ⟨i.val+1,hi⟩ 0 c).tail.atlas.tree.array sign) *
      ((x.coef a).tail.atlas.tree.array sign)).toHahnSeries = _
    rw [Retest.CoefficientArray.toHahnSeries_mul,constantTail_zeroPrefix]
  · rw [hahnCoefficient_absent (scale c x) ha,hahnCoefficient_absent x ha,mul_zero]

theorem hahnCoefficient_posPart (x : TailSeries C D i hi) (a : ℝ) (sign : Bool) :
    x.posPart.hahnCoefficient a sign = if a = 0 then 0 else x.hahnCoefficient a sign := by
  classical
  simp only [hahnCoefficient,posPart]
  by_cases h : a = 0
  · erw [if_pos h]
    rw [CoefTail.zero_array,if_pos h]
    exact Retest.CoefficientArray.toHahnSeries_zero
  · erw [if_neg h]
    rw [if_neg h]

/-- The selected Euler coefficient is multiplication by its own
extracted exponent, including zero on the constant term. -/
theorem hahnCoefficient_euler (x : TailSeries C D i hi) (a : ℝ) (sign : Bool) :
    x.euler.hahnCoefficient a sign =
      HahnSeries.single 0 (ComplexOrdinaryGerm.ofFun (fun _ : Space n => (a : ℂ)) analyticAt_const) * x.hahnCoefficient a sign := by
  classical
  by_cases ha : a ∈ x.support \ {0}
  · simp only [hahnCoefficient,euler]
    erw [dif_pos ha]
    rw [CoefTail.cast_array]
    erw [CoefTail.mul_array]
    change (((CoefTail.const C D ⟨i.val+1,hi⟩ 0 (a : ℂ)).tail.atlas.tree.array sign) *
      ((x.coef a).tail.atlas.tree.array sign)).toHahnSeries = _
    rw [Retest.CoefficientArray.toHahnSeries_mul,constantTail_zeroPrefix]
  · rw [hahnCoefficient_absent x.euler ha]
    by_cases hz : a = 0
    · subst a
      change 0 = HahnSeries.single 0 (0 : ComplexOrdinaryGerm b) * _
      rw [HahnSeries.single_eq_zero,zero_mul]
    · have outside : a ∉ x.support := fun h => ha ⟨h,hz⟩
      rw [hahnCoefficient_absent _ outside,mul_zero]

end Hilbert16.OwningSymbols.TailSeries

namespace Hilbert16.CleanRoom.Retention.TailSeriesRetained
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} {p : Retention E D}
  {C : PacketCore E.Tag E.F E.n E.b} {C' : PacketCore D.Tag D.F D.n D.b}
  {L : PacketData C} {L' : PacketData C'} {i : Fin E.m} {i' : Fin D.m}
  {hi : i.val+1 < E.m} {hi' : i'.val+1 < D.m}
  {x : TailSeries C L i hi} {x' : TailSeries C' L' i' hi'}

private theorem constantSeries (c : ℂ) :
    p.reindexSeries (HahnSeries.single 0 (ComplexOrdinaryGerm.ofFun (fun _ : Space E.n => c) analyticAt_const)) =
      HahnSeries.single 0 (ComplexOrdinaryGerm.ofFun (fun _ : Space D.n => c) analyticAt_const) := by
  rw [p.reindexSeries_single,show raiseExponent p.node 0 = 0 from (raiseExponentAdd p.node).map_zero]
  rfl

theorem constant (c : ℂ) : p.TailSeriesRetained (TailSeries.constant C L i hi c) (TailSeries.constant C' L' i' hi' c) := by
  intro a sign
  rw [TailSeries.hahnCoefficient_constant,TailSeries.hahnCoefficient_constant]
  split_ifs with h
  · exact (constantSeries (p := p) c).symm
  · exact (map_zero _).symm

theorem scale (h : p.TailSeriesRetained x x') (c : ℂ) :
    p.TailSeriesRetained (x.scale c) (x'.scale c) := by
  intro a sign
  rw [TailSeries.hahnCoefficient_scale,TailSeries.hahnCoefficient_scale,h,map_mul,constantSeries]

theorem posPart (h : p.TailSeriesRetained x x') : p.TailSeriesRetained x.posPart x'.posPart := by
  intro a sign
  rw [TailSeries.hahnCoefficient_posPart,TailSeries.hahnCoefficient_posPart]
  split_ifs
  · exact (map_zero _).symm
  · exact h a sign

theorem euler (h : p.TailSeriesRetained x x') : p.TailSeriesRetained x.euler x'.euler := by
  intro a sign
  rw [TailSeries.hahnCoefficient_euler,TailSeries.hahnCoefficient_euler,h,map_mul,constantSeries]

/-- The selected finite powers retain their actual convolution
coefficients, even with separate estimates at every product. -/
theorem pow (h : p.TailSeriesRetained x x') : ∀ (j : ℕ) (u : x.PowerControl j) (v : x'.PowerControl j),
    p.TailSeriesRetained (x.pow j u) (x'.pow j v) := by
  intro j
  induction j with
  | zero => intro u v; exact constant 1
  | succ j ih =>
    intro u v
    rw [TailSeries.pow_succ,TailSeries.pow_succ]
    exact (ih u.1 v.1).mul h _ _

/-- The full locally finite geometric and exponential power sums
have the retained formal coefficients of the actual owning-band terms. -/
theorem geom (h : p.TailSeriesRetained x x') (hx : x.Positive) (hx' : x'.Positive)
    (u : ∀ j, x.PowerControl j) (v : ∀ j, x'.PowerControl j) :
    p.TailSeriesRetained (x.geom hx u) (x'.geom hx' v) := by
  unfold TailSeries.geom
  exact locSum _ _ (fun j => h.pow j (u j) (v j)) _ _ _ _ _ _

theorem exp (h : p.TailSeriesRetained x x') (hx : x.Positive) (hx' : x'.Positive)
    (u : ∀ j, x.PowerControl j) (v : ∀ j, x'.PowerControl j) :
    p.TailSeriesRetained (x.exp hx u) (x'.exp hx' v) := by
  unfold TailSeries.exp
  exact locSum _ _ (fun j => (h.pow j (u j) (v j)).scale ((j.factorial : ℂ)⁻¹)) _ _ _ _ _ _

#print axioms geom
#print axioms exp

end Hilbert16.CleanRoom.Retention.TailSeriesRetained
