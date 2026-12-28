import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.ConstantProductControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.TailConst
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedCoefficients
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesFunctions
/-! # Band-series operations retaining their constant coefficients -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

namespace RetainedSeries

/-- A constant series with its single formal term retained. -/
def constant (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m)
    (hi : i.val + 1 < m) (c : ℂ) : TailSeries C D i hi :=
  TailSeries.later (retainedConstCoef C D _ 0 c)

theorem constant_same (c : ℂ) :
    SameFunctions (constant C D i hi c) (TailSeries.constant C D i hi c) :=
  SameFunctions.later rfl

open Classical in
/-- Scaling using the constant tail with its formal single term.
See 04-calculus.tex:245–261,291–313. -/
def scale (c : ℂ) (x : TailSeries C D i hi) : TailSeries C D i hi where
  support := x.support
  left_finite := x.left_finite
  nonneg := x.nonneg
  coef := fun a => if h : a ∈ x.support then
    ((retainedConstCoef C D ⟨i.val + 1, hi⟩ 0 c).mul (x.coef a)
      (zero_nonneg_prefix _)
      (childPrefix_nonneg i (x.nonneg a h))
      (Hilbert16.IndependentDerivatives.constantProductControl 0 c (x.coef a).tail)).cast (zero_add _)
    else CoefTail.zero C D _ _
  absent_value := by
    intro a ha sign r z hz
    revert r
    rw [dif_neg ha]
    intro r _
    rfl
  absent_array := by
    intro a ha
    rw [dif_neg ha]
    exact CoefTail.zero_array C D _ _

theorem scale_same (c : ℂ) (x : TailSeries C D i hi) :
    SameFunctions (scale c x) (TailSeries.scale c x) := by
  classical
  refine ⟨rfl, fun a => ?_⟩
  by_cases ha : a ∈ x.support
  · simp only [scale, TailSeries.scale, dif_pos ha, CoefTail.cast_fn]
    rfl
  · simp only [scale, TailSeries.scale, dif_neg ha]

open Classical in
/-- The Euler operator with its numerical coefficient tail retained.
See 04-calculus.tex:351–374. -/
def euler (x : TailSeries C D i hi) : TailSeries C D i hi where
  support := x.support \ {0}
  left_finite := fun M => (x.left_finite M).subset (Set.inter_subset_inter_left _ Set.diff_subset)
  nonneg := fun a ha => x.nonneg a ha.1
  coef := fun a => if h : a ∈ x.support \ {0} then
    ((retainedConstCoef C D ⟨i.val + 1, hi⟩ 0 (a : ℂ)).mul (x.coef a)
      (zero_nonneg_prefix _)
      (childPrefix_nonneg i (x.nonneg a h.1))
      (Hilbert16.IndependentDerivatives.constantProductControl 0 (a : ℂ) (x.coef a).tail)).cast (zero_add _)
    else CoefTail.zero C D _ _
  absent_value := by
    intro a ha sign r z hz
    revert r
    rw [dif_neg ha]
    intro r _
    rfl
  absent_array := by
    intro a ha
    rw [dif_neg ha]
    exact CoefTail.zero_array C D _ _

theorem euler_same (x : TailSeries C D i hi) :
    SameFunctions (euler x) x.euler := by
  classical
  refine ⟨rfl, fun a => ?_⟩
  by_cases ha : a ∈ x.support \ {0}
  · simp only [euler, TailSeries.euler, dif_pos ha, CoefTail.cast_fn]
    rfl
  · simp only [euler, TailSeries.euler, dif_neg ha]

/-- At power zero the constant in the series algebra now retains the
same literal one-term tail. Use the same powers with their actual
multiplier estimates. Source: 04-calculus.tex:245–313,356–385,407–429. -/
def pow (x : TailSeries C D i hi) (d : ℕ) (control : x.PowerControl d) :
    TailSeries C D i hi := TailSeries.pow x d control

theorem pow_same (x : TailSeries C D i hi) (d : ℕ) (control : x.PowerControl d) :
    SameFunctions (pow x d control) (TailSeries.pow x d control) := .refl _

/-- The geometric sum with a retained unit tail and the estimates for
each successive power. Source: 04-calculus.tex:245–313,356–385,407–429. -/
def geom (x : TailSeries C D i hi) (hx : x.Positive)
    (control : ∀ n, x.PowerControl n) : TailSeries C D i hi :=
  TailSeries.locSum (fun n => pow x n (control n))
    (x.exists_lower hx).choose (x.exists_lower hx).choose_spec.1
    (fun n => TailSeries.pow_support_lower x (x.exists_lower hx).choose_spec.2 n (control n))

/-- The exponential sum with retained reciprocal factorial coefficients.
Source: 04-calculus.tex:245–313,356–385,407–429. -/
def exp (x : TailSeries C D i hi) (hx : x.Positive)
    (control : ∀ n, x.PowerControl n) : TailSeries C D i hi :=
  TailSeries.locSum (fun d => scale ((d.factorial : ℂ)⁻¹) (pow x d (control d)))
    (x.exists_lower hx).choose (x.exists_lower hx).choose_spec.1
    (fun n => TailSeries.pow_support_lower x (x.exists_lower hx).choose_spec.2 n (control n))

theorem geom_same (x : TailSeries C D i hi) (hx : x.Positive) {control : ∀ n, x.PowerControl n} :
    SameFunctions (geom x hx control) (TailSeries.geom x hx control) :=
  SameFunctions.refl _

theorem exp_same (x : TailSeries C D i hi) (hx : x.Positive) {control : ∀ n, x.PowerControl n} :
    SameFunctions (exp x hx control) (TailSeries.exp x hx control) :=
  SameFunctions.locSum _ _
    (fun d => scale_same _ (pow x d (control d))) _ _ _ _

end RetainedSeries

end Hilbert16.RetestCompatibility.DerivativePassive
