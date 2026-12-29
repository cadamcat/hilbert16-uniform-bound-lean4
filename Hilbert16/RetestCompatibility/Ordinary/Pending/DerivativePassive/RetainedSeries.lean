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

/-- At power zero the constant in the series algebra now retains the
same literal one-term tail. Use the same powers with their actual
multiplier estimates. Source: 04-calculus.tex:245–313,356–385,407–429. -/
def pow (x : TailSeries C D i hi) (d : ℕ) (control : x.PowerControl d) :
    TailSeries C D i hi := TailSeries.pow x d control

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

end RetainedSeries

end Hilbert16.RetestCompatibility.DerivativePassive
