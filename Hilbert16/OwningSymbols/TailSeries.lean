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
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
/-!
# Band series with tail coefficients

A band-`i` series is a left-finite set of nonnegative exponents `a` of the
current monomial `W_i`, with a coefficient tail at band `i + 1` under the child
prefix `(0, a)` for every `a`; outside the support the coefficient vanishes, as
a function and as a tree. Sums, products, finite sums, powers and the locally
finite sums of powers of a series of strictly positive order (geometric and
exponential series) are again band series: every coefficient is a finite sum of
products of coefficients. This is the formal side of the band expansions of the
owning symbols. Source: 03-separation.tex:62–76; 04-calculus.tex:245–313,356–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The prefix of the band-`i` child `a` under the zero prefix. -/
def childPrefix (i : Fin m) (a : ℝ) : Space (i.val + 1) := Fin.snoc (0 : Space i.val) a

theorem childPrefix_add (i : Fin m) (a a' : ℝ) :
    childPrefix i a + childPrefix i a' = childPrefix i (a + a') := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [childPrefix]
  · simp [childPrefix]

theorem childPrefix_nonneg (i : Fin m) {a : ℝ} (ha : 0 ≤ a) : ∀ l, 0 ≤ childPrefix i a l := by
  intro l
  refine Fin.lastCases ?_ (fun j => ?_) l
  · simp [childPrefix, ha]
  · simp [childPrefix]

theorem zero_nonneg_prefix (d : ℕ) : ∀ l : Fin d, 0 ≤ (0 : Space d) l := fun _ => le_rfl

theorem childPrefix_zero (i : Fin m) : childPrefix i 0 = 0 := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [childPrefix]
  · simp [childPrefix]

/-- A band-`i` series with coefficient tails at band `i + 1`. -/
structure TailSeries (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m)
    (hi : i.val + 1 < m) where
  support : Set ℝ
  left_finite : ∀ M : ℝ, (support ∩ Set.Iic M).Finite
  nonneg : ∀ a ∈ support, 0 ≤ a
  coef : ∀ a : ℝ, CoefTail C D ⟨i.val + 1, hi⟩ (childPrefix i a)
  absent_value : ∀ a, a ∉ support → ∀ sign r x, x ∈ ((coef a).fn sign).domain r →
    ((coef a).fn sign).value r x = 0
  absent_array : ∀ a, a ∉ support → (coef a).tail.atlas.tree.array = 0

namespace TailSeries

variable {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/-- A series of strictly positive order. -/
def Positive (x : TailSeries C D i hi) : Prop := ∀ a ∈ x.support, 0 < a

/-- Values of a finite sum of coefficient tails vanish when all summands do. -/
theorem sum_value_zero {p : Fin m} {π : Space p.val} (xs : List (CoefTail C D p π))
    (h : ∀ y ∈ xs, ∀ sign r x, x ∈ (y.fn sign).domain r → (y.fn sign).value r x = 0) :
    ∀ sign r x, x ∈ ((CoefTail.sum xs).fn sign).domain r →
      ((CoefTail.sum xs).fn sign).value r x = 0 := by
  induction xs with
  | nil => intro sign r x _; rfl
  | cons y ys ih =>
    intro sign r x hx
    have hy := h y (List.mem_cons_self ..) sign r.repF x hx.1
    have hys := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) sign r.repG x hx.2
    show ((y.fn sign).value r.repF x + ((CoefTail.sum ys).fn sign).value r.repG x) = 0
    rw [hy, hys, add_zero]

theorem sum_array_zero {p : Fin m} {π : Space p.val} (xs : List (CoefTail C D p π))
    (h : ∀ y ∈ xs, y.tail.atlas.tree.array = 0) :
    (CoefTail.sum xs).tail.atlas.tree.array = 0 := by
  rw [CoefTail.sum_array]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  exact h y hy

/-- The zero series. -/
def zero (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m) :
    TailSeries C D i hi where
  support := ∅
  left_finite := fun _ => Set.finite_empty.subset Set.inter_subset_left
  nonneg := fun _ h => absurd h (Set.notMem_empty _)
  coef := fun _ => CoefTail.zero C D _ _
  absent_value := fun _ _ _ _ _ _ => rfl
  absent_array := fun _ _ => CoefTail.zero_array C D _ _

/-- The sum of two series. -/
def add (x y : TailSeries C D i hi) : TailSeries C D i hi where
  support := x.support ∪ y.support
  left_finite := fun M => by
    rw [Set.union_inter_distrib_right]
    exact (x.left_finite M).union (y.left_finite M)
  nonneg := fun a ha => ha.elim (x.nonneg a) (y.nonneg a)
  coef := fun a => (x.coef a).add (y.coef a)
  absent_value := by
    intro a ha sign r z hz
    have h1 := x.absent_value a (fun h => ha (Or.inl h)) sign r.repF z hz.1
    have h2 := y.absent_value a (fun h => ha (Or.inr h)) sign r.repG z hz.2
    show ((x.coef a).fn sign).value r.repF z + ((y.coef a).fn sign).value r.repG z = 0
    rw [h1, h2, add_zero]
  absent_array := by
    intro a ha
    rw [CoefTail.add_array, x.absent_array a (fun h => ha (Or.inl h)),
      y.absent_array a (fun h => ha (Or.inr h)), add_zero]

/-- A finite sum of series. -/
def listSum (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (xs : List (TailSeries C D i hi)) : TailSeries C D i hi :=
  xs.foldr add (zero C D i hi)

open Classical in
/-- A band-`(i + 1)` function, as a series of order zero. -/
def later (y : CoefTail C D ⟨i.val + 1, hi⟩ 0) : TailSeries C D i hi where
  support := {0}
  left_finite := fun _ => (Set.finite_singleton 0).subset Set.inter_subset_left
  nonneg := fun a ha => by rw [Set.mem_singleton_iff.mp ha]
  coef := fun a => if h : a = 0 then y.cast (by rw [h, childPrefix_zero]) else CoefTail.zero C D _ _
  absent_value := by
    intro a ha sign r z hz
    have h : a ≠ 0 := ha
    revert r
    rw [dif_neg h]
    intro r _
    rfl
  absent_array := by
    intro a ha
    have h : a ≠ 0 := ha
    rw [dif_neg h]
    exact CoefTail.zero_array C D _ _

/-- A constant, as a series of order zero. -/
def constant (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (c : ℂ) : TailSeries C D i hi :=
  later (CoefTail.const C D _ 0 c)

open Classical in
/-- Multiplication of every coefficient by a constant.
See 04-calculus.tex:245–261,291–313. -/
def scale (c : ℂ) (x : TailSeries C D i hi) : TailSeries C D i hi where
  support := x.support
  left_finite := x.left_finite
  nonneg := x.nonneg
  coef := fun a => if h : a ∈ x.support then
    ((CoefTail.const C D ⟨i.val + 1, hi⟩ 0 c).mul (x.coef a) (zero_nonneg_prefix _)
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

open Classical in
/-- The part of strictly positive order. -/
def posPart (x : TailSeries C D i hi) : TailSeries C D i hi where
  support := x.support \ {0}
  left_finite := fun M => (x.left_finite M).subset (Set.inter_subset_inter_left _ Set.diff_subset)
  nonneg := fun a ha => x.nonneg a ha.1
  coef := fun a => if a = 0 then CoefTail.zero C D _ _ else x.coef a
  absent_value := by
    intro a ha sign r z hz
    by_cases h : a = 0
    · revert r; rw [if_pos h]; intro r _; rfl
    · revert r; rw [if_neg h]; intro r hz
      exact x.absent_value a (fun hx => ha ⟨hx, h⟩) sign r z hz
  absent_array := by
    intro a ha
    by_cases h : a = 0
    · rw [if_pos h]; exact CoefTail.zero_array C D _ _
    · rw [if_neg h]; exact x.absent_array a (fun hx => ha ⟨hx, h⟩)

open Classical in
/-- The Euler operator: the coefficient of `W_i^a` is multiplied by `a`.
See 04-calculus.tex:351–374. -/
def euler (x : TailSeries C D i hi) : TailSeries C D i hi where
  support := x.support \ {0}
  left_finite := fun M => (x.left_finite M).subset (Set.inter_subset_inter_left _ Set.diff_subset)
  nonneg := fun a ha => x.nonneg a ha.1
  coef := fun a => if h : a ∈ x.support \ {0} then
    ((CoefTail.const C D ⟨i.val + 1, hi⟩ 0 (a : ℂ)).mul (x.coef a) (zero_nonneg_prefix _)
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

/-- The pairs of support exponents with sum `a`. -/
def pairs (x y : TailSeries C D i hi) (a : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ x.support ∧ q.2 ∈ y.support ∧ q.1 + q.2 = a}

theorem pairs_finite (x y : TailSeries C D i hi) (a : ℝ) : (pairs x y a).Finite := by
  refine ((x.left_finite a).prod (y.left_finite a)).subset ?_
  rintro ⟨a₁, a₂⟩ ⟨h₁, h₂, hs⟩
  have := x.nonneg a₁ h₁
  have := y.nonneg a₂ h₂
  exact ⟨⟨h₁, show a₁ ≤ a by linarith⟩, ⟨h₂, show a₂ ≤ a by linarith⟩⟩

/-- The multiplier estimates for the actual pairs of support exponents
in the convolution. Source: 04-calculus.tex:245–313,407–429. -/
def ProductControl (x y : TailSeries C D i hi) : Prop :=
  ∀ a ∈ x.support, ∀ b ∈ y.support,
    IndependentDerivatives.TailProductControl (x.coef a).tail (y.coef b).tail

/-- Each coefficient is the finite sum over the pairs of support
exponents, with the estimates for those same products.
Source: 04-calculus.tex:245–313,407–429. -/
def mul (x y : TailSeries C D i hi) (control : x.ProductControl y) : TailSeries C D i hi where
  support := Set.image2 (· + ·) x.support y.support
  left_finite := fun M => by
    refine ((x.left_finite M).image2 (· + ·) (y.left_finite M)).subset ?_
    rintro _ ⟨⟨a₁, h₁, a₂, h₂, rfl⟩, hM⟩
    have := x.nonneg a₁ h₁
    have := y.nonneg a₂ h₂
    have hM' : a₁ + a₂ ≤ M := hM
    exact ⟨a₁, ⟨h₁, show a₁ ≤ M by linarith⟩, a₂, ⟨h₂, show a₂ ≤ M by linarith⟩, rfl⟩
  nonneg := by
    rintro _ ⟨a₁, h₁, a₂, h₂, rfl⟩
    exact add_nonneg (x.nonneg a₁ h₁) (y.nonneg a₂ h₂)
  coef := fun a => CoefTail.sum ((pairs_finite x y a).toFinset.toList.attach.map fun q =>
    ((x.coef q.1.1).mul (y.coef q.1.2)
      (childPrefix_nonneg i (x.nonneg _ ((Set.Finite.mem_toFinset _).mp (Finset.mem_toList.mp q.2)).1))
      (childPrefix_nonneg i (y.nonneg _ ((Set.Finite.mem_toFinset _).mp
        (Finset.mem_toList.mp q.2)).2.1))
      (control _ ((Set.Finite.mem_toFinset _).mp (Finset.mem_toList.mp q.2)).1
        _ ((Set.Finite.mem_toFinset _).mp (Finset.mem_toList.mp q.2)).2.1)).cast (by
      have hq := (Set.Finite.mem_toFinset _).mp (Finset.mem_toList.mp q.2)
      rw [childPrefix_add, hq.2.2]))
  absent_value := by
    intro a ha
    apply sum_value_zero
    intro z hz
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
    have hq := (Set.Finite.mem_toFinset _).mp (Finset.mem_toList.mp q.2)
    exact absurd ⟨q.1.1, hq.1, q.1.2, hq.2.1, hq.2.2⟩ ha
  absent_array := by
    intro a ha
    apply sum_array_zero
    intro z hz
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
    have hq := (Set.Finite.mem_toFinset _).mp (Finset.mem_toList.mp q.2)
    exact absurd ⟨q.1.1, hq.1, q.1.2, hq.2.1, hq.2.2⟩ ha

/-- The zeroth power is constant. At a successor, retain the previous
power and require exactly the estimates for multiplying it by the input.
Source: 04-calculus.tex:245–313,356–385,407–429. -/
def powerConstruction (x : TailSeries C D i hi) : ℕ → Σ P : Prop, P → TailSeries C D i hi
  | 0 => ⟨True, fun _ => constant C D i hi 1⟩
  | n + 1 =>
    let previous := powerConstruction x n
    ⟨previous.1 ∧ ∀ h : previous.1, (previous.2 h).ProductControl x,
      fun h => mul (previous.2 h.1) x (h.2 h.1)⟩

/-- The finitely many product controls needed for this power.
Source: 04-calculus.tex:245–313,407–429. -/
abbrev PowerControl (x : TailSeries C D i hi) (n : ℕ) : Prop := (powerConstruction x n).1

/-- The indicated finite power with its chosen estimates.
Source: 04-calculus.tex:245–313,407–429. -/
def pow (x : TailSeries C D i hi) (n : ℕ) (control : x.PowerControl n) : TailSeries C D i hi :=
  (powerConstruction x n).2 control

/-- Unfold the last product of a finite power.
Source: 04-calculus.tex:245–313,407–429. -/
theorem pow_succ (x : TailSeries C D i hi) (n : ℕ) (control : x.PowerControl (n+1)) :
    x.pow (n+1) control = (x.pow n control.1).mul x (control.2 control.1) := rfl

theorem pow_support_lower (x : TailSeries C D i hi) {δ : ℝ}
    (hδ : ∀ a ∈ x.support, δ ≤ a) : ∀ (n : ℕ) (h : x.PowerControl n),
      ∀ a ∈ (pow x n h).support, n * δ ≤ a := by
  intro n
  induction n with
  | zero =>
    intro h a ha
    have : a = 0 := ha
    simp [this]
  | succ n ih =>
    intro h
    rw [pow_succ]
    rintro _ ⟨a₁, h₁, a₂, h₂, rfl⟩
    have := ih h.1 a₁ h₁
    have := hδ a₂ h₂
    push_cast
    linarith

/-- A series of strictly positive order has a positive lower bound of its exponents. -/
theorem exists_lower (x : TailSeries C D i hi) (hx : x.Positive) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ x.support, δ ≤ a := by
  by_cases hne : x.support.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    have hfin := x.left_finite a₀
    have hT : hfin.toFinset.Nonempty := ⟨a₀, hfin.mem_toFinset.mpr ⟨ha₀, Set.mem_Iic.mpr le_rfl⟩⟩
    refine ⟨hfin.toFinset.min' hT, ?_, ?_⟩
    · have hmem := Finset.min'_mem _ hT
      exact hx _ (hfin.mem_toFinset.mp hmem).1
    · intro a ha
      by_cases hle : a ≤ a₀
      · exact Finset.min'_le _ _ (hfin.mem_toFinset.mpr ⟨ha, hle⟩)
      · exact (Finset.min'_le _ _ (hfin.mem_toFinset.mpr ⟨ha₀, Set.mem_Iic.mpr le_rfl⟩)).trans
          (le_of_lt (not_le.mp hle))
  · exact ⟨1, one_pos, fun a ha => absurd ⟨a, ha⟩ hne⟩

/-- A locally finite sum of series whose `n`-th term has order at least `n δ`:
the coefficient of `W_i^a` sums the terms with `n ≤ a / δ`. -/
def locSum (s : ℕ → TailSeries C D i hi) (δ : ℝ) (hδ : 0 < δ)
    (hs : ∀ n, ∀ a ∈ (s n).support, n * δ ≤ a) : TailSeries C D i hi where
  support := ⋃ n, (s n).support
  left_finite := fun M => by
    refine (Set.Finite.biUnion (Finset.range (⌊M / δ⌋₊ + 1)).finite_toSet
      (fun n _ => (s n).left_finite M)).subset ?_
    rintro a ⟨ha, hM⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
    refine Set.mem_biUnion (x := n) ?_ ⟨hn, hM⟩
    have h1 := hs n a hn
    have hM' : a ≤ M := hM
    have h2 : (n : ℝ) ≤ M / δ := by rw [le_div_iff₀ hδ]; linarith
    have h3 : n ≤ ⌊M / δ⌋₊ := Nat.le_floor h2
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  nonneg := fun a ha => by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
    exact (s n).nonneg a hn
  coef := fun a => CoefTail.sum ((List.range (⌊a / δ⌋₊ + 1)).map fun n => (s n).coef a)
  absent_value := by
    intro a ha
    apply sum_value_zero
    intro z hz
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hz
    exact (s n).absent_value a (fun h => ha (Set.mem_iUnion.mpr ⟨n, h⟩))
  absent_array := by
    intro a ha
    apply sum_array_zero
    intro z hz
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hz
    exact (s n).absent_array a (fun h => ha (Set.mem_iUnion.mpr ⟨n, h⟩))

/-- The geometric series `∑ x^n` of a series of strictly positive order.
Source: 04-calculus.tex:245–313,356–385,407–429. -/
def geom (x : TailSeries C D i hi) (hx : x.Positive)
    (control : ∀ n, x.PowerControl n) : TailSeries C D i hi :=
  locSum (fun n => pow x n (control n)) (x.exists_lower hx).choose (x.exists_lower hx).choose_spec.1
    (fun n => pow_support_lower x (x.exists_lower hx).choose_spec.2 n (control n))

/-- The exponential series `∑ x^n / n!` of a series of strictly positive order.
Source: 04-calculus.tex:245–313,356–385,407–429. -/
def exp (x : TailSeries C D i hi) (hx : x.Positive)
    (control : ∀ n, x.PowerControl n) : TailSeries C D i hi :=
  locSum (fun n => scale ((n.factorial : ℂ)⁻¹) (pow x n (control n)))
    (x.exists_lower hx).choose (x.exists_lower hx).choose_spec.1
    (fun n => pow_support_lower x (x.exists_lower hx).choose_spec.2 n (control n))

theorem posPart_positive (x : TailSeries C D i hi) : x.posPart.Positive :=
  fun a ha => lt_of_le_of_ne (x.nonneg a ha.1) (Ne.symm ha.2)

theorem euler_positive (x : TailSeries C D i hi) : x.euler.Positive :=
  fun a ha => lt_of_le_of_ne (x.nonneg a ha.1) (Ne.symm ha.2)

theorem zero_positive : (zero C D i hi).Positive := fun _ h => absurd h (Set.notMem_empty _)

theorem add_positive {x y : TailSeries C D i hi} (hx : x.Positive) (hy : y.Positive) :
    (add x y).Positive := fun a ha => ha.elim (hx a) (hy a)

theorem scale_positive (c : ℂ) {x : TailSeries C D i hi} (hx : x.Positive) :
    (scale c x).Positive := hx

/-- A nonnegative order plus a strictly positive order is strictly positive.
See 04-calculus.tex:245–261,353–358. -/
theorem mul_positive_right (x : TailSeries C D i hi) {y : TailSeries C D i hi}
    (hy : y.Positive) (control : x.ProductControl y) : (mul x y control).Positive := by
  rintro _ ⟨a₁, h₁, a₂, h₂, rfl⟩
  have := x.nonneg a₁ h₁
  have := hy a₂ h₂
  linarith

theorem listSum_positive (xs : List (TailSeries C D i hi)) (h : ∀ x ∈ xs, x.Positive) :
    (listSum C D i hi xs).Positive := by
  induction xs with
  | nil => exact zero_positive
  | cons x xs ih =>
    exact add_positive (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

end TailSeries

end Hilbert16.OwningSymbols
