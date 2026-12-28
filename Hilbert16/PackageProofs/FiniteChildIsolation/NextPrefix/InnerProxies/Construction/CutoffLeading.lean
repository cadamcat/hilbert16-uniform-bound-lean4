import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Order.Fin.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.LateralGluing
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RootLogarithms
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Cutoff Leading

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

/-- A finite imaginary Taylor polynomial is bounded by its common reference
jet bound times its number of terms on an angular interval of radius one. -/
theorem norm_realTaylor_le {N : ℕ} {reference : ℝ → ℂ} {u v M : ℝ}
    (hv : |v| ≤ 1) (hjet : ∀ h, h ≤ N → ‖realJet h reference u‖ ≤ M) :
    ‖realTaylor N reference u v‖ ≤ (N + 1 : ℝ) * M := by
  unfold realTaylor
  calc
    ‖∑ h ∈ Finset.range (N + 1),
        (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h reference u‖ ≤
      ∑ h ∈ Finset.range (N + 1),
        ‖(Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h reference u‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _h ∈ Finset.range (N + 1), M := by
      apply Finset.sum_le_sum
      intro h hh
      have hfac : (1 : ℝ) ≤ h.factorial := by
        exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos h)
      have hpow : |v| ^ h ≤ 1 := pow_le_one₀ (abs_nonneg v) hv
      have hcoeff : |v| ^ h / (h.factorial : ℝ) ≤ 1 :=
        (div_le_one (zero_lt_one.trans_le hfac)).mpr (hpow.trans hfac)
      have hj := hjet h (by have := Finset.mem_range.mp hh; omega)
      simpa only [norm_mul, norm_div, norm_pow, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, norm_natCast, one_mul] using
        (mul_le_mul hcoeff hj (norm_nonneg _) zero_le_one)
    _ = (N + 1 : ℝ) * M := by simp

end

section

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

/-- The root band contains the real ray, so its reference bounds apply to
the shared reference jets of every current background determination. -/
theorem controlled_background_reference_jet_bound (A : ControlledPacketTests F b R ι)
    (i : ι) (sign : Bool) (j r : Fin m) {a : ℕ} (ha : a ≤ R.taylorOrder + 1)
    {u : ℝ} (hu : (A.test i).geometry.commonStart < u) :
    ‖realJet a (A.backgroundControl i sign j r).reference u‖ ≤ A.commonBound := by
  let root : Fin m := ⟨0, by have := j.isLt; omega⟩
  have hrootstart : ((A.test i).geometry.room sign root).start < u := by
    rw [(A.test i).geometry.common_start]; exact hu
  have hroot := (A.test i).geometry.root_ray root rfl sign u hrootstart
  have hdomain := A.background_domain i sign root r ⟨hroot, (A.test i).cut_le_re_of_mem_room hroot⟩
  have heq : (A.backgroundControl i sign j r).reference =
      (A.backgroundControl i sign root r).reference := by
    funext v
    rw [A.background_reference, A.background_reference]
  rw [heq]
  exact ((A.backgroundControl i sign root r).real_jet_bound a ha u ⟨0, by simpa using hdomain⟩).trans
    (A.background_bound i sign root r)

end

section

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

/-- The actual current background has a common bound on every band at
angular height at most one, including bands that omit the real ray. -/
theorem controlled_background_norm_le (A : ControlledPacketTests F b R ι)
    {i : ι} {sign : Bool} {j r : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain) (him : |z.im| ≤ 1) :
    ‖((A.test i).geometry.determination sign j).background z r‖ ≤
      (R.taylorOrder + 2 : ℝ) * A.commonBound := by
  let B := A.backgroundControl i sign j r
  have hstart : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have hdom : z ∈ B.domain := A.background_domain i sign j r ⟨hz, (A.test i).cut_le_re_of_mem_room hz⟩
  have hsplit : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    apply Complex.ext <;> simp
  have hcomparison := B.comparison 0 (Nat.zero_le _) z.re z.im (by rwa [hsplit])
  have herror : ‖B.value z - realTaylor R.taylorOrder B.reference z.re z.im‖ ≤
      B.constant * |z.im| ^ (R.taylorOrder + 1) := by
    simpa only [realJet, Function.iterate_zero, id_eq, Nat.sub_zero, hsplit] using hcomparison
  have hpow : |z.im| ^ (R.taylorOrder + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) him
  have herrbound : ‖B.value z - realTaylor R.taylorOrder B.reference z.re z.im‖ ≤
      A.commonBound := by
    exact herror.trans ((mul_le_mul_of_nonneg_left hpow B.constant_positive.le).trans
      (by simpa only [mul_one] using A.background_bound i sign j r))
  have htaylor : ‖realTaylor R.taylorOrder B.reference z.re z.im‖ ≤
      (R.taylorOrder + 1 : ℝ) * A.commonBound :=
    norm_realTaylor_le him (fun h hh => controlled_background_reference_jet_bound A
      i sign j r (by omega) hstart)
  have hvalue : B.value z = ((A.test i).geometry.determination sign j).background z r :=
    A.background_value i sign j r hz
  rw [← hvalue]
  change ‖B.value z‖ ≤ _
  calc
    ‖B.value z‖ ≤ ‖B.value z - realTaylor R.taylorOrder B.reference z.re z.im‖ +
        ‖realTaylor R.taylorOrder B.reference z.re z.im‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (B.value z - realTaylor R.taylorOrder B.reference z.re z.im)
          (realTaylor R.taylorOrder B.reference z.re z.im)
    _ ≤ A.commonBound + (R.taylorOrder + 1 : ℝ) * A.commonBound :=
      add_le_add herrbound htaylor
    _ = (R.taylorOrder + 2 : ℝ) * A.commonBound := by ring

end

section

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

/-- A positive leading coefficient converts an inward buffer into a lower
bound for the whole signed affine sum. -/
theorem affine_sum_ge_inward_buffer {m : ℕ} (a x : Fin m → ℝ) (j : Fin m)
    {W B : ℝ} (ha : 0 ≤ a j) (hbefore : ∀ l, l < j → a l = 0)
    (hx : ∀ l, j < l → 0 ≤ x l)
    (hlater : ∀ l, j < l → -(a j * W) ≤ a l)
    (hbuffer : W * (∑ l ∈ Finset.univ.filter (j < ·), x l) + B ≤ x j) :
    a j * B ≤ ∑ l, a l * x l := by
  classical
  have hsplit : (∑ l, a l * x l) =
      a j * x j + ∑ l ∈ Finset.univ.filter (j < ·), a l * x l := by
    have hpoint (l : Fin m) : a l * x l =
        (if l = j then a j * x j else 0) + (if j < l then a l * x l else 0) := by
      rcases lt_trichotomy l j with h | h | h
      · simp [hbefore l h, ne_of_lt h, not_lt_of_gt h]
      · simp [h]
      · simp [ne_of_gt h, h]
    calc
      (∑ l, a l * x l) = ∑ l,
          ((if l = j then a j * x j else 0) + (if j < l then a l * x l else 0)) :=
        Finset.sum_congr rfl (fun l _ => hpoint l)
      _ = a j * x j + ∑ l ∈ Finset.univ.filter (j < ·), a l * x l := by
        rw [Finset.sum_add_distrib]
        simp [Finset.sum_filter]
  calc
    a j * B ≤ a j * (x j - W * ∑ l ∈ Finset.univ.filter (j < ·), x l) :=
      mul_le_mul_of_nonneg_left (by linarith) ha
    _ = a j * x j + ∑ l ∈ Finset.univ.filter (j < ·), -(a j * W) * x l := by
      rw [← Finset.mul_sum]; ring
    _ ≤ a j * x j + ∑ l ∈ Finset.univ.filter (j < ·), a l * x l := by
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro l hl
      exact mul_le_mul_of_nonneg_right (hlater l (Finset.mem_filter.mp hl).2)
        (hx l (Finset.mem_filter.mp hl).2)
    _ = ∑ l, a l * x l := hsplit.symm

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
