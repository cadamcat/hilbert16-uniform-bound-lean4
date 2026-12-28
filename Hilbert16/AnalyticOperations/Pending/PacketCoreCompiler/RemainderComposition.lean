import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentRemainder
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RemainderVanishing
import Hilbert16.Blueprint.Controls
/-! # Differentiated Taylor remainders under actual input substitution -/

noncomputable section

namespace Hilbert16.AnalyticOperations.ArgumentTaylor

open Hilbert16.Blueprint Set Metric
open scoped ContDiff

variable {s : ℕ}

/-- Both actual endpoints must remain in the operation's argument domain. -/
def room (U : Set (ComplexSpace s)) : Set (ComplexSpace (s + s)) :=
  {z | base z ∈ U ∧ base z + increment z ∈ U}

/-- The actual argument-pair room is open when the operation domain is open. -/
theorem isOpen_room {U : Set (ComplexSpace s)} (hU : IsOpen U) : IsOpen (room U) := by
  have hb : Continuous (base (s := s)) :=
    continuous_pi fun i => continuous_apply (Fin.castAdd s i)
  have hv : Continuous (increment (s := s)) :=
    continuous_pi fun i => continuous_apply (Fin.natAdd s i)
  exact (hU.preimage hb).inter (hU.preimage (hb.add hv))

/-- The remainder is real smooth on its actual admitted argument room. -/
theorem contDiffOn_remainder {f : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)}
    (hf : AnalyticOnNhd ℂ f U) (N : ℕ) (q : ℕ∞ω) :
    ContDiffOn ℝ q (remainder N f) (room U) := by
  intro z hz
  exact ((analyticAt_remainder hf N z hz.1 hz.2).restrictScalars (𝕜 := ℝ)).contDiffAt
    |>.contDiffWithinAt

/-- For increments of norm at most one, every argument derivative through
order r has one common Taylor-power bound. -/
theorem norm_iteratedFDeriv_remainder_common {f : ComplexSpace s → ℂ}
    {z₀ : ComplexSpace s} {z : ComplexSpace (s + s)} {δ M : ℝ}
    (N r i : ℕ) (hr : r < N) (hi : i ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ δ))
    (hM : ∀ y ∈ closedBall z₀ δ, ‖iteratedFDeriv ℂ N f y‖ ≤ M)
    (hM₀ : 0 ≤ M) (hv : ‖increment z‖ ≤ 1)
    (hroom : dist (base z) z₀ + 3 * ‖increment z‖ < δ) :
    ‖iteratedFDeriv ℝ i (remainder N f) z‖ ≤
      (M * 2 ^ N * (2 * ((r : ℝ) + 1)) ^ r / ((N - 1).factorial : ℝ)) *
        ‖increment z‖ ^ (N - r) := by
  have hnum : (2 * ((i : ℝ) + 1)) ^ i ≤ (2 * ((r : ℝ) + 1)) ^ r := by
    calc
      _ ≤ (2 * ((r : ℝ) + 1)) ^ i := by gcongr
      _ ≤ _ := pow_le_pow_right₀ (by have hn : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith) hi
  have hcoef : M * 2 ^ N * (2 * ((i : ℝ) + 1)) ^ i / ((N - 1).factorial : ℝ) ≤
      M * 2 ^ N * (2 * ((r : ℝ) + 1)) ^ r / ((N - 1).factorial : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by positivity))
      (by positivity)
  have hp : ‖increment z‖ ^ (N - i) ≤ ‖increment z‖ ^ (N - r) :=
    pow_le_pow_of_le_one (norm_nonneg _) hv (by omega)
  exact (norm_iteratedFDeriv_remainder N i (hi.trans_lt hr) hf hM hM₀ hroom).trans
    (mul_le_mul hcoef hp (by positivity) (by positivity))

/-- Local substitution by the actual real-smooth input map retains its
finite derivative losses and the remainder's strict Taylor power. -/
theorem norm_iteratedFDeriv_remainder_comp {d : ℕ}
    {f : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)}
    {g : ComplexSpace d → ComplexSpace (s + s)} {S : Set (ComplexSpace d)}
    {x : ComplexSpace d} {z₀ : ComplexSpace s} {δ M D : ℝ}
    (N r : ℕ) (hr : r < N) (hU : IsOpen U) (hS : IsOpen S)
    (hf : AnalyticOnNhd ℂ f U) (hball : closedBall z₀ δ ⊆ U)
    (hM : ∀ y ∈ closedBall z₀ δ, ‖iteratedFDeriv ℂ N f y‖ ≤ M) (hM₀ : 0 ≤ M)
    (hg : ContDiffOn ℝ (r : ℕ∞ω) g S) (hmaps : MapsTo g S (room U)) (hx : x ∈ S)
    (hD : ∀ i : ℕ, 1 ≤ i → i ≤ r → ‖iteratedFDeriv ℝ i g x‖ ≤ D ^ i)
    (hv : ‖increment (g x)‖ ≤ 1)
    (hroom : dist (base (g x)) z₀ + 3 * ‖increment (g x)‖ < δ) :
    ‖iteratedFDeriv ℝ r (remainder N f ∘ g) x‖ ≤
      (r.factorial : ℝ) *
        ((M * 2 ^ N * (2 * ((r : ℝ) + 1)) ^ r / ((N - 1).factorial : ℝ)) *
          ‖increment (g x)‖ ^ (N - r)) * D ^ r := by
  have hopen := isOpen_room hU
  have hC : ∀ i : ℕ, i ≤ r →
      ‖iteratedFDerivWithin ℝ i (remainder N f) (room U) (g x)‖ ≤
        (M * 2 ^ N * (2 * ((r : ℝ) + 1)) ^ r / ((N - 1).factorial : ℝ)) *
          ‖increment (g x)‖ ^ (N - r) := by
    intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hopen (hmaps hx)]
    exact norm_iteratedFDeriv_remainder_common N r i hr hi (hf.mono hball) hM hM₀ hv hroom
  have hD' : ∀ i : ℕ, 1 ≤ i → i ≤ r →
      ‖iteratedFDerivWithin ℝ i g S x‖ ≤ D ^ i := by
    intro i hi hir
    rw [iteratedFDerivWithin_of_isOpen i hS hx]
    exact hD i hi hir
  have h := norm_iteratedFDerivWithin_comp_le (contDiffOn_remainder hf N r) hg le_rfl
    hopen.uniqueDiffOn hS.uniqueDiffOn hmaps hx hC hD'
  rw [iteratedFDerivWithin_of_isOpen r hS hx] at h
  exact h

end Hilbert16.AnalyticOperations.ArgumentTaylor
