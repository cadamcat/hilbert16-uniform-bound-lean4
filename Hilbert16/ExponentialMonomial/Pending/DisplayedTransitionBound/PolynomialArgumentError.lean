import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PolynomialPerturbation
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PowerBoundaryJets
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.PacketCalculus.ExponentialTranslation
/-! # Finite exponential cutoffs with a separate argument error -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- A bounded formal argument and a bounded perturbation give one
polynomial constant independent of the perturbation's decay factor. -/
theorem subJetBound_exponentialTaylor_sub_of_error {q : ℕ} {f g : ComplexSpace q → ℂ}
    {U : Set (ComplexSpace q)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    {x : ComplexSpace q} (hx : x ∈ U)
    {word : List (ComplexDerivativeSlot q)} {r : ℕ} (hr : word.length ≤ r)
    {A De E : ℝ} (hA : 0 ≤ A) (hDe : 0 ≤ De) (hE : 0 ≤ E) (hED : E ≤ De)
    (hga : SubJetBound g x word A)
    (herror : SubJetBound (fun y => f y - g y) x word E) (N : ℕ) :
    SubJetBound (fun y => exponentialTaylor N (f y) - exponentialTaylor N (g y)) x word
      ((∑ n ∈ Finset.range N, ‖((n.factorial : ℂ)⁻¹)‖ *
        powerPerturbationConst r (A + De) n) * E) := by
  have hsum := subJetBound_add hU hg (hf.sub hg) hx hga herror
  have heq : (fun y => g y + (f y - g y)) = f := by funext y; ring
  rw [heq] at hsum
  have hfa : SubJetBound f x word (A + De) := hsum.mono (by linarith)
  have hgb : SubJetBound g x word (A + De) := hga.mono (by linarith)
  exact subJetBound_exponentialTaylor_sub_of_bounded hU hf hg hx hr (by positivity)
    hE hfa hgb herror N

/-- A finite exponential polynomial differs from its original truncated
powers by the sum of the argument error and fixed multiplication boundaries.
The analytic degree changes only the two displayed numerical constants. -/
theorem subJetBound_exponentialTaylor_cutoff_of_argument_error {q : ℕ}
    {f g : ComplexSpace q → ℂ} (p : ℕ → ComplexSpace q → ℂ)
    {U : Set (ComplexSpace q)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (hp : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (p n) U) (hp0 : p 0 = fun _ => 1)
    {x : ComplexSpace q} (hx : x ∈ U)
    {word : List (ComplexDerivativeSlot q)} {r : ℕ} (hr : word.length ≤ r)
    {A De E Eb : ℝ} (hA : 0 ≤ A) (hDe : 0 ≤ De) (hE : 0 ≤ E)
    (hEb : 0 ≤ Eb) (hED : E ≤ De) (hga : SubJetBound g x word A)
    (herror : SubJetBound (fun y => f y - g y) x word E)
    (hboundary : ∀ n, SubJetBound (fun y => p n y * g y - p (n + 1) y) x word Eb) (N : ℕ) :
    SubJetBound (fun y => exponentialTaylor N (f y) -
      ∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹) * p n y) x word
      ((∑ n ∈ Finset.range N, ‖((n.factorial : ℂ)⁻¹)‖ *
        powerPerturbationConst r (A + De) n) * E +
       (∑ n ∈ Finset.range N, ‖((n.factorial : ℂ)⁻¹)‖ * powerBoundaryConst r A n) * Eb) := by
  have h1 := subJetBound_exponentialTaylor_sub_of_error hU hf hg hx hr
    hA hDe hE hED hga herror N
  have h2 := subJetBound_exponentialTaylor_of_boundary p hU hg hp hp0 hx hr hA hEb
    hga hboundary N
  have hs : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => ∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹) * p n y) U :=
    ContDiffOn.sum (fun n _ => contDiffOn_const.mul (hp n))
  have hh := subJetBound_add hU
    ((exponentialTaylor_smooth hf N).sub (exponentialTaylor_smooth hg N))
    ((exponentialTaylor_smooth hg N).sub hs) hx h1 h2
  have heq : (fun y => (exponentialTaylor N (f y) - exponentialTaylor N (g y)) +
      (exponentialTaylor N (g y) - ∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹) * p n y)) =
      fun y => exponentialTaylor N (f y) -
        ∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹) * p n y := by funext y; ring
  rw [heq] at hh
  exact hh

end Hilbert16.ExponentialMonomial
