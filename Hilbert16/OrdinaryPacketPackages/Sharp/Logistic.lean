import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
/-!
# A logistic cutoff in one real input direction

The logistic function takes values in `(0, 1)`, has a positive derivative, and
each of its derivatives is a polynomial in the function, hence bounded. Composed
with the real part of one independent input it is a real cutoff whose first jet
in that real direction never vanishes and whose jets of every order are bounded.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter Polynomial
open Hilbert16.Blueprint

/-- Every derivative of the logistic function is a polynomial in it. -/
theorem iteratedDeriv_sigmoid_poly (m : ℕ) :
    ∃ p : ℝ[X], iteratedDeriv m Real.sigmoid = fun t => p.eval (Real.sigmoid t) := by
  induction m with
  | zero => exact ⟨X, by funext t; simp⟩
  | succ m ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨derivative p * (X * (1 - X)), ?_⟩
    rw [iteratedDeriv_succ, hp]
    funext t
    have h := (Polynomial.hasDerivAt p (Real.sigmoid t)).comp t (Real.hasDerivAt_sigmoid t)
    have h' : HasDerivAt (fun t => p.eval (Real.sigmoid t))
        (eval (Real.sigmoid t) (derivative p) * (Real.sigmoid t * (1 - Real.sigmoid t))) t := h
    rw [h'.deriv]
    simp only [eval_mul, eval_X, eval_sub, eval_one]

/-- Every derivative of the logistic function is bounded. -/
theorem exists_bound_iteratedDeriv_sigmoid (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |iteratedDeriv m Real.sigmoid t| ≤ M := by
  obtain ⟨p, hp⟩ := iteratedDeriv_sigmoid_poly m
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    p.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  rw [hp]
  have h := hC (Real.sigmoid t) ⟨Real.sigmoid_nonneg t, Real.sigmoid_le_one t⟩
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

theorem differentiable_iteratedDeriv_sigmoid (m : ℕ) :
    Differentiable ℝ (iteratedDeriv m Real.sigmoid) :=
  (contDiff_sigmoid.of_le le_top : ContDiff ℝ ⊤ Real.sigmoid).differentiable_iteratedDeriv m
    (WithTop.coe_lt_top _)

variable {N : ℕ}

/-- The logistic function of the real part of one independent input. -/
def sigmoidCutoff (e : Fin N) (x : ComplexSpace N) : ℂ :=
  (Real.sigmoid (x e).re : ℂ)

/-- The real part of one input, as a real linear map. -/
def inputRealPart (e : Fin N) : ComplexSpace N →L[ℝ] ℝ :=
  Complex.reCLM.comp ((ContinuousLinearMap.proj e : ComplexSpace N →L[ℂ] ℂ).restrictScalars ℝ)

theorem inputRealPart_apply (e : Fin N) (x : ComplexSpace N) : inputRealPart e x = (x e).re :=
  rfl

theorem fderiv_ofReal_comp_inputRealPart {g : ℝ → ℝ} (hg : Differentiable ℝ g) (e : Fin N)
    (x v : ComplexSpace N) :
    fderiv ℝ (fun y : ComplexSpace N => (g (y e).re : ℂ)) x v = (deriv g (x e).re * (v e).re : ℝ) := by
  have h : HasFDerivAt (fun y : ComplexSpace N => (g (inputRealPart e y) : ℂ))
      (Complex.ofRealCLM.comp ((deriv g (inputRealPart e x)) • inputRealPart e)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      (((hg _).hasDerivAt.hasFDerivAt.comp x (inputRealPart e).hasFDerivAt).congr_fderiv
        (by ext; simp [mul_comm]))
  rw [show (fun y : ComplexSpace N => (g (y e).re : ℂ)) =
    fun y => (g (inputRealPart e y) : ℂ) from rfl, h.fderiv]
  simp [inputRealPart_apply]

/-- A word of the logistic cutoff: only the real direction of the chosen input
differentiates. -/
def sigmoidWord (e : Fin N) (w : List (ComplexDerivativeSlot N)) : Prop :=
  ∀ s ∈ w, s = (e, false)

theorem sigmoidWord_nil (e : Fin N) : sigmoidWord e [] := fun _ h => by simp at h

theorem sigmoidWord_cons (e : Fin N) (s : ComplexDerivativeSlot N)
    (rest : List (ComplexDerivativeSlot N)) :
    sigmoidWord e (s :: rest) ↔ s = (e, false) ∧ sigmoidWord e rest := by
  simp [sigmoidWord]

theorem complexIndependentJet_sigmoidCutoff (e : Fin N) (w : List (ComplexDerivativeSlot N)) :
    complexIndependentJet w (sigmoidCutoff e) = fun x =>
      by classical exact
        if sigmoidWord e w then ((iteratedDeriv w.length Real.sigmoid (x e).re : ℝ) : ℂ)
        else 0 := by
  classical
  induction w with
  | nil =>
    funext x
    simp [complexIndependentJet, sigmoidCutoff, sigmoidWord_nil]
  | cons s rest ih =>
    funext x
    obtain ⟨j, imaginary⟩ := s
    change fderiv ℝ (complexIndependentJet rest (sigmoidCutoff e)) x
      (Pi.single j (if imaginary then Complex.I else 1)) = _
    rw [ih]
    by_cases hrest : sigmoidWord e rest
    · simp only [hrest, ite_true]
      rw [fderiv_ofReal_comp_inputRealPart (differentiable_iteratedDeriv_sigmoid _) e x]
      simp only [sigmoidWord_cons, hrest, and_true, List.length_cons]
      by_cases hje : j = e <;> cases imaginary <;>
        simp [hje, Pi.single_apply, iteratedDeriv_succ]
    · simp [hrest, sigmoidWord_cons]

theorem norm_complexIndependentJet_sigmoidCutoff_le (e : Fin N)
    (w : List (ComplexDerivativeSlot N)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖complexIndependentJet w (sigmoidCutoff e) x‖ ≤ M := by
  classical
  obtain ⟨M, hM, hb⟩ := exists_bound_iteratedDeriv_sigmoid w.length
  refine ⟨M, hM, fun x => ?_⟩
  rw [complexIndependentJet_sigmoidCutoff]
  dsimp only
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact hb _
  · simpa using hM

theorem complexIndependentJet_sigmoidCutoff_ne (e : Fin N) (x : ComplexSpace N) :
    complexIndependentJet [(e, false)] (sigmoidCutoff e) x ≠ 0 := by
  classical
  rw [complexIndependentJet_sigmoidCutoff]
  have hw : sigmoidWord e [(e, false)] := by
    intro s hs
    exact List.mem_singleton.mp hs
  simp only [hw, ite_true, List.length_singleton, iteratedDeriv_one, Real.deriv_sigmoid]
  have h0 := Real.sigmoid_pos (x e).re
  have h1 := Real.sigmoid_lt_one (x e).re
  exact_mod_cast (mul_pos h0 (by linarith)).ne'

theorem contDiff_sigmoidCutoff (e : Fin N) : ContDiff ℝ ⊤ (sigmoidCutoff e) := by
  have h : ContDiff ℝ ⊤ (fun x : ComplexSpace N => Real.sigmoid (inputRealPart e x)) :=
    (contDiff_sigmoid.of_le le_top).comp (inputRealPart e).contDiff
  exact Complex.ofRealCLM.contDiff.comp h

end Hilbert16.OrdinaryPacketPackages
