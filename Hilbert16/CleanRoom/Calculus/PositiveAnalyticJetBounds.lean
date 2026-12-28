import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.SmoothJetNorm
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawTaylorRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TupleJetBounds
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwning
/-! # Derivatives of the operation along a tuple with bounded jets

Every normalized coordinate derivative of the analytic operation, composed with a tuple whose
independent jets are bounded and whose value lies in a closed ball inside the domain, has
bounded independent jets up to a fixed order. The constant depends only on the ball, the
orders and the bound of the tuple's jets.
Source: `04-calculus.tex:288–306,632–647`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Metric Hilbert16.Blueprint Hilbert16.AnalyticOperations
open Hilbert16.AnalyticOperations.ArgumentTaylor
open scoped BigOperators

variable {s : ℕ}

/-- Every real derivative of an analytic function up to a fixed order is bounded on a closed
ball inside its open domain. -/
theorem exists_iteratedFDeriv_bound {U : Set (ComplexSpace s)} (hU : IsOpen U)
    {h : ComplexSpace s → ℂ} (hh : AnalyticOnNhd ℂ h U) {y₀ : ComplexSpace s} {ρ : ℝ}
    (ball : closedBall y₀ ρ ⊆ U) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ r, ∀ z ∈ closedBall y₀ ρ, ‖iteratedFDeriv ℝ i h z‖ ≤ C := by
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) h U :=
    AnalyticOnNhd.contDiffOn_of_completeSpace (AnalyticOnNhd.restrictScalars (𝕜 := ℝ) hh)
  have hcont : ∀ i ≤ r, ContinuousOn (fun z => ‖iteratedFDeriv ℝ i h z‖) (closedBall y₀ ρ) := by
    intro i hi
    have hc := hsmooth.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top)
      hU.uniqueDiffOn
    refine (continuous_norm.comp_continuousOn (hc.mono ball)).congr ?_
    intro z hz
    simp only [Function.comp_apply]
    rw [iteratedFDerivWithin_of_isOpen i hU (ball hz)]
  have hbound : ∀ i ≤ r, ∃ C : ℝ, ∀ z ∈ closedBall y₀ ρ, ‖iteratedFDeriv ℝ i h z‖ ≤ C := by
    intro i hi
    obtain ⟨C, hC⟩ := (isCompact_closedBall y₀ ρ).exists_bound_of_continuousOn (hcont i hi)
    exact ⟨C, fun z hz => (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hC z hz))⟩
  choose C hC using hbound
  refine ⟨∑ i ∈ Finset.range (r + 1), |if h : i ≤ r then C i h else 0|, by positivity, ?_⟩
  intro i hi z hz
  have hmem : i ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
  calc ‖iteratedFDeriv ℝ i h z‖ ≤ C i hi := hC i hi z hz
    _ ≤ |if h : i ≤ r then C i h else 0| := by rw [dif_pos hi]; exact le_abs_self _
    _ ≤ _ := Finset.single_le_sum (f := fun i => |if h : i ≤ r then C i h else 0|)
        (fun _ _ => abs_nonneg _) hmem

/-- **Coefficient jets along a bounded tuple.** For each order and each bound `M` of the
tuple's independent jets, all normalized coordinate derivatives of the operation below the
Taylor depth have independent jets bounded by one constant at every point where the tuple
lies in the closed ball.
Source: `04-calculus.tex:288–306,632–647`. -/
theorem exists_coefficient_jet_bound {U : Set (ComplexSpace s)} (hU : IsOpen U)
    {f : ComplexSpace s → ℂ} (hf : AnalyticOnNhd ℂ f U) {y₀ : ComplexSpace s} {ρ : ℝ}
    (ball : closedBall y₀ ρ ⊆ U) (N r d : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (g : ComplexSpace d → ComplexSpace s) (V : Set (ComplexSpace d))
      (x : ComplexSpace d), IsOpen V → x ∈ V → (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x i) V) →
      MapsTo g V U → g x ∈ closedBall y₀ ρ →
      (∀ i (w : List (ComplexDerivativeSlot d)), 1 ≤ w.length → w.length ≤ r →
        ‖complexIndependentJet w (fun x => g x i) x‖ ≤ M) →
      ∀ p < N, ∀ color : Fin p → Fin s, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
        ‖complexIndependentJet w (fun x => (1 / (p.factorial : ℂ)) *
          analyticCoordinateJet (List.ofFn color) f (g x)) x‖ ≤ K := by
  classical
  let h (p : ℕ) (color : Fin p → Fin s) : ComplexSpace s → ℂ :=
    fun z => (1 / (p.factorial : ℂ)) * analyticCoordinateJet (List.ofFn color) f z
  have hh : ∀ p (color : Fin p → Fin s), AnalyticOnNhd ℂ (h p color) U := fun p color =>
    fun z hz => analyticAt_const.mul (analyticCoordinateJet_on (List.ofFn color) hf z hz)
  have hbound : ∀ p (color : Fin p → Fin s), ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ r,
      ∀ z ∈ closedBall y₀ ρ, ‖iteratedFDeriv ℝ i (h p color) z‖ ≤ C := fun p color =>
    exists_iteratedFDeriv_bound hU (hh p color) ball r
  choose C hC0 hC using hbound
  let Cmax : ℝ := ∑ p : Fin N, ∑ color : Fin p.val → Fin s, C p.val color
  have hCmax : ∀ p < N, ∀ color : Fin p → Fin s, C p color ≤ Cmax := by
    intro p hp color
    have h1 : C p color ≤ ∑ color : Fin p → Fin s, C p color :=
      Finset.single_le_sum (f := fun c => C p c) (fun c _ => hC0 p c) (Finset.mem_univ color)
    have h2 : ∑ color : Fin p → Fin s, C p color ≤ Cmax :=
      Finset.single_le_sum (f := fun q : Fin N => ∑ color : Fin q.val → Fin s, C q.val color)
        (fun q _ => Finset.sum_nonneg fun c _ => hC0 q.val c) (Finset.mem_univ ⟨p, hp⟩)
    exact h1.trans h2
  have hCmax0 : 0 ≤ Cmax := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun c _ => hC0 p.val c
  let D : ℝ := max 1 (2 * (d : ℝ)) * max 1 M
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  refine ⟨(r.factorial : ℝ) * Cmax * D ^ r, by positivity, ?_⟩
  intro g V x hV hx hg hgU hgx hjets p hp color w hw
  have hgs : ContDiffOn ℝ (⊤ : ℕ∞) g V := contDiffOn_pi.mpr hg
  have hhs : ContDiffOn ℝ (⊤ : ℕ∞) (h p color) U :=
    AnalyticOnNhd.contDiffOn_of_completeSpace (AnalyticOnNhd.restrictScalars (𝕜 := ℝ) (hh p color))
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (h p color ∘ g) V := hhs.comp hgs hgU
  refine (Hilbert16.AdditiveA.complexIndependentJet_norm_le_iteratedFDeriv hV hcomp hx w).trans ?_
  have hCi : ∀ i ≤ w.length, ‖iteratedFDerivWithin ℝ i (h p color) U (g x)‖ ≤ Cmax := by
    intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hU (hgU hx)]
    exact (hC p color i (hi.trans hw) (g x) hgx).trans (hCmax p hp color)
  have hDi : ∀ i, 1 ≤ i → i ≤ w.length → ‖iteratedFDerivWithin ℝ i g V x‖ ≤ D ^ i := by
    intro i hi1 hi
    rw [iteratedFDerivWithin_of_isOpen i hV hx]
    have htuple := norm_iteratedFDeriv_tuple_le_coordinate_jets hV hgs hx i hM
      (fun j color => hjets j (List.ofFn color) (by simpa using hi1)
        (by simpa using hi.trans hw))
    refine htuple.trans ?_
    calc (2 * (d : ℝ)) ^ i * M ≤ (max 1 (2 * (d : ℝ))) ^ i * (max 1 M) ^ i :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (le_max_right _ _) i)
            ((le_max_right 1 M).trans (le_self_pow₀ (le_max_left _ _) (by omega))) hM
            (by positivity)
      _ = D ^ i := (mul_pow _ _ _).symm
  have hfdb := norm_iteratedFDerivWithin_comp_le hhs hgs (by exact_mod_cast le_top)
    hU.uniqueDiffOn hV.uniqueDiffOn hgU hx hCi hDi
  rw [iteratedFDerivWithin_of_isOpen w.length hV hx] at hfdb
  refine hfdb.trans ?_
  have hfac : (w.length.factorial : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_le hw
  have hpow : D ^ w.length ≤ D ^ r := pow_le_pow_right₀ hD1 hw
  calc (w.length.factorial : ℝ) * Cmax * D ^ w.length ≤ (r.factorial : ℝ) * Cmax * D ^ r := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hfac hCmax0) hpow (by positivity)
          (by positivity)

#print axioms exists_iteratedFDeriv_bound
#print axioms exists_coefficient_jet_bound

end Hilbert16.CleanRoom.PositiveAnalytic
