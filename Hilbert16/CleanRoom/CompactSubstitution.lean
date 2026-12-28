import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.SmoothJetNorm
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.PolynomialSubstitutionJets
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TupleJetBounds
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.AnalyticRange
import Hilbert16.CleanRoom.IndependentRemainder
/-! # A compact bound for the independent jets of all colored coefficients -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Filter Set Hilbert16.Blueprint Hilbert16.AnalyticOperations
open scoped Topology ContDiff

variable {s d : ℕ} {U D : Set (ComplexSpace s)} {f : ComplexSpace s → ℂ}

/-- All orders through r of a finite family of real analytic
functions have a single bound on the selected compact set.
Source: `04-calculus.tex:632–652`. -/
theorem finite_operator_bound {ι : Type} [Fintype ι] (g : ι → ComplexSpace s → ℂ)
    (compact : IsCompact D) (hol : ∀ i, AnalyticOnNhd ℝ (g i) D) (r : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ i, ∀ a ≤ r, ∀ x ∈ D, ‖iteratedFDeriv ℝ a (g i) x‖ ≤ B := by
  let G := fun x (i : ι × Fin (r+1)) => ‖iteratedFDeriv ℝ i.2.val (g i.1) x‖
  have continuous : ContinuousOn G D :=
    continuousOn_pi.mpr fun i => ((hol i.1).iteratedFDeriv _).continuousOn.norm
  obtain ⟨B,hB⟩ := compact.exists_bound_of_continuousOn continuous
  refine ⟨max B 1,by positivity,?_⟩
  intro i a ha x hx
  simpa [G] using (norm_le_pi_norm (G x) (i,⟨a,by omega⟩)).trans
    ((hB x hx).trans (le_max_left B 1))

/-- The order through which input coordinates are controlled
is also sufficient for the independent derivative of the
composition. Source: `04-calculus.tex:95–109,632–652`. -/
theorem compact_composition {ι : Type} [Fintype ι] (g : ι → ComplexSpace s → ℂ)
    (op : IsOpen U) (hol : ∀ i, AnalyticOnNhd ℝ (g i) U)
    (compact : IsCompact D) (sub : D ⊆ U) {C : ℝ} (large : 1 ≤ C) (r d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (Y : ComplexSpace d → ComplexSpace s)
      {V : Set (ComplexSpace d)} {x : ComplexSpace d}, IsOpen V → x ∈ V →
      ContDiffOn ℝ (⊤ : ℕ∞) Y V → MapsTo Y V U → Y x ∈ D →
      (∀ j, ∀ w : List (ComplexDerivativeSlot d), 1 ≤ w.length → w.length ≤ r →
        ‖complexIndependentJet w (fun z => Y z j) x‖ ≤ C) →
      ∀ i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
        ‖complexIndependentJet w (g i ∘ Y) x‖ ≤ B := by
  obtain ⟨M,pos,bound⟩ := finite_operator_bound g compact (fun i => (hol i).mono sub) r
  let L : ℝ := max 1 (2 * d * C)
  have pl : 1 ≤ L := le_max_left _ _
  refine ⟨r.factorial * M * L ^ r,by have := zero_lt_one.trans_le pl; positivity,?_⟩
  intro Y V x openV mem sm inside range jets i w size
  have outer : ContDiffOn ℝ (⊤ : ℕ∞) (g i) U := (hol i).contDiffOn_of_completeSpace
  have a : ∀ q : ℕ, q ≤ w.length →
      ‖iteratedFDerivWithin ℝ q (g i) U (Y x)‖ ≤ M := by
    intro q le
    rw [iteratedFDerivWithin_of_isOpen _ op (inside mem)]
    exact bound i q (le.trans size) _ range
  have b : ∀ q : ℕ, 1 ≤ q → q ≤ w.length →
      ‖iteratedFDerivWithin ℝ q Y V x‖ ≤ L ^ q := by
    intro q lo hi
    rw [iteratedFDerivWithin_of_isOpen _ openV mem]
    have h := norm_iteratedFDeriv_tuple_le_coordinate_jets openV sm mem q
      (zero_le_one.trans large) (fun j color => jets j (List.ofFn color)
        (by simpa using lo) (by simpa using hi.trans size))
    apply h.trans
    have pow : C ≤ C ^ q := by simpa using pow_le_pow_right₀ large lo
    exact (mul_le_mul_of_nonneg_left pow (by positivity : 0 ≤ (2 * (d : ℝ)) ^ q)).trans
      ((mul_pow _ _ _).symm.le.trans (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _))
  have final := norm_iteratedFDerivWithin_comp_le
    (outer.of_le (by simp : (w.length : ℕ∞ω) ≤ (⊤ : ℕ∞)))
    (sm.of_le (by simp : (w.length : ℕ∞ω) ≤ (⊤ : ℕ∞))) le_rfl
    op.uniqueDiffOn openV.uniqueDiffOn inside mem a b
  rw [iteratedFDerivWithin_of_isOpen _ openV mem] at final
  apply (Hilbert16.AdditiveA.complexIndependentJet_norm_le_iteratedFDeriv
    openV (outer.comp sm inside) mem w).trans
  exact final.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le size) pos.le)
    (pow_le_pow_right₀ pl size) (by have := zero_lt_one.trans_le pl; positivity) (by positivity))

#print axioms finite_operator_bound
#print axioms compact_composition

end Hilbert16.CleanRoom.Calculation
