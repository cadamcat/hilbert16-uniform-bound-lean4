import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.HitLogJets
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.CleanRoom.ReverseWords
import Hilbert16.EliminationCharts.ReplayAtoms
import Hilbert16.EliminationNumerics.MonomialTools
/-! # Logarithmic losses in a differentiated exponential

In the chain rule for an exponential use its value at the
actual input as the bound for all the outer derivatives. It
cancels the divisor exactly. The remaining factors have only
the logarithmic loss of the specified finite jet.
Source: `05-elimination.tex:120–131,156–173,264–281,283–306`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology ContDiff Nat
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts Hilbert16.EliminationNumerics

variable {n : ℕ} {f : Space n → ℝ} {S : ℕ → Set (Space n)} {w : ℕ → ℝ}

theorem LogJetBound.relative_jet (word : List (Fin n)) (jets : LogJetBound S w word.length f)
    {U : Set (Space n)} (op : IsOpen U) (smooth : AnalyticOnNhd ℝ f U)
    (inside : ∀ᶠ i in atTop, S i ⊆ U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∀ᶠ i in atTop, ∀ x ∈ S i,
      |ambientJet word (Real.exp ∘ f) x / Real.exp (f x)| ≤ K * (1 + |Real.log (w i)|) ^ N := by
  obtain ⟨K, hK, N, bound⟩ := jets
  let k := word.length
  have sm : ContDiffOn ℝ ⊤ f U := fun x hx => (smooth x hx).contDiffAt.contDiffWithinAt
  refine ⟨k ! * (K + 1) ^ k, by positivity, N * k, ?_⟩
  filter_upwards [inside, bound] with i hi hb x hx
  let L := 1 + |Real.log (w i)|
  let D := (K + 1) * L ^ N
  have one : 1 ≤ L := le_add_of_nonneg_right (abs_nonneg _)
  have pay : 1 ≤ D :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hK) (one_le_pow₀ one)
  have hs : ∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDerivWithin ℝ j f U x‖ ≤ D ^ j := by
    intro j lo high
    rw [iteratedFDerivWithin_of_isOpen _ op (hi hx)]
    exact (hb x hx j lo high).trans
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le)
        (pow_nonneg (zero_le_one.trans one) N)).trans (le_self_pow₀ pay (by omega)))
  have cmp := norm_iteratedFDerivWithin_comp_le (g := Real.exp) (f := f) (n := k)
    (N := ⊤) Real.contDiff_exp.contDiffOn sm (by simp) uniqueDiffOn_univ op.uniqueDiffOn
    (mapsTo_univ _ _) (hi hx) (C := Real.exp (f x)) (fun j _ => by
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_exp]) hs
  rw [iteratedFDerivWithin_of_isOpen _ op (hi hx)] at cmp
  have analytic : AnalyticAt ℝ (Real.exp ∘ f) x := (smooth x (hi hx)).rexp
  have jet := norm_iteratedFDeriv_ambientJet_le analytic word 0
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.zero_add] at jet
  rw [abs_div, abs_of_pos (Real.exp_pos _), div_le_iff₀ (Real.exp_pos _)]
  refine jet.trans (cmp.trans_eq ?_)
  rw [pow_mul]
  unfold D L
  rw [mul_pow]
  ring

#print axioms LogJetBound.relative_jet

end Hilbert16.CleanRoom
