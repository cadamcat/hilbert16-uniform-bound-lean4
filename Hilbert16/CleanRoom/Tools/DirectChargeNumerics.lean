import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.ChargeRows
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.Shift
import Hilbert16.CleanRoom.WidthLowerOrder
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.Retest.PrefixSupport
/-! # Charging the two factors of a promoted simple zero

The original distinguished scalar is a bounded regular multiplier
of the old leading monomial times the strict promoted monomial.
Both monomials, and every triangular row charged by their inverses,
are moderate at the size of that scalar.
Source: `05-elimination.tex:120–175,283–306,452–461,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Factors

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m M k K : ℕ} {F : FlagSignature m k} {G : FlagSignature M K}
  {a : ℕ → Space m} {ρ : ℕ → ℝ} {γ β : Space m}

/-- Each of two monomial factors in a positive selected product is
moderate when the regular multiplier is bounded above. -/
theorem moderate_product_factors (u : ℕ → ℝ) {C : ℝ} (hC : 0 < C)
    (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (upper : ∀ᶠ i in atTop, u i ≤ C ∧ exponential γ (a i) ≤ 1 ∧ exponential β (a i) ≤ 1)
    (fact : ∀ᶠ i in atTop, ρ i ≤ u i * exponential γ (a i) * exponential β (a i)) :
    moderate γ a ρ ∧ moderate β a ρ := by
  have low : ∀ᶠ i in atTop, ρ i ^ 2 ≤ exponential γ (a i) ∧ ρ i ^ 2 ≤ exponential β (a i) := by
    filter_upwards [unit,upper,fact,lim.eventually (gt_mem_nhds (one_div_pos.mpr hC))]
      with i hi hu hf small
    have g := exponential_pos γ (a i)
    have b := exponential_pos β (a i)
    have base := hf.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu.1 g.le) b.le)
    have gLower : ρ i ≤ C * exponential γ (a i) := base.trans
      (mul_le_of_le_one_right (mul_nonneg hC.le g.le) hu.2.2)
    have bLower : ρ i ≤ C * exponential β (a i) := by
      calc
        ρ i ≤ C * exponential γ (a i) * exponential β (a i) := base
        _ = (C * exponential β (a i)) * exponential γ (a i) := by ring
        _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hC.le b.le) hu.2.1
    have paid : ρ i * C ≤ 1 := (lt_div_iff₀ hC).mp small |>.le
    constructor
    · rw [sq]
      exact (mul_le_mul_of_nonneg_left gLower hi.1.le).trans (by
        rw [← mul_assoc]
        exact mul_le_of_le_one_left g.le paid)
    · rw [sq]
      exact (mul_le_mul_of_nonneg_left bLower hi.1.le).trans (by
        rw [← mul_assoc]
        exact mul_le_of_le_one_left b.le paid)
  constructor
  · refine ⟨2,?_⟩
    filter_upwards [unit,upper,low] with i hi hu hl
    exact ⟨hl.1,(pow_le_one₀ hi.1.le hi.2).trans ((one_le_inv₀ (exponential_pos _ _)).mpr hu.2.1)⟩
  · refine ⟨2,?_⟩
    filter_upwards [unit,upper,low] with i hi hu hl
    exact ⟨hl.2,(pow_le_one₀ hi.1.le hi.2).trans ((one_le_inv₀ (exponential_pos _ _)).mpr hu.2.2)⟩

/-- Exposing a named nonnegative monomial in a division can only
reduce its inverse charge. Any row charged by the net negative
exponent is also moderate. -/
theorem costs_of_divided (A : FlagSequence G) (same : m = M)
    (read : ∀ i j, a i j = A.scale i (Fin.cast same j))
    (units : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (paid : moderate γ a ρ) (ν : Space m) (nonneg : 0 ≤ exponentOfCoordinates m ν) :
    ∀ c ∈ costs F (ν-γ), moderate c a ρ := by
  intro c hc
  by_cases negative : exponentOfCoordinates m (ν-γ) < 0
  · rw [costs,if_pos negative] at hc
    have pos : 0 ≤ exponentOfCoordinates m (-(ν-γ)) := by rw [negate_order]; exact neg_nonneg.mpr negative.le
    obtain ⟨N,old⟩ := paid
    have lower : ∀ᶠ i in atTop, ρ i ^ N ≤ exponential (-(ν-γ)) (a i) := by
      filter_upwards [old,exponential_le_one_at A same read nonneg] with i hi small
      have eq : -(ν-γ) = γ + -ν := by abel
      rw [eq,exponential_add,exponential_neg]
      exact hi.1.trans (le_mul_of_one_le_right (exponential_pos _ _).le
        ((one_le_inv₀ (exponential_pos _ _)).mpr small))
    have new := moderate_of_lower A same read units pos lower
    rcases List.mem_cons.mp hc with rfl | row
    · exact new
    · have net : moderate (ν-γ) a ρ := by simpa only [neg_neg] using new.neg
      exact net.rows A same read row
  · simp [costs,negative] at hc

#print axioms moderate_product_factors
#print axioms costs_of_divided

end Hilbert16.CleanRoom.Factors
