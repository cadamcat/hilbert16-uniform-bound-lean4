import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Data.Rat.Defs
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.PowerAnnuli.PowerSlowFormation
/-!
# Charge lists from rate families in a common lattice unit

Rates `dᵢ` are profile state powers; the slow family is the vanishing-rate
subfamily (see `PowerSlowFormation`). The nonvanishing rates become integer
charges `|dᵢ|` in the common rational lattice unit `1/D`, where `D` clears
every denominator. The left/right split by the sign of `dᵢ·κ` is supplied by
the caller as the index set `S`; the two distinguished instances are the
adverse and favorable sets below.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint

variable {n : ℕ}

/-- Common denominator clearing every rate in the family. -/
def chargeDenominator (d : Fin n → ℚ) : ℕ :=
  ∏ j, (d j).den

theorem chargeDenominator_pos (d : Fin n → ℚ) : 0 < chargeDenominator d := by
  unfold chargeDenominator
  apply Finset.prod_pos
  intro j _
  exact (d j).den_pos

/-- The denominator clears each rate to an integer. -/
theorem chargeDenominator_clears (d : Fin n → ℚ) (i : Fin n) :
    ∃ z : ℤ, (chargeDenominator d : ℚ) * d i = z := by
  classical
  have hdvd : (d i).den ∣ chargeDenominator d :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨k, hk⟩ := hdvd
  have hnum : ((d i).den : ℚ) * d i = (d i).num := by
    conv_lhs => arg 2; rw [← (d i).num_div_den]
    field_simp
  refine ⟨(k : ℤ) * (d i).num, ?_⟩
  have hD : (chargeDenominator d : ℚ) = ((d i).den : ℚ) * (k : ℚ) := by
    exact_mod_cast hk
  calc (chargeDenominator d : ℚ) * d i
      = ((d i).den : ℚ) * (k : ℚ) * d i := by rw [hD]
    _ = (k : ℚ) * (((d i).den : ℚ) * d i) := by ring
    _ = (k : ℚ) * ((d i).num : ℚ) := by rw [hnum]
    _ = (((k : ℤ) * (d i).num : ℤ) : ℚ) := by push_cast; ring

/-- Chosen clearing integer for each rate. -/
def chargeClearInt (d : Fin n → ℚ) : Fin n → ℤ :=
  fun j => Classical.choose (chargeDenominator_clears d j)

theorem chargeClearInt_spec (d : Fin n → ℚ) (j : Fin n) :
    (chargeDenominator d : ℚ) * d j = (chargeClearInt d j : ℚ) :=
  Classical.choose_spec (chargeDenominator_clears d j)

/-- Charge list of a nonvanishing-rate subfamily. -/
def chargeListOfFinset (d : Fin n → ℚ) (S : Finset (Fin n))
    (hne : ∀ j ∈ S, d j ≠ 0) : ChargeList where
  count := S.card
  weight := fun k => (chargeClearInt d (S.orderEmbOfFin rfl k)).natAbs
  positive := by
    intro k
    rw [Int.natAbs_pos]
    intro hzero
    have hj := S.orderEmbOfFin_mem rfl k
    have hne_j := hne _ hj
    have hspec := chargeClearInt_spec d (S.orderEmbOfFin rfl k)
    rw [hzero, Int.cast_zero] at hspec
    apply hne_j
    have hD : (chargeDenominator d : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (chargeDenominator_pos d))
    exact (mul_eq_zero.mp hspec).resolve_left hD

/-- Each charge recovers `|d|` in the common unit `1/D`. -/
theorem chargeListOfFinset_spec (d : Fin n → ℚ) (S : Finset (Fin n))
    (hne : ∀ j ∈ S, d j ≠ 0) (k : Fin (chargeListOfFinset d S hne).count) :
    ((chargeListOfFinset d S hne).weight k : ℚ) =
      (chargeDenominator d : ℚ) * |d (S.orderEmbOfFin rfl k)| := by
  have hspec := chargeClearInt_spec d (S.orderEmbOfFin rfl k)
  have hDpos : (0 : ℚ) < (chargeDenominator d : ℚ) := by
    exact_mod_cast chargeDenominator_pos d
  have hweight : ((chargeListOfFinset d S hne).weight k : ℚ) =
      ((((chargeClearInt d (S.orderEmbOfFin rfl k)).natAbs : ℕ)) : ℚ) := rfl
  have hcast : (((((chargeClearInt d (S.orderEmbOfFin rfl k)).natAbs : ℕ))) : ℚ) =
      |(chargeClearInt d (S.orderEmbOfFin rfl k) : ℚ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  calc ((chargeListOfFinset d S hne).weight k : ℚ)
      = |(chargeClearInt d (S.orderEmbOfFin rfl k) : ℚ)| := by
        rw [hweight, hcast]
    _ = (chargeDenominator d : ℚ) * |d (S.orderEmbOfFin rfl k)| := by
        rw [← hspec, abs_mul, abs_of_pos hDpos]

/-- Every charge comes from a nonzero rate in the index set. -/
theorem chargeListOfFinset_mem (d : Fin n → ℚ) (S : Finset (Fin n))
    (hne : ∀ j ∈ S, d j ≠ 0) (k : Fin (chargeListOfFinset d S hne).count) :
    ∃ j ∈ S, d j ≠ 0 ∧
      ((chargeListOfFinset d S hne).weight k : ℚ) =
        (chargeDenominator d : ℚ) * |d j| := by
  refine ⟨S.orderEmbOfFin rfl k, S.orderEmbOfFin_mem rfl k,
    hne _ (S.orderEmbOfFin_mem rfl k), chargeListOfFinset_spec d S hne k⟩

/-- Power pulled back to a charge subfamily (left/right powers). -/
def chargePowerOf (p : Fin n → ℚ) (S : Finset (Fin n)) :
    Fin S.card → ℚ :=
  fun k => p (S.orderEmbOfFin rfl k)

/-- Adverse-rate index set (`dᵢ·κ < 0`). -/
def adverseIndexSet (d : Fin n → ℚ) (κ : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun j => (d j : ℝ) * κ < 0)

/-- Favorable-rate index set (`0 < dᵢ·κ`). -/
def favorableIndexSet (d : Fin n → ℚ) (κ : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun j => 0 < (d j : ℝ) * κ)

theorem adverseIndexSet_nonzero (d : Fin n → ℚ) (κ : ℝ) :
    ∀ j ∈ adverseIndexSet d κ, d j ≠ 0 := by
  intro j hj hzero
  simp only [adverseIndexSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rw [hzero, Rat.cast_zero, zero_mul] at hj
  exact lt_irrefl 0 hj

theorem favorableIndexSet_nonzero (d : Fin n → ℚ) (κ : ℝ) :
    ∀ j ∈ favorableIndexSet d κ, d j ≠ 0 := by
  intro j hj hzero
  simp only [favorableIndexSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rw [hzero, Rat.cast_zero, zero_mul] at hj
  exact lt_irrefl 0 hj

end Hilbert16.PowerAnnuli

#print axioms Hilbert16.PowerAnnuli.chargeDenominator_pos
#print axioms Hilbert16.PowerAnnuli.chargeDenominator_clears
#print axioms Hilbert16.PowerAnnuli.chargeListOfFinset_spec
#print axioms Hilbert16.PowerAnnuli.chargeListOfFinset_mem
