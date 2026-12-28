import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Availability
import Hilbert16.OrdinaryPacketPackages.Affine.Defects
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Jets
import Hilbert16.OrdinaryPacketPackages.Affine.Ordinary
/-!
# Expansions along the inverse change

Expanding jets along the inverse change and then along the change returns the
original jets: the slot coefficient matrices of `L` and `L⁻¹` are inverse.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open Hilbert16.Blueprint

variable {n k : ℕ} (L : Space n ≃L[ℝ] Space n)

local notation "Slot" => ComplexDerivativeSlot (n + k)

theorem indexCoeff_castAdd (i i' : Fin n) :
    indexCoeff (k := k) L (Fin.castAdd k i) (Fin.castAdd k i') = L (Pi.single i 1) i' := by
  simp [indexCoeff, slotCoeff]

theorem indexCoeff_castAdd_natAdd (i : Fin n) (j : Fin k) :
    indexCoeff (k := k) L (Fin.castAdd k i) (Fin.natAdd n j) = 0 := by
  simp [indexCoeff, slotCoeff]

theorem indexCoeff_natAdd_castAdd (j : Fin k) (i : Fin n) :
    indexCoeff (k := k) L (Fin.natAdd n j) (Fin.castAdd k i) = 0 := by
  simp [indexCoeff, slotCoeff]

theorem indexCoeff_natAdd (j j' : Fin k) :
    indexCoeff (k := k) L (Fin.natAdd n j) (Fin.natAdd n j') = if j = j' then 1 else 0 := by
  simp [indexCoeff, slotCoeff]

theorem indexCoeff_comp (j j'' : Fin (n + k)) :
    ∑ j' : Fin (n + k), indexCoeff L j j' * indexCoeff L.symm j' j'' =
      if j = j'' then 1 else 0 := by
  rw [Fin.sum_univ_add]
  refine Fin.addCases (fun i => ?_) (fun jf => ?_) j <;>
    refine Fin.addCases (fun i'' => ?_) (fun jf'' => ?_) j''
  · simp only [indexCoeff_castAdd, indexCoeff_castAdd_natAdd, mul_zero, Finset.sum_const_zero,
      add_zero]
    have h := clm_apply_eq_sum L.symm.toContinuousLinearMap (L (Pi.single i 1)) i''
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h
    rw [Finset.sum_congr rfl fun i' _ => mul_comm _ _, ← h]
    by_cases hii : i = i''
    · subst hii; simp
    · rw [if_neg (fun h => hii (Fin.castAdd_injective _ _ h))]
      simp [Pi.single_apply, Ne.symm hii]
  · simp only [indexCoeff_castAdd, indexCoeff_castAdd_natAdd, indexCoeff_natAdd_castAdd,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [if_neg (castAdd_ne_natAdd i jf'')]
  · simp only [indexCoeff_natAdd_castAdd, indexCoeff_castAdd_natAdd, indexCoeff_natAdd,
      zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
    rw [if_neg (castAdd_ne_natAdd i'' jf).symm]
  · simp only [indexCoeff_natAdd_castAdd, indexCoeff_natAdd, zero_mul, Finset.sum_const_zero,
      zero_add, mul_ite, mul_one, mul_zero]
    by_cases hjj : jf = jf''
    · subst hjj; simp
    · rw [if_neg (fun h => hjj (Fin.natAdd_injective _ _ h))]
      simp [hjj]

theorem slotCoeff_comp (s s'' : Slot) :
    ∑ s' : Slot, (slotCoeff L s s' : ℂ) * (slotCoeff L.symm s' s'' : ℂ) =
      if s = s'' then 1 else 0 := by
  obtain ⟨j, ι⟩ := s
  obtain ⟨j'', ι''⟩ := s''
  rw [Fintype.sum_prod_type]
  simp only [slotCoeff_eq_indexCoeff]
  have hsum : ∀ ι' : Bool, ∑ j' : Fin (n + k),
      ((if ι = ι' then indexCoeff L j j' else 0 : ℝ) : ℂ) *
        ((if ι' = ι'' then indexCoeff L.symm j' j'' else 0 : ℝ) : ℂ) =
      if ι = ι' ∧ ι' = ι'' then ((if j = j'' then 1 else 0 : ℝ) : ℂ) else 0 := by
    intro ι'
    by_cases h1 : ι = ι'
    · by_cases h2 : ι' = ι''
      · rw [if_pos ⟨h1, h2⟩, ← indexCoeff_comp L j j'']
        push_cast
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [if_pos h1, if_pos h2]
      · rw [if_neg (fun h => h2 h.2)]
        exact Finset.sum_eq_zero fun j' _ => by rw [if_neg h2]; simp
    · rw [if_neg (fun h => h1 h.1)]
      exact Finset.sum_eq_zero fun j' _ => by rw [if_neg h1]; simp
  rw [Finset.sum_comm, Finset.sum_congr rfl fun ι' _ => hsum ι', Fintype.sum_bool]
  by_cases hι : ι = ι'' <;> by_cases hj : j = j'' <;> cases ι <;> cases ι'' <;>
    simp_all [Prod.ext_iff]

theorem expandJet_cons' (J : List Slot → ℂ → ℂ) (s : Slot) (w : List Slot) (z : ℂ) :
    expandJet L J (s :: w) z =
      ∑ s' : Slot, (slotCoeff L s s' : ℂ) * expandJet L (fun v => J (s' :: v)) w z := by
  rw [expandJet_cons]
  refine Finset.sum_congr rfl fun s' _ => ?_
  unfold expandJet
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  ring

theorem expandJet_linear (a : Slot → ℂ) (K : Slot → List Slot → ℂ → ℂ) (w : List Slot) (z : ℂ) :
    expandJet L (fun v z => ∑ s, a s * K s v z) w z = ∑ s, a s * expandJet L (K s) w z := by
  unfold expandJet
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun s _ => ?_
  ring

/-- Expanding along the inverse change and then along the change is the identity. -/
theorem expandJet_expandJet_symm (J : List Slot → ℂ → ℂ) (w : List Slot) (z : ℂ) :
    expandJet L (expandJet L.symm J) w z = J w z := by
  induction w generalizing J with
  | nil => simp
  | cons s w ih =>
    rw [expandJet_cons' L]
    have hinner : ∀ s' : Slot, (fun v => expandJet L.symm J (s' :: v)) =
        fun v z => ∑ s'' : Slot, (slotCoeff L.symm s' s'' : ℂ) *
          expandJet L.symm (fun u => J (s'' :: u)) v z :=
      fun s' => funext fun v => funext fun z => expandJet_cons' L.symm J s' v z
    simp only [hinner, expandJet_linear, ih]
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, slotCoeff_comp]
    simp

end Hilbert16.OrdinaryPacketPackages
