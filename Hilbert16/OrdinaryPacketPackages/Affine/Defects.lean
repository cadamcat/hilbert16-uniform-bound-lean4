import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Growth
import Hilbert16.OrdinaryPacketPackages.Affine.Jets
import Hilbert16.OrdinaryPacketPackages.Affine.Ordinary
import Hilbert16.PacketCalculus.LiftedDerivatives
/-!
# Defects after an affine change of ordinary inputs

The anti-Cauchy–Riemann defect of a pulled-back evaluation in an independent
slot is the combination, with the real coefficients of the change, of the old
defects in the image slots along the expansions of the word; the defect along
the path is the combination of the old path defects.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {Tag : Type} {n k : ℕ} (L : Space n ≃L[ℝ] Space n)

local notation "Slot" => ComplexDerivativeSlot (n + k)

/-- The coefficient of an image slot index, independent of the real or
imaginary kind. -/
def indexCoeff (j j' : Fin (n + k)) : ℝ := slotCoeff L (j, false) (j', false)

theorem slotCoeff_eq_indexCoeff (j j' : Fin (n + k)) (ι ι' : Bool) :
    slotCoeff L (j, ι) (j', ι') = if ι = ι' then indexCoeff L j j' else 0 := by
  unfold indexCoeff slotCoeff
  by_cases h : ι = ι' <;> simp [h]

theorem expandJet_cons (J : List Slot → ℂ → ℂ) (s : Slot) (w : List Slot) (z : ℂ) :
    expandJet L J (s :: w) z =
      ∑ s' : Slot, ∑ τ : Fin w.length → Slot,
        (slotCoeff L s s' : ℂ) * (wordCoeff L w (List.ofFn τ) : ℂ) * J (s' :: List.ofFn τ) z := by
  unfold expandJet
  change ∑ σ : Fin (w.length + 1) → Slot, _ = _
  rw [sum_fin_succ_pi]
  refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun τ _ => ?_
  simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, wordCoeff_cons]
  push_cast
  ring

theorem expandJet_kind (J : List Slot → ℂ → ℂ) (j : Fin (n + k)) (ι : Bool) (w : List Slot)
    (z : ℂ) :
    expandJet L J ((j, ι) :: w) z =
      ∑ j' : Fin (n + k), ∑ τ : Fin w.length → Slot,
        (indexCoeff L j j' : ℂ) * (wordCoeff L w (List.ofFn τ) : ℂ) *
          J ((j', ι) :: List.ofFn τ) z := by
  rw [expandJet_cons, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Fintype.sum_bool]
  cases ι <;> simp [slotCoeff_eq_indexCoeff]

/-- The independent defect of an expanded jet. -/
theorem expand_defect_independent (J : List Slot → ℂ → ℂ) (j : Fin (n + k)) (w : List Slot)
    (z : ℂ) :
    expandJet L J ((j, true) :: w) z - Complex.I * expandJet L J ((j, false) :: w) z =
      ∑ j' : Fin (n + k), ∑ τ : Fin w.length → Slot,
        (indexCoeff L j j' : ℂ) * (wordCoeff L w (List.ofFn τ) : ℂ) *
          (J ((j', true) :: List.ofFn τ) z - Complex.I * J ((j', false) :: List.ofFn τ) z) := by
  rw [expandJet_kind, expandJet_kind, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  ring

/-- The path defect of an expanded jet. -/
theorem expand_defect_path (J : List Slot → ℂ → ℂ) (w : List Slot) (z : ℂ)
    (hdiff : ∀ σ : Fin w.length → Slot, DifferentiableAt ℝ (J (List.ofFn σ)) z) :
    fderiv ℝ (expandJet L J w) z Complex.I - Complex.I * fderiv ℝ (expandJet L J w) z 1 =
      ∑ σ : Fin w.length → Slot, (wordCoeff L w (List.ofFn σ) : ℂ) *
        (fderiv ℝ (J (List.ofFn σ)) z Complex.I -
          Complex.I * fderiv ℝ (J (List.ofFn σ)) z 1) := by
  have hfun : expandJet L J w = fun z => ∑ σ : Fin w.length → Slot,
      (wordCoeff L w (List.ofFn σ) : ℂ) * J (List.ofFn σ) z := rfl
  have hd : HasFDerivAt (expandJet L J w)
      (∑ σ : Fin w.length → Slot, (wordCoeff L w (List.ofFn σ) : ℂ) •
        fderiv ℝ (J (List.ofFn σ)) z) z := by
    rw [hfun]
    apply HasFDerivAt.fun_sum
    intro σ _
    exact (hdiff σ).hasFDerivAt.const_mul _
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

theorem expandJet_single (J : List Slot → ℂ → ℂ) (s : Slot) (z : ℂ) :
    expandJet L J [s] z = ∑ s' : Slot, (slotCoeff L s s' : ℂ) * J [s'] z := by
  unfold expandJet
  change ∑ σ : Fin 1 → Slot, _ = _
  rw [← (Equiv.funUnique (Fin 1) Slot).symm.sum_comp]
  refine Finset.sum_congr rfl fun s' _ => ?_
  simp [wordCoeff, List.ofFn_succ]

/-- A complex vector annihilated by every column of a real invertible matrix vanishes. -/
theorem eq_zero_of_columns {v : ComplexSpace n}
    (h : ∀ i : Fin n, ∑ i' : Fin n, ((L (Pi.single i 1) i' : ℝ) : ℂ) * v i' = 0) : v = 0 := by
  have hall : ∀ t : Space n, ∑ i' : Fin n, ((L t i' : ℝ) : ℂ) * v i' = 0 := by
    intro t
    have hL : ∀ i', L t i' = ∑ i, t i * L (Pi.single i 1) i' := by
      intro i'
      rw [show L t i' = L.toContinuousLinearMap t i' from rfl, clm_apply_eq_sum]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp only [hL]
    push_cast
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [h i, mul_zero]
  funext i0
  have h0 := hall (L.symm (Pi.single i0 1))
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h0
  rw [Finset.sum_eq_single i0] at h0
  · simpa using h0
  · intro i _ hi
    simp [hi]
  · intro h; exact absurd (Finset.mem_univ i0) h

/-- Some single-slot jet of an expanded jet is nonzero exactly when some old one is. -/
theorem exists_expandJet_single_ne (J : List Slot → ℂ → ℂ) (z : ℂ) :
    (∃ s : Slot, expandJet L J [s] z ≠ 0) ↔ ∃ s : Slot, J [s] z ≠ 0 := by
  constructor
  · rintro ⟨s, hs⟩
    by_contra hall
    push_neg at hall
    apply hs
    rw [expandJet_single]
    exact Finset.sum_eq_zero fun s' _ => by rw [hall s', mul_zero]
  · rintro ⟨s, hs⟩
    by_contra hall
    push_neg at hall
    apply hs
    obtain ⟨j, ι⟩ := s
    refine Fin.addCases (fun i => ?_) (fun jf => ?_) j
    · let v : ComplexSpace n := fun i' => J [(Fin.castAdd k i', ι)] z
      have hv : v = 0 := by
        apply eq_zero_of_columns L
        intro i1
        have h1 := hall (Fin.castAdd k i1, ι)
        rw [expandJet_single, Fintype.sum_prod_type, Fin.sum_univ_add] at h1
        cases ι <;> simpa [slotCoeff, v] using h1
      exact congrFun hv i
    · have h1 := hall (Fin.natAdd n jf, ι)
      rw [expandJet_single, Fintype.sum_prod_type, Fin.sum_univ_add] at h1
      cases ι <;> simpa [slotCoeff, apply_ite (fun x : ℝ => (x : ℂ)), ite_mul] using h1

end Hilbert16.OrdinaryPacketPackages
