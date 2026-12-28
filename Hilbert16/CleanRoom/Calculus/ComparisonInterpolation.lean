import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationPoint
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.InverseGraph
import Hilbert16.ImplicitRoots.InterpolationFamily
import Hilbert16.ImplicitRoots.InterpolationScheme
/-! # The prescribed composite ordinary jets for broad comparison tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

private theorem realJet_ofReal {f : ℝ → ℝ} {a : ℝ} {r : ℕ}
    (smooth : ContDiffAt ℝ r f a) :
    realJet r (fun t => (f t : ℂ)) a = ((iteratedDeriv r f a : ℝ) : ℂ) := by
  let L : ℝ →L[ℝ] ℂ := Complex.ofRealCLM
  change realJet r (L ∘ f) a = L (iteratedDeriv r f a)
  rw [show realJet r (L ∘ f) = iteratedDeriv r (L ∘ f) by
    simp only [realJet, iteratedDeriv_eq_iterate]]
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left smooth (by exact_mod_cast (le_rfl : r ≤ r))]
  rfl

variable {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {R : PacketRequest m n k b} (T : PacketTest F n b R) (branch : Space (n + k) → Space q)

/-- Append exactly the real unknown branch evaluated on the original
source path, keeping the old independent real reference.
Source: `04-calculus.tex:831–855`. -/
def compositeOldReference (t : ℝ) : Space (n + q) :=
  Fin.append (T.ordinary.real_reference t) (branch (packetRealSourcePath T t))

/-- The input of a broad comparison test uses the real composite jets
and the actual old trial target. The two Taylor estimates certify the
one interpolation error before its finite bumps are chosen.
Source: `04-calculus.tex:695–709,825–855`. -/
def comparisonInterpolationDatum (Q : OrdinaryInterpolationRequest (n + q) (Fin.append b u))
    (z : ℂ) (x : ComplexSpace q) (nonreal : z.im ≠ 0)
    (smooth : ∀ j, ContDiffAt ℝ Q.matchOrder (fun t => compositeOldReference T branch t j) z.re)
    (room : (fun j => (compositeOldReference T branch z.re j : ℂ)) ∈ Q.room.smaller)
    (ordinary : ∀ j, ‖T.ordinary.value z j -
      realTaylor Q.matchOrder (fun t => (T.ordinary.real_reference t j : ℂ)) z.re z.im‖ ≤
        Q.targetError * |z.im| ^ Q.errorOrder)
    (unknown : ‖x - branchTaylor branch T Q.matchOrder z‖ ≤ Q.targetError * |z.im| ^ Q.errorOrder) :
    OrdinaryInterpolationDatum Q where
  anchor := z.re
  height := z.im
  height_ne := nonreal
  jet a j := iteratedDeriv a (fun t => compositeOldReference T branch t j) z.re
  value_room := by simpa only [iteratedDeriv_zero] using room
  target := Fin.append (T.ordinary.value z) x
  target_error := by
    let center : ComplexSpace (n + q) := fun j =>
      realTaylor Q.matchOrder (fun t => (compositeOldReference T branch t j : ℂ)) z.re z.im
    have exactCenter (j : Fin (n + q)) :
        (∑ a ∈ Finset.range (Q.matchOrder + 1), (Complex.I * (z.im : ℂ)) ^ a / (a.factorial : ℂ) *
          ((iteratedDeriv a (fun t => compositeOldReference T branch t j) z.re : ℝ) : ℂ)) =
        center j := by
      unfold center realTaylor
      apply Finset.sum_congr rfl
      intro a ha
      rw [realJet_ofReal ((smooth j).of_le (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)))]
    simp only [exactCenter]
    apply (pi_norm_le_iff_of_nonneg
      (mul_nonneg Q.targetError_nonnegative (pow_nonneg (abs_nonneg z.im) _))).mpr
    intro j
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simpa only [Pi.sub_apply, Fin.append_left, center, compositeOldReference] using ordinary l
    · simpa only [Pi.sub_apply, Fin.append_right, center, compositeOldReference, branchTaylor,
        packetRealSourcePath] using
        (norm_le_pi_norm (x - branchTaylor branch T Q.matchOrder z) l).trans unknown

/-- The fixed-scale interpolation scheme and its controlled families
are chosen before their members. Source: `04-calculus.tex:695–786`. -/
theorem comparisonInterpolationScheme (Q : OrdinaryInterpolationRequest (n + q) (Fin.append b u)) :
    ∃ S : OrdinaryInterpolationScheme Q,
      ∀ (ι : Type) (I : OrdinaryInterpolationFamilyInput S ι), Nonempty (ControlledOrdinaryInterpolants I) := by
  obtain ⟨S⟩ := Packages.ordinary_fixed_jet_interpolation_proof Q
  exact ⟨S, fun _ I => Packages.ordinary_interpolation_controlled_family_proof S I⟩

#print axioms comparisonInterpolationDatum
#print axioms comparisonInterpolationScheme

/-- The prescribed comparison datum is anchored at the actual complex
sample and reads its composite ordinary real jets. Source: `04-calculus.tex:695–709,825–855`. -/
theorem comparisonInterpolationDatum_reads (Q : OrdinaryInterpolationRequest (n + q) (Fin.append b u))
    (z : ℂ) (x : ComplexSpace q) (nonreal : z.im ≠ 0)
    (smooth : ∀ j, ContDiffAt ℝ Q.matchOrder (fun t => compositeOldReference T branch t j) z.re)
    (room : (fun j => (compositeOldReference T branch z.re j : ℂ)) ∈ Q.room.smaller)
    (ordinary : ∀ j, ‖T.ordinary.value z j -
      realTaylor Q.matchOrder (fun t => (T.ordinary.real_reference t j : ℂ)) z.re z.im‖ ≤
        Q.targetError * |z.im| ^ Q.errorOrder)
    (unknown : ‖x - branchTaylor branch T Q.matchOrder z‖ ≤ Q.targetError * |z.im| ^ Q.errorOrder) :
    let datum := comparisonInterpolationDatum T branch Q z x nonreal smooth room ordinary unknown
    interpolationPoint datum = z ∧ datum.anchor = z.re ∧
      datum.target = Fin.append (T.ordinary.value z) x ∧
      ∀ a ≤ Q.matchOrder, ∀ j,
        ((datum.jet a j : ℝ) : ℂ) = realJet a (fun t => (compositeOldReference T branch t j : ℂ)) z.re := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · apply Complex.ext <;>
      simp only [interpolationPoint, comparisonInterpolationDatum, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, one_mul, sub_zero, add_zero, zero_add]
  · intro a ha j
    exact (realJet_ofReal ((smooth j).of_le (by exact_mod_cast ha))).symm

#print axioms comparisonInterpolationDatum_reads

end Hilbert16.CleanRoom
