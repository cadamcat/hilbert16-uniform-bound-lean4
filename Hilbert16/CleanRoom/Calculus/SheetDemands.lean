import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.RateDemands
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.ServedTransitions
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The sheets of the graph pay the demands

The real derivative of the equations in the unknowns is within one half of an isomorphism. Its complex linear part differs
from it by the anti-Cauchy–Riemann derivatives, which are small; so the complex Jacobian has a positive lower bound, which
depends on the isomorphism alone. Bounded derivatives of the outer sheet and exponentially small derivatives of the
difference of two sheets pay the remaining demands on the sheets.
Source: `04-calculus.tex:210–220,839–869,889–925,943–996`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology Matrix

/-! ### A lower bound of a determinant -/

theorem det_lower {q : ℕ} (W : Matrix (Fin q) (Fin q) ℂ) {K : ℝ} (K0 : 0 < K) (h : ∀ v : Fin q → ℂ, ‖v‖ ≤ K * ‖W *ᵥ v‖) :
    ((q.factorial : ℝ) * K ^ q)⁻¹ ≤ ‖W.det‖ := by
  have nz : W.det ≠ 0 := fun z => by
    obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
    have := h v
    rw [hv, norm_zero, mul_zero] at this
    exact v0 (norm_le_zero_iff.mp this)
  have unit : IsUnit W.det := isUnit_iff_ne_zero.mpr nz
  have entry (i l : Fin q) : ‖W⁻¹ i l‖ ≤ K := by
    have e : W *ᵥ (W⁻¹ *ᵥ Pi.single l 1) = Pi.single l 1 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ unit, Matrix.one_mulVec]
    have one : ‖(Pi.single l 1 : Fin q → ℂ)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun c => ?_
      by_cases hc : c = l
      · subst hc
        simp
      · simp [Pi.single_eq_of_ne hc]
    have := h (W⁻¹ *ᵥ Pi.single l 1)
    rw [e] at this
    have at' : (W⁻¹ *ᵥ Pi.single l 1) i = W⁻¹ i l := by
      rw [Matrix.mulVec_single_one]
      rfl
    rw [← at']
    exact (norm_le_pi_norm _ i).trans (this.trans (mul_le_of_le_one_right K0.le one))
  have upper : ‖W⁻¹.det‖ ≤ (q.factorial : ℝ) * K ^ q := by
    let size : AbsoluteValue ℂ ℝ :=
      { toFun := norm, map_mul' := norm_mul, nonneg' := norm_nonneg, eq_zero' := fun _ => norm_eq_zero, add_le' := norm_add_le }
    have : size W⁻¹.det ≤ _ := Matrix.det_le (A := W⁻¹) (abv := size) (x := K) entry
    change ‖W⁻¹.det‖ ≤ _ at this
    simpa [nsmul_eq_mul] using this
  have prod : ‖W.det‖ * ‖W⁻¹.det‖ = 1 := by
    rw [← norm_mul, ← Matrix.det_mul, Matrix.mul_nonsing_inv _ unit, Matrix.det_one, norm_one]
  have pos : (0 : ℝ) < (q.factorial : ℝ) * K ^ q := by positivity
  rw [inv_le_iff_one_le_mul₀ pos, ← prod]
  exact mul_le_mul_of_nonneg_left upper (norm_nonneg _)

/-! ### The complex part of a real derivative -/

section Complex

variable {q e : ℕ}

/-- The matrix of the complex derivatives in chosen coordinates. -/
def complexPart (c : Fin q → Fin e) (f : ComplexSpace e → ComplexSpace q) (x : ComplexSpace e) : Matrix (Fin q) (Fin q) ℂ :=
  fun r l => wirt (c l) (fun x => f x r) x

theorem slot_component {f : ComplexSpace e → ComplexSpace q} {x : ComplexSpace e} (diff : DifferentiableAt ℝ f x) (r : Fin q)
    (s : ComplexDerivativeSlot e) : slotD s (fun x => f x r) x = fderiv ℝ f x (Pi.single s.1 (if s.2 then Complex.I else 1)) r := by
  have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℂ) r).hasFDerivAt.comp x diff.hasFDerivAt).fderiv
  change fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℂ) r) ∘ f) x _ = _
  rw [this]
  rfl

/-- A real derivative in the chosen coordinates is its complex part and its conjugate part.
Source: `04-calculus.tex:943–966`. -/
theorem derivative_split {c : Fin q → Fin e} {f : ComplexSpace e → ComplexSpace q} {x : ComplexSpace e} (diff : DifferentiableAt ℝ f x)
    {ι : ComplexSpace q →L[ℝ] ComplexSpace e} (coordinates : ∀ v, ι v = ∑ l, Pi.single (c l) (v l)) (v : ComplexSpace q) (r : Fin q) :
    fderiv ℝ f x (ι v) r = (complexPart c f x *ᵥ v) r + ∑ l, wirtBar (c l) (fun x => f x r) x * (starRingEnd ℂ) (v l) := by
  have one (l : Fin q) : (Pi.single (c l) (v l) : ComplexSpace e) =
      (v l).re • (Pi.single (c l) (1 : ℂ) : ComplexSpace e) + (v l).im • (Pi.single (c l) Complex.I : ComplexSpace e) := by
    funext i
    by_cases h : i = c l
    · subst h
      simp only [Pi.single_eq_same, Pi.add_apply, Pi.smul_apply, Complex.real_smul, mul_one]
      exact (Complex.re_add_im (v l)).symm
    · simp [Pi.single_eq_of_ne h]
  rw [coordinates, map_sum, Finset.sum_apply]
  change _ = ∑ l, complexPart c f x r l * v l + _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [one, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, Complex.real_smul]
  have h0 := slot_component diff r (c l, false)
  have h1 := slot_component diff r (c l, true)
  simp only [Bool.false_eq_true, ite_false, ite_true] at h0 h1
  rw [← h0, ← h1]
  have re : ((v l).re : ℂ) = (1 / 2) * (v l + (starRingEnd ℂ) (v l)) := by
    rw [Complex.add_conj]
    push_cast
    ring
  have im : ((v l).im : ℂ) = -(Complex.I / 2) * (v l - (starRingEnd ℂ) (v l)) := by
    rw [Complex.sub_conj]
    push_cast
    linear_combination ((v l).im : ℂ) * Complex.I_sq
  rw [re, im]
  unfold complexPart wirt wirtBar
  ring

/-- The complex part is invertible with a bound when the real derivative is close to an isomorphism and the conjugate part
is small. Source: `04-calculus.tex:839–869,943–977`. -/
theorem complexPart_lower {c : Fin q → Fin e} {f : ComplexSpace e → ComplexSpace q} {x : ComplexSpace e} (diff : DifferentiableAt ℝ f x)
    {ι : ComplexSpace q →L[ℝ] ComplexSpace e} (coordinates : ∀ v, ι v = ∑ l, Pi.single (c l) (v l))
    (J : ComplexSpace q ≃L[ℝ] ComplexSpace q)
    (margin : ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - J.symm.toContinuousLinearMap.comp ((fderiv ℝ f x).comp ι)‖ ≤ 1 / 2)
    {η : ℝ} (η0 : 0 ≤ η) (anti : ∀ r l, ‖wirtBar (c l) (fun x => f x r) x‖ ≤ η)
    (small : ‖J.symm.toContinuousLinearMap‖ * (q * η) ≤ 1 / 4) (v : ComplexSpace q) :
    ‖v‖ ≤ (4 * ‖J.symm.toContinuousLinearMap‖ + 1) * ‖complexPart c f x *ᵥ v‖ := by
  let j := J.symm.toContinuousLinearMap
  let w : ComplexSpace q := fun r => ∑ l, wirtBar (c l) (fun x => f x r) x * (starRingEnd ℂ) (v l)
  have split : fderiv ℝ f x (ι v) = complexPart c f x *ᵥ v + w := funext fun r => derivative_split diff coordinates v r
  have hw : ‖w‖ ≤ q * η * ‖v‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun r => (norm_sum_le _ _).trans ?_
    calc ∑ l, ‖wirtBar (c l) (fun x => f x r) x * (starRingEnd ℂ) (v l)‖ ≤ ∑ _l : Fin q, η * ‖v‖ := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [norm_mul, RCLike.norm_conj]
          exact mul_le_mul (anti r l) (norm_le_pi_norm v l) (norm_nonneg _) η0
      _ = q * η * ‖v‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have first : ‖v - j (fderiv ℝ f x (ι v))‖ ≤ 1 / 2 * ‖v‖ :=
    ((ContinuousLinearMap.id ℝ (ComplexSpace q) - j.comp ((fderiv ℝ f x).comp ι)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right margin (norm_nonneg v))
  have parts : v = (v - j (fderiv ℝ f x (ι v))) + (j (complexPart c f x *ᵥ v) + j w) := by
    rw [← map_add, ← split]
    abel
  have b1 := j.le_opNorm (complexPart c f x *ᵥ v)
  have b2 : ‖j w‖ ≤ 1 / 4 * ‖v‖ := by
    refine (j.le_opNorm w).trans ((mul_le_mul_of_nonneg_left hw (norm_nonneg j)).trans ?_)
    calc ‖j‖ * (q * η * ‖v‖) = ‖j‖ * (q * η) * ‖v‖ := by ring
      _ ≤ 1 / 4 * ‖v‖ := mul_le_mul_of_nonneg_right small (norm_nonneg v)
  have total : ‖v‖ ≤ 1 / 2 * ‖v‖ + (‖j‖ * ‖complexPart c f x *ᵥ v‖ + 1 / 4 * ‖v‖) := by
    calc ‖v‖ = ‖(v - j (fderiv ℝ f x (ι v))) + (j (complexPart c f x *ᵥ v) + j w)‖ := by rw [← parts]
      _ ≤ ‖v - j (fderiv ℝ f x (ι v))‖ + (‖j (complexPart c f x *ᵥ v)‖ + ‖j w‖) :=
          (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ _ := add_le_add first (add_le_add b1 b2)
  have := norm_nonneg (complexPart c f x *ᵥ v)
  change ‖v‖ ≤ (4 * ‖j‖ + 1) * _
  linarith

end Complex

/-! ### The Jacobian of the equations -/

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) {sign : Bool}

/-- The Jacobian of a reading is the determinant of the complex derivatives of its equations. -/
theorem zeroJacobian_value {p : Fin (m + 1)} (ρ : Reading (sourceAtlas symbols A) sign p) (x : ComplexSpace ((n + q) + k)) :
    zeroJacobian symbols A sign p ρ x =
      (complexPart (unknownCoordinate n k) (fun x r => Reading.value (.equation r) 0 ρ x) x).det := by
  let ev : Readings (sourceAtlas symbols A) sign p →+* ℂ := (Pi.evalRingHom (fun _ : ComplexSpace ((n + q) + k) => ℂ) x).comp
    (Pi.evalRingHom (fun _ : Reading (sourceAtlas symbols A) sign p => ComplexSpace ((n + q) + k) → ℂ) ρ)
  change ev (Matrix.det _) = _
  refine (RingHom.map_det ev _).trans (congrArg Matrix.det (funext fun r => funext fun l => ?_))
  change wirt (unknownCoordinate n k l) ((rawArray (sourceAtlas symbols A) sign p (.equation r) (nonnegExponents m)).coeff 0 ρ) x = _
  rw [rawArray_of_mem ⟨zero_reached _ _ _, (nonnegExponents m).zero_mem⟩, prefixOf_zero]
  rfl

theorem unknownInclusion_coordinates (v : ComplexSpace q) :
    unknownInclusion n k q v = ∑ l, Pi.single (unknownCoordinate n k l) (v l) := by
  have away {l : Fin q} {i : Fin ((n + q) + k)} (h : i ≠ unknownCoordinate n k l) :
      (Pi.single (unknownCoordinate n k l) (v l) : ComplexSpace ((n + q) + k)) i = 0 := Pi.single_eq_of_ne h _
  rw [unknownInclusion_apply]
  funext i
  rw [Finset.sum_apply]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have zero : ∀ l ∈ Finset.univ, (Pi.single (unknownCoordinate n k l) (v l) : ComplexSpace ((n + q) + k))
          (Fin.castAdd k (Fin.castAdd q i)) = 0 := fun l _ => away fun h => by
        have := congrArg Fin.val h
        simp only [unknownCoordinate, Fin.val_castAdd, Fin.val_natAdd] at this
        have := i.isLt
        omega
      rw [Finset.sum_eq_zero zero]
      simp [ordinaryGraphInput]
    · have others : ∀ l ∈ Finset.univ, l ≠ i → (Pi.single (unknownCoordinate n k l) (v l) : ComplexSpace ((n + q) + k))
          (Fin.castAdd k (Fin.natAdd n i)) = 0 := fun l _ ne => away fun h => ne (by
        have := congrArg Fin.val h
        simp only [unknownCoordinate, Fin.val_castAdd, Fin.val_natAdd] at this
        exact Fin.ext (by omega))
      rw [Finset.sum_eq_single i others fun h => (h (Finset.mem_univ _)).elim]
      change _ = (Pi.single (unknownCoordinate n k i) (v i) : ComplexSpace ((n + q) + k)) (unknownCoordinate n k i)
      rw [Pi.single_eq_same]
      simp [ordinaryGraphInput]
  · have zero : ∀ l ∈ Finset.univ, (Pi.single (unknownCoordinate n k l) (v l) : ComplexSpace ((n + q) + k))
        (Fin.natAdd (n + q) i) = 0 := fun l _ => away fun h => by
      have := congrArg Fin.val h
      simp only [unknownCoordinate, Fin.val_castAdd, Fin.val_natAdd] at this
      have := l.isLt
      omega
    rw [Finset.sum_eq_zero zero]
    simp [ordinaryGraphInput]

variable (S) in
/-- For an isomorphism there are a lower bound of the Jacobian and a size of the conjugate derivatives: at every point, depth
and reading where the equations have a real derivative within one half of the isomorphism and conjugate derivatives of this
size, the Jacobian has the lower bound. Source: `04-calculus.tex:210–220,839–869,943–977`. -/
theorem exists_regular (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) : ∃ c > 0, ∃ η > 0,
    ∀ (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (sign : Bool)
      (p : Fin (m + 1)) (ρ : Reading (sourceAtlas symbols A) sign p) (x : ComplexSpace ((n + q) + k))
      (f : ComplexSpace ((n + q) + k) → ComplexSpace q), (∀ r, Reading.value (.equation r) 0 ρ =ᶠ[𝓝 x] fun x => f x r) →
      DifferentiableAt ℝ f x →
      ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - J.symm.toContinuousLinearMap.comp ((fderiv ℝ f x).comp (unknownInclusion n k q))‖ ≤ 1 / 2 →
      (∀ r l, ‖wirtBar (unknownCoordinate n k l) (Reading.value (.equation r) 0 ρ) x‖ ≤ η) →
      c ≤ ‖zeroJacobian symbols A sign p ρ x‖ := by
  let j := ‖J.symm.toContinuousLinearMap‖
  have j0 : 0 ≤ j := norm_nonneg _
  have K0 : (0 : ℝ) < 4 * j + 1 := by positivity
  refine ⟨((q.factorial : ℝ) * (4 * j + 1) ^ q)⁻¹, by positivity, 1 / (4 * (j + 1) * (q + 1)), by positivity,
    fun symbols A sign p ρ x f near diff margin anti => ?_⟩
  have small : j * (q * (1 / (4 * (j + 1) * (q + 1)))) ≤ 1 / 4 := by
    have h : j * q ≤ (j + 1) * (q + 1) := by nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
    have pos : (0 : ℝ) < 4 * (j + 1) * (q + 1) := by positivity
    rw [mul_one_div, mul_div_assoc', div_le_div_iff₀ pos (by norm_num)]
    linarith
  rw [zeroJacobian_value]
  have same : complexPart (unknownCoordinate n k) (fun x r => Reading.value (.equation r) 0 ρ x) x =
      complexPart (unknownCoordinate n k) f x := by
    funext r l
    exact (wirt_congr (near r) _).eq_of_nhds
  rw [same]
  refine det_lower _ K0 (complexPart_lower diff unknownInclusion_coordinates J margin (by positivity) (fun r l => ?_) small)
  have e : wirtBar (unknownCoordinate n k l) (Reading.value (.equation r) 0 ρ) x =
      wirtBar (unknownCoordinate n k l) (fun x => f x r) x := by
    unfold wirtBar
    rw [(slotD_congr (near r) _).eq_of_nhds, (slotD_congr (near r) _).eq_of_nhds]
  rw [← e]
  exact anti r l

#print axioms det_lower
#print axioms exists_regular

end Hilbert16.CleanRoom.Series
