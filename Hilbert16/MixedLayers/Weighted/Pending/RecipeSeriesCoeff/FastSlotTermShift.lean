import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.Basic
import Hilbert16.MixedLayers.Weighted.PoleDefs
/-!
# The shift derivative of a fast slot term
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-! ### Shifts of the fast slot functions along the clock shift -/

/-- The weight of a slot in the sum `L·D`: the node summands and the ordinary summand have weight one. -/
private def slotLDWeight : FastSlot m → ℂ
  | .shiftNode _ => 1
  | .shiftOrdinary => 1
  | _ => 0

private lemma otherMixedClock_one : otherMixedClock (1 : Fin 2) = 0 := by
  unfold otherMixedClock
  rw [if_neg (by decide)]

private lemma fastClockShift_zero (u : ℂ × ℂ) : fastClockShift u 0 = u.1 := by
  unfold fastClockShift
  rw [if_pos rfl]

private lemma fastClockShift_one (u : ℂ × ℂ) : fastClockShift u 1 = u.2 := by
  unfold fastClockShift
  rw [if_neg (by decide)]

section ShiftSlots

variable {A : PrimitiveFlagMap (.mixed S C) D}

private lemma slotLDWeight_eq (g : MixedUnbalancedGeometry A 1)
    (y : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    fastLDValue g y = ∑ s : FastSlotIndex g, slotLDWeight s.1 * y (fastSlotEquiv g s) := by
  unfold fastLDValue
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases s with ⟨k, hk⟩
  cases k <;> rfl

/-- The shift of the small argument of kind `k` at the index `t`, written by the kind of the argument. -/
private def fastSlotShiftAt (g : MixedUnbalancedGeometry A 1) (ω ν : ℝ) (u : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (k : FastSlot m)
    (t : Fin (Fintype.card (FastSlotIndex g))) : ℂ :=
  match k with
  | .charge => z t * Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift u 1)
  | .shift => z t * Complex.exp (-(ω : ℂ) * fastClockShift u (otherMixedClock 1))
  | .shiftNode _ => z t * Complex.exp (-(ω : ℂ) * fastClockShift u (otherMixedClock 1))
  | .shiftOrdinary => (z t + fastClockShift u (otherMixedClock 1) * fastSlotAt g z .shift trivial) *
      Complex.exp (-(ω : ℂ) * fastClockShift u (otherMixedClock 1))
  | .thetaOrdinary c => z t + fastClockShift u c * fastSlotAt g z (.leadInverse c) trivial
  | _ => z t

private lemma fastSlotShift_eq_at (g : MixedUnbalancedGeometry A 1) (ω ν : ℝ) (u : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (t : Fin (Fintype.card (FastSlotIndex g))) :
    fastSlotShift g ω ν u z t = fastSlotShiftAt g ω ν u z ((fastSlotEquiv g).symm t).1 t := rfl

private lemma fastSlotShift_equiv_eq (g : MixedUnbalancedGeometry A 1) (ω ν : ℝ) (u : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (s : FastSlotIndex g) :
    fastSlotShift g ω ν u z (fastSlotEquiv g s) = fastSlotShiftAt g ω ν u z s.1 (fastSlotEquiv g s) := by
  rw [fastSlotShift_eq_at, Equiv.symm_apply_apply]

private lemma fastSlotAt_shift_charge (g : MixedUnbalancedGeometry A 1) (ω ν : ℝ) (u : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    fastSlotAt g (fastSlotShift g ω ν u z) .charge trivial =
      fastSlotAt g z .charge trivial * Complex.exp (-(fastChargeWeight ν : ℂ) * u.2) := by
  simp only [fastSlotAt]
  rw [fastSlotShift_equiv_eq g ω ν u z ⟨.charge, trivial⟩]
  simp [fastSlotShiftAt, fastClockShift_one]

private lemma fastSlotAt_shift_shift (g : MixedUnbalancedGeometry A 1) (ω ν : ℝ) (u : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    fastSlotAt g (fastSlotShift g ω ν u z) .shift trivial =
      fastSlotAt g z .shift trivial * Complex.exp (-(ω : ℂ) * u.1) := by
  simp only [fastSlotAt]
  rw [fastSlotShift_equiv_eq g ω ν u z ⟨.shift, trivial⟩]
  simp [fastSlotShiftAt, otherMixedClock_one, fastClockShift_zero]

private lemma fastSlotAt_shift_leadInverse (g : MixedUnbalancedGeometry A 1) (ω ν : ℝ) (u : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (c : Fin 2) :
    fastSlotAt g (fastSlotShift g ω ν u z) (.leadInverse c) trivial =
      fastSlotAt g z (.leadInverse c) trivial := by
  simp only [fastSlotAt]
  rw [fastSlotShift_equiv_eq g ω ν u z ⟨.leadInverse c, trivial⟩]
  simp [fastSlotShiftAt]

private lemma fastSlotShift_inverse (g : MixedUnbalancedGeometry A 1) (ω ν : ℝ) (u : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    fastSlotShift g ω ν u z (fastSlotEquiv g ⟨.inverse, trivial⟩) =
      z (fastSlotEquiv g ⟨.inverse, trivial⟩) := by
  rw [fastSlotShift_equiv_eq g ω ν u z ⟨.inverse, trivial⟩]
  simp [fastSlotShiftAt]

/-- The ordinary summand of `L·D` as a used slot. -/
private def shiftOrdinarySlot (g : MixedUnbalancedGeometry A 1) : FastSlotIndex g :=
  ⟨.shiftOrdinary, trivial⟩

private lemma fastLDValue_shift (g : MixedUnbalancedGeometry A 1) (ω ν : ℝ) (u : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    fastLDValue g (fastSlotShift g ω ν u z) =
      Complex.exp (-(ω : ℂ) * u.1) * (fastLDValue g z + u.1 * fastSlotAt g z .shift trivial) := by
  have hterm : ∀ s : FastSlotIndex g,
      slotLDWeight s.1 * fastSlotShift g ω ν u z (fastSlotEquiv g s) =
        Complex.exp (-(ω : ℂ) * u.1) * (slotLDWeight s.1 * z (fastSlotEquiv g s) +
          if s.1 = .shiftOrdinary then u.1 * fastSlotAt g z .shift trivial else 0) := by
    rintro ⟨k, hk⟩
    rw [fastSlotShift_equiv_eq g ω ν u z ⟨k, hk⟩]
    cases k <;> simp [slotLDWeight, fastSlotShiftAt, fastSlotAt, fastClockShift_zero,
      otherMixedClock_one] <;> ring
  have hite : ∑ s : FastSlotIndex g,
      (if s.1 = .shiftOrdinary then u.1 * fastSlotAt g z .shift trivial else 0) =
        u.1 * fastSlotAt g z .shift trivial := by
    refine (Finset.sum_eq_single (shiftOrdinarySlot g) ?_ ?_).trans ?_
    · intro s _ hs
      exact if_neg (fun h => hs (Subtype.ext h))
    · intro h
      simp at h
    · simp [shiftOrdinarySlot]
  rw [slotLDWeight_eq, slotLDWeight_eq, Finset.sum_congr rfl fun s _ => hterm s,
    ← Finset.mul_sum, Finset.sum_add_distrib, hite]

private lemma fastThetaCoeff_sum_shift (g : MixedUnbalancedGeometry A 1) (ω ν : ℝ) (c : Fin 2)
    (u : ℂ × ℂ) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    ∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * fastSlotShift g ω ν u z t =
      ∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t +
        fastClockShift u c * fastSlotAt g z (.leadInverse c) trivial * ((g.leadingCoeff c : ℂ))⁻¹ := by
  have hterm : ∀ t : Fin (Fintype.card (FastSlotIndex g)),
      fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * fastSlotShift g ω ν u z t =
        fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t +
          if ((fastSlotEquiv g).symm t).1 = .thetaOrdinary c then
            fastClockShift u c * fastSlotAt g z (.leadInverse c) trivial * ((g.leadingCoeff c : ℂ))⁻¹
          else 0 := by
    intro t
    obtain ⟨s, rfl⟩ : ∃ s, t = fastSlotEquiv g s := ⟨(fastSlotEquiv g).symm t, by simp⟩
    rw [Equiv.symm_apply_apply, fastSlotShift_equiv_eq]
    rcases s with ⟨k, hk⟩
    rcases k with _ | _ | _ | _ | _ | ⟨_, _⟩ | c' | c'
    · simp [fastThetaCoeff, fastSlotShiftAt, fastSlotAt]
    · simp [fastThetaCoeff, fastSlotShiftAt, fastSlotAt]
    · simp [fastThetaCoeff, fastSlotShiftAt, fastSlotAt]
    · simp [fastThetaCoeff, fastSlotShiftAt, fastSlotAt]
    · simp [fastThetaCoeff, fastSlotShiftAt, fastSlotAt]
    · simp [fastThetaCoeff, fastSlotShiftAt, fastSlotAt]
    · by_cases h : c' = c
      · subst h
        simp [fastThetaCoeff, fastSlotShiftAt, fastSlotAt] <;> ring
      · simp [fastThetaCoeff, fastSlotShiftAt, fastSlotAt, h]
    · simp [fastThetaCoeff, fastSlotShiftAt, fastSlotAt]
  rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single (fastSlotEquiv g ⟨.thetaOrdinary c, trivial⟩)]
  · have h0 : (fastSlotEquiv g).symm (fastSlotEquiv g ⟨.thetaOrdinary c, trivial⟩) =
        ⟨.thetaOrdinary c, trivial⟩ := Equiv.symm_apply_apply _ _
    rw [h0]
    simp
  · intro t _ ht
    rw [if_neg]
    intro h
    apply ht
    have h0 : (fastSlotEquiv g).symm (fastSlotEquiv g ⟨.thetaOrdinary c, trivial⟩) =
        ⟨.thetaOrdinary c, trivial⟩ := Equiv.symm_apply_apply _ _
    apply (fastSlotEquiv g).symm.injective
    rw [h0]
    exact Subtype.ext h
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma fastPoleRatio_denominator_shift (g : MixedUnbalancedGeometry A 1) (E : FlagChartExtension D)
    (ω ν : ℝ) (u : ℂ × ℂ) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (w : ComplexSpace n) :
    1 + ∑ t, (fastPoleRatio g E).denominator t w * fastSlotShift g ω ν u z t =
      (1 + ∑ t, (fastPoleRatio g E).denominator t w * z t) +
        u.1 * (fastSlotAt g z (.leadInverse 0) trivial * ((g.leadingCoeff 0 : ℂ))⁻¹) := by
  have h := fastThetaCoeff_sum_shift g ω ν 0 u z
  simp only [fastPoleRatio, otherMixedClock_one]
  rw [h, fastClockShift_zero]
  ring

private lemma fastPoleRatio_numerator_shift (g : MixedUnbalancedGeometry A 1) (E : FlagChartExtension D)
    (ω ν : ℝ) (u : ℂ × ℂ) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (w : ComplexSpace n) :
    1 + ∑ t, (fastPoleRatio g E).numerator t w * fastSlotShift g ω ν u z t =
      (1 + ∑ t, (fastPoleRatio g E).numerator t w * z t) +
        u.2 * (fastSlotAt g z (.leadInverse 1) trivial * ((g.leadingCoeff 1 : ℂ))⁻¹) := by
  have h := fastThetaCoeff_sum_shift g ω ν 1 u z
  simp only [fastPoleRatio]
  rw [h, fastClockShift_one]
  ring

private lemma fastPoleRatio_inverseSlot (g : MixedUnbalancedGeometry A 1) (E : FlagChartExtension D) :
    (fastPoleRatio g E).inverseSlot = fastSlotEquiv g ⟨.inverse, trivial⟩ := rfl

private lemma fastPoleRatio_value_inv_shift (g : MixedUnbalancedGeometry A 1) (E : FlagChartExtension D)
    (ω ν : ℝ) (u : ℂ × ℂ) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (w : ComplexSpace n) :
    ((fastPoleRatio g E).value (fastSlotShift g ω ν u z, w))⁻¹ =
      z (fastSlotEquiv g ⟨.inverse, trivial⟩) *
        ((1 + ∑ t, (fastPoleRatio g E).denominator t w * z t) +
          u.1 * (fastSlotAt g z (.leadInverse 0) trivial * ((g.leadingCoeff 0 : ℂ))⁻¹)) *
      ((fastPoleRatio g E).unit w *
        ((1 + ∑ t, (fastPoleRatio g E).numerator t w * z t) +
          u.2 * (fastSlotAt g z (.leadInverse 1) trivial * ((g.leadingCoeff 1 : ℂ))⁻¹)))⁻¹ := by
  simp only [RationalPoleRatio.value, inv_div]
  rw [fastPoleRatio_inverseSlot, fastSlotShift_inverse g ω ν u z, fastPoleRatio_denominator_shift,
    fastPoleRatio_numerator_shift, div_eq_mul_inv]

end ShiftSlots

/-! ### Calculus of the shift formula -/

private lemma hasDerivAt_const_mul_exp (K a : ℂ) :
    HasDerivAt (fun t : ℂ => K * Complex.exp (a * t)) (K * a) 0 := by
  have hid : HasDerivAt (fun s : ℂ => s) 1 0 := hasDerivAt_id' _
  have h := ((hid.const_mul a).cexp).const_mul K
  refine h.congr_deriv ?_
  simp

private lemma hasDerivAt_exp_affine (a L D : ℂ) :
    HasDerivAt (fun t : ℂ => Complex.exp (a * t) * (L + t * D)) (a * L + D) 0 := by
  have hid : HasDerivAt (fun s : ℂ => s) 1 0 := hasDerivAt_id' _
  have h1 := (hid.const_mul a).cexp
  have h2 := (hid.mul_const D).const_add L
  refine (h1.mul h2).congr_deriv ?_
  simp

private lemma hasDerivAt_affine_mul (K P c t : ℂ) :
    HasDerivAt (fun s : ℂ => K * (P + s * c)) (K * c) t := by
  have hid : HasDerivAt (fun s : ℂ => s) 1 t := hasDerivAt_id' _
  have h := ((hid.mul_const c).const_add P).const_mul K
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_inv_affine (K P c t : ℂ) (h : K * (P + t * c) ≠ 0) :
    HasDerivAt (fun s : ℂ => (K * (P + s * c))⁻¹) (-(K * c) / (K * (P + t * c)) ^ 2) t :=
  (hasDerivAt_affine_mul K P c t).inv h

private lemma natPow_pred_mul (n : ℕ) (x : ℂ) : (n : ℂ) * x ^ (n - 1) * x = n * x ^ n := by
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

/-- The first clock coordinate of a point of the shift space. -/
private abbrev coordFst1 (S : MixedSpec) : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (MixedCoefficientPoint S))

/-- The second clock coordinate of a point of the shift space. -/
private abbrev coordSnd1 (S : MixedSpec) : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (MixedCoefficientPoint S))

/-- The coefficient shift of a point of the shift space. -/
private abbrev coordSnd2 (S : MixedSpec) :
    ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] MixedCoefficientPoint S :=
  ContinuousLinearMap.snd ℂ (ℂ × ℂ) (MixedCoefficientPoint S)

private lemma hasFDerivAt_coord {S : MixedSpec} {G : ℂ → ℂ} {G' : ℂ}
    (ℓ : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ℂ) (hG : HasDerivAt G G' 0) :
    HasFDerivAt (fun v => G (ℓ v)) (G' • ℓ) 0 :=
  HasDerivAt.comp_hasFDerivAt_of_eq (x := (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) hG
    ℓ.hasFDerivAt (by simp)

private lemma coordFst1_apply {S : MixedSpec} (d : (ℂ × ℂ) × MixedCoefficientPoint S) :
    coordFst1 S d = d.1.1 := rfl

private lemma coordSnd1_apply {S : MixedSpec} (d : (ℂ × ℂ) × MixedCoefficientPoint S) :
    coordSnd1 S d = d.1.2 := rfl

private lemma coordSnd2_apply {S : MixedSpec} (d : (ℂ × ℂ) × MixedCoefficientPoint S) :
    coordSnd2 S d = d.2 := rfl

/-- The shift formula of a fast slot term: the coefficient function at the moved coefficient point times the
slot powers, written in the scalar data. The clock shift `u` enters through the damping and charge factors,
the ordinary summand of `L·D` and the two correction sums; `om`, `ch` are the damping and charge rates,
`dv`, `ldv`, `zv`, `uv` the values of `D`, `L·D`, the inverse ratio slot and the ratio unit, `pl`, `pw` the
correction sums and `l0`, `l1`, `s0`, `s1` the leading slots and leading coefficients. -/
private def fastShiftFormula (S : MixedSpec) (σ : MixedCoefficientPoint S → ℂ) (p : MixedCoefficientPoint S)
    (om ch qv dv ldv zv uv pl pw l0 l1 s0 s1 : ℂ) (chg : Bool) (sh ld rt il iw : ℕ) :
    (ℂ × ℂ) × MixedCoefficientPoint S → ℂ := fun v =>
  σ (p + v.2) * ((if chg then qv else 1) * Complex.exp (-(if chg then ch else 0) * v.1.2)) *
    (dv * Complex.exp (-om * v.1.1)) ^ sh *
    (Complex.exp (-om * v.1.1) * (ldv + v.1.1 * dv)) ^ ld *
    (zv * (pl + v.1.1 * (l0 * s0⁻¹)) * (uv * (pw + v.1.2 * (l1 * s1⁻¹)))⁻¹) ^ rt *
    (l0 * (s0 * (pl + v.1.1 * (l0 * s0⁻¹)))⁻¹) ^ il *
    (l1 * (s1 * (pw + v.1.2 * (l1 * s1⁻¹)))⁻¹) ^ iw

private lemma fastShiftFormula_hasFDerivAt (S : MixedSpec) (σ : MixedCoefficientPoint S → ℂ)
    (p : MixedCoefficientPoint S) (hσ : DifferentiableAt ℂ σ p)
    (om ch qv dv ldv zv uv pl pw l0 l1 s0 s1 : ℂ) (chg : Bool) (sh ld rt il iw : ℕ)
    (hpl : pl ≠ 0) (hpw : pw ≠ 0) (huv : uv ≠ 0) (hs0 : s0 ≠ 0) (hs1 : s1 ≠ 0)
    (d : (ℂ × ℂ) × MixedCoefficientPoint S) :
    DifferentiableAt ℂ (fastShiftFormula S σ p om ch qv dv ldv zv uv pl pw l0 l1 s0 s1 chg sh ld rt il iw) 0 ∧
      fderiv ℂ (fastShiftFormula S σ p om ch qv dv ldv zv uv pl pw l0 l1 s0 s1 chg sh ld rt il iw) 0 d =
        fderiv ℂ σ p d.2 * (if chg then qv else 1) * dv ^ sh * ldv ^ ld *
            (zv * pl * (uv * pw)⁻¹) ^ rt * (l0 * (s0 * pl)⁻¹) ^ il * (l1 * (s1 * pw)⁻¹) ^ iw +
          (-(om * ((sh + ld : ℕ) : ℂ)) * d.1.1 - (if chg then ch else 0) * d.1.2) * σ p *
            (if chg then qv else 1) * dv ^ sh * ldv ^ ld * (zv * pl * (uv * pw)⁻¹) ^ rt *
            (l0 * (s0 * pl)⁻¹) ^ il * (l1 * (s1 * pw)⁻¹) ^ iw +
          (ld : ℂ) * d.1.1 * σ p * (if chg then qv else 1) * dv ^ (sh + 1) * ldv ^ (ld - 1) *
            (zv * pl * (uv * pw)⁻¹) ^ rt * (l0 * (s0 * pl)⁻¹) ^ il * (l1 * (s1 * pw)⁻¹) ^ iw +
          (rt : ℂ) * d.1.1 * σ p * (if chg then qv else 1) * dv ^ sh * ldv ^ ld *
            (zv * pl * (uv * pw)⁻¹) ^ rt * (l0 * (s0 * pl)⁻¹) ^ (il + 1) * (l1 * (s1 * pw)⁻¹) ^ iw +
          -(rt : ℂ) * d.1.2 * σ p * (if chg then qv else 1) * dv ^ sh * ldv ^ ld *
            (zv * pl * (uv * pw)⁻¹) ^ rt * (l0 * (s0 * pl)⁻¹) ^ il * (l1 * (s1 * pw)⁻¹) ^ (iw + 1) +
          -(il : ℂ) * d.1.1 * σ p * (if chg then qv else 1) * dv ^ sh * ldv ^ ld *
            (zv * pl * (uv * pw)⁻¹) ^ rt * (l0 * (s0 * pl)⁻¹) ^ (il + 1) * (l1 * (s1 * pw)⁻¹) ^ iw +
          -(iw : ℂ) * d.1.2 * σ p * (if chg then qv else 1) * dv ^ sh * ldv ^ ld *
            (zv * pl * (uv * pw)⁻¹) ^ rt * (l0 * (s0 * pl)⁻¹) ^ il * (l1 * (s1 * pw)⁻¹) ^ (iw + 1) := by
  have hσ' : HasFDerivAt σ (fderiv ℂ σ p)
      ((fun v : (ℂ × ℂ) × MixedCoefficientPoint S => p + v.2) 0) := by
    simpa using hσ.hasFDerivAt
  have h1 : HasFDerivAt (fun v : (ℂ × ℂ) × MixedCoefficientPoint S => σ (p + v.2))
      ((fderiv ℂ σ p).comp (coordSnd2 S)) 0 :=
    HasFDerivAt.comp (x := 0) hσ' ((coordSnd2 S).hasFDerivAt.const_add p)
  have h2 := hasFDerivAt_coord (coordSnd1 S)
    (hasDerivAt_const_mul_exp (if chg then qv else 1) (-(if chg then ch else 0)))
  have h3 := (hasFDerivAt_coord (coordFst1 S) (hasDerivAt_const_mul_exp dv (-om))).pow sh
  have h4 := (hasFDerivAt_coord (coordFst1 S) (hasDerivAt_exp_affine (-om) ldv dv)).pow ld
  have hB0 : uv * (pw + (0 : ℂ) * (l1 * s1⁻¹)) ≠ 0 := by
    rw [zero_mul, add_zero]; exact mul_ne_zero huv hpw
  have hA0 : s0 * (pl + (0 : ℂ) * (l0 * s0⁻¹)) ≠ 0 := by
    rw [zero_mul, add_zero]; exact mul_ne_zero hs0 hpl
  have hC0 : s1 * (pw + (0 : ℂ) * (l1 * s1⁻¹)) ≠ 0 := by
    rw [zero_mul, add_zero]; exact mul_ne_zero hs1 hpw
  have h5 := ((hasFDerivAt_coord (coordFst1 S) (hasDerivAt_affine_mul zv pl (l0 * s0⁻¹) 0)).mul
    (hasFDerivAt_coord (coordSnd1 S) (hasDerivAt_inv_affine uv pw (l1 * s1⁻¹) 0 hB0))).pow rt
  have h6 := (hasFDerivAt_coord (coordFst1 S)
    ((hasDerivAt_inv_affine s0 pl (l0 * s0⁻¹) 0 hA0).const_mul l0)).pow il
  have h7 := (hasFDerivAt_coord (coordSnd1 S)
    ((hasDerivAt_inv_affine s1 pw (l1 * s1⁻¹) 0 hC0).const_mul l1)).pow iw
  have hM := ((((((h1.mul h2).mul h3).mul h4).mul h5).mul h6).mul h7)
  have hM' : HasFDerivAt (fastShiftFormula S σ p om ch qv dv ldv zv uv pl pw l0 l1 s0 s1 chg sh ld rt il iw)
      _ 0 := hM
  refine ⟨hM'.differentiableAt, ?_⟩
  rw [hM'.fderiv]
  have FI5 : zv * pl * (uv * pw)⁻¹ * (d.1.1 * (l0 * (s0 * pl)⁻¹) - d.1.2 * (l1 * (s1 * pw)⁻¹)) =
      zv * pl * (-(uv * (l1 * s1⁻¹)) / (uv * pw) ^ 2) * d.1.2 +
        (uv * pw)⁻¹ * (zv * (l0 * s0⁻¹)) * d.1.1 := by
    field_simp
    ring
  have FI6 : l0 * (-(s0 * (l0 * s0⁻¹)) / (s0 * pl) ^ 2) = -(l0 * (s0 * pl)⁻¹) ^ 2 := by
    field_simp
  have FI7 : l1 * (-(s1 * (l1 * s1⁻¹)) / (s1 * pw) ^ 2) = -(l1 * (s1 * pw)⁻¹) ^ 2 := by
    field_simp
  have R_sh := natPow_pred_mul sh dv
  have R_ld := natPow_pred_mul ld ldv
  have R_rt := natPow_pred_mul rt (zv * pl * (uv * pw)⁻¹)
  have R_il := natPow_pred_mul il (l0 * (s0 * pl)⁻¹)
  have R_iw := natPow_pred_mul iw (l1 * (s1 * pw)⁻¹)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, coordFst1_apply, coordSnd1_apply, coordSnd2_apply,
    smul_eq_mul, nsmul_eq_mul, Prod.fst_zero, Prod.snd_zero, add_zero, zero_add, mul_zero,
    zero_mul, Complex.exp_zero, mul_one, one_mul, neg_zero, zero_div, Pi.mul_apply,
    ContinuousLinearMap.coe_comp', ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Function.comp_apply]
  push_cast
  linear_combination
    (-om * d.1.1 * (σ p * (if chg then qv else 1) * ldv ^ ld * (zv * pl * (uv * pw)⁻¹) ^ rt *
      (l0 * (s0 * pl)⁻¹) ^ il * (l1 * (s1 * pw)⁻¹) ^ iw)) * R_sh
    + (-om * d.1.1 * (σ p * (if chg then qv else 1) * dv ^ sh * (zv * pl * (uv * pw)⁻¹) ^ rt *
      (l0 * (s0 * pl)⁻¹) ^ il * (l1 * (s1 * pw)⁻¹) ^ iw)) * R_ld
    + (d.1.1 * (l0 * (s0 * pl)⁻¹) - d.1.2 * (l1 * (s1 * pw)⁻¹)) *
      (σ p * (if chg then qv else 1) * dv ^ sh * ldv ^ ld * (l0 * (s0 * pl)⁻¹) ^ il *
        (l1 * (s1 * pw)⁻¹) ^ iw) * R_rt
    + (-(rt : ℂ) * (zv * pl * (uv * pw)⁻¹) ^ (rt - 1) *
      (σ p * (if chg then qv else 1) * dv ^ sh * ldv ^ ld * (l0 * (s0 * pl)⁻¹) ^ il *
        (l1 * (s1 * pw)⁻¹) ^ iw)) * FI5
    + ((il : ℂ) * (l0 * (s0 * pl)⁻¹) ^ (il - 1) * d.1.1 *
      (σ p * (if chg then qv else 1) * dv ^ sh * ldv ^ ld * (zv * pl * (uv * pw)⁻¹) ^ rt *
        (l1 * (s1 * pw)⁻¹) ^ iw)) * FI6
    + (-d.1.1 * (l0 * (s0 * pl)⁻¹) *
      (σ p * (if chg then qv else 1) * dv ^ sh * ldv ^ ld * (zv * pl * (uv * pw)⁻¹) ^ rt *
        (l1 * (s1 * pw)⁻¹) ^ iw)) * R_il
    + ((iw : ℂ) * (l1 * (s1 * pw)⁻¹) ^ (iw - 1) * d.1.2 *
      (σ p * (if chg then qv else 1) * dv ^ sh * ldv ^ ld * (zv * pl * (uv * pw)⁻¹) ^ rt *
        (l0 * (s0 * pl)⁻¹) ^ il)) * FI7
    + (-d.1.2 * (l1 * (s1 * pw)⁻¹) *
      (σ p * (if chg then qv else 1) * dv ^ sh * ldv ^ ld * (zv * pl * (uv * pw)⁻¹) ^ rt *
        (l0 * (s0 * pl)⁻¹) ^ il)) * R_iw

/-- **Shift rule of the fast slot terms.** At a point where the two retained corrections and the ratio unit do not
vanish and the coefficient is holomorphic, the derivative at zero shift of a fast slot term along the shift action, in a
direction `d`, is the sum of the terms of `fastSlotStep` at that point. Source: `08-mixed.tex:105–127,1130–1135`. -/
theorem fastSlotTerm_shift_fderiv {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (E : FlagChartExtension D) (ω r : ℝ) (charge : Bool) (s : (MixedCoefficientPoint S → ℂ) × FastSlotPowers)
    (x : FastActionPoint g) (hc : DifferentiableAt ℂ s.1 x.2)
    (hL : 1 + ∑ t, (fastPoleRatio g E).denominator t x.1.2 * x.1.1 t ≠ 0)
    (hW : 1 + ∑ t, (fastPoleRatio g E).numerator t x.1.2 * x.1.1 t ≠ 0)
    (hu : (fastPoleRatio g E).unit x.1.2 ≠ 0) (d : (ℂ × ℂ) × MixedCoefficientPoint S) :
    DifferentiableAt ℂ (fun v => fastSlotTerm g E charge s (fastShiftAction g ω r v x)) 0 ∧
      fderiv ℂ (fun v => fastSlotTerm g E charge s (fastShiftAction g ω r v x)) 0 d =
        termListFun (fastSlotTerm g E charge) (fastSlotStep ω (fastChargeWeight r) charge d s) x := by
  have hs0 : (g.leadingCoeff 0 : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < g.leadingCoeff 0 := g.leading_pos 0
    exact_mod_cast hpos.ne'
  have hs1 : (g.leadingCoeff 1 : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < g.leadingCoeff 1 := g.leading_pos 1
    exact_mod_cast hpos.ne'
  have hfun : (fun v : (ℂ × ℂ) × MixedCoefficientPoint S =>
      fastSlotTerm g E charge s (fastShiftAction g ω r v x)) =
      fastShiftFormula S s.1 x.2 ((ω : ℝ) : ℂ) ((fastChargeWeight r : ℝ) : ℂ)
        (fastSlotAt g x.1.1 .charge trivial) (fastSlotAt g x.1.1 .shift trivial)
        (fastLDValue g x.1.1) (x.1.1 (fastSlotEquiv g ⟨.inverse, trivial⟩))
        ((fastPoleRatio g E).unit x.1.2)
        (1 + ∑ t, (fastPoleRatio g E).denominator t x.1.2 * x.1.1 t)
        (1 + ∑ t, (fastPoleRatio g E).numerator t x.1.2 * x.1.1 t)
        (fastSlotAt g x.1.1 (.leadInverse 0) trivial) (fastSlotAt g x.1.1 (.leadInverse 1) trivial)
        ((g.leadingCoeff 0 : ℝ) : ℂ) ((g.leadingCoeff 1 : ℝ) : ℂ)
        charge s.2.shift s.2.ld s.2.ratio s.2.invL s.2.invW := by
    funext v
    simp only [fastSlotTerm, fastShiftAction, fastShiftFormula, fastInvLSlot, fastInvWSlot,
      fastSlotAt_shift_charge, fastSlotAt_shift_shift, fastLDValue_shift,
      fastPoleRatio_value_inv_shift, fastSlotAt_shift_leadInverse,
      fastPoleRatio_denominator_shift, fastPoleRatio_numerator_shift, div_eq_mul_inv]
    cases charge <;> simp only [Bool.false_eq_true, if_true, if_false, eq_self_iff_true, ite_true,
      ite_false, ↓reduceIte, zero_mul, neg_zero, Complex.exp_zero, mul_one, one_mul, mul_zero] <;> ring
  rw [hfun]
  obtain ⟨hdiff, hder⟩ := fastShiftFormula_hasFDerivAt S s.1 x.2 hc ((ω : ℝ) : ℂ)
    ((fastChargeWeight r : ℝ) : ℂ)
    (fastSlotAt g x.1.1 .charge trivial) (fastSlotAt g x.1.1 .shift trivial)
    (fastLDValue g x.1.1) (x.1.1 (fastSlotEquiv g ⟨.inverse, trivial⟩))
    ((fastPoleRatio g E).unit x.1.2)
    (1 + ∑ t, (fastPoleRatio g E).denominator t x.1.2 * x.1.1 t)
    (1 + ∑ t, (fastPoleRatio g E).numerator t x.1.2 * x.1.1 t)
    (fastSlotAt g x.1.1 (.leadInverse 0) trivial) (fastSlotAt g x.1.1 (.leadInverse 1) trivial)
    ((g.leadingCoeff 0 : ℝ) : ℂ) ((g.leadingCoeff 1 : ℝ) : ℂ)
    charge s.2.shift s.2.ld s.2.ratio s.2.invL s.2.invW hL hW hu hs0 hs1 d
  refine ⟨hdiff, ?_⟩
  rw [hder]
  have hH : ((fastPoleRatio g E).value x.1)⁻¹ =
      x.1.1 (fastSlotEquiv g ⟨.inverse, trivial⟩) *
        (1 + ∑ t, (fastPoleRatio g E).denominator t x.1.2 * x.1.1 t) *
      ((fastPoleRatio g E).unit x.1.2 *
        (1 + ∑ t, (fastPoleRatio g E).numerator t x.1.2 * x.1.1 t))⁻¹ := by
    rw [RationalPoleRatio.value, inv_div, div_eq_mul_inv, fastPoleRatio_inverseSlot]
  have hBl : fastInvLSlot g E x.1 =
      fastSlotAt g x.1.1 (.leadInverse 0) trivial *
        ((g.leadingCoeff 0 : ℂ) * (1 + ∑ t, (fastPoleRatio g E).denominator t x.1.2 * x.1.1 t))⁻¹ := by
    rw [fastInvLSlot, div_eq_mul_inv]
  have hBw : fastInvWSlot g E x.1 =
      fastSlotAt g x.1.1 (.leadInverse 1) trivial *
        ((g.leadingCoeff 1 : ℂ) * (1 + ∑ t, (fastPoleRatio g E).numerator t x.1.2 * x.1.1 t))⁻¹ := by
    rw [fastInvWSlot, div_eq_mul_inv]
  simp only [termListFun, fastSlotStep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    fastSlotTerm, hH, hBl, hBw]
  ring

end Hilbert16.MixedLayers
