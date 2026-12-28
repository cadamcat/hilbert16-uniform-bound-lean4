import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastBaseUniformBound
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.Basic
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.SmallBasic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
/-!
# The shift derivative of a small slot term
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

section SmallShiftHelpers

variable {A : PrimitiveFlagMap (.mixed S C) D}

private lemma shSmall_otherClock_zero : otherMixedClock (0 : Fin 2) = 1 := by
  unfold otherMixedClock
  rw [if_pos rfl]

private lemma shSmall_clockShift_zero (u : ℂ × ℂ) : fastClockShift u 0 = u.1 := by
  unfold fastClockShift
  rw [if_pos rfl]

private lemma shSmall_clockShift_one (u : ℂ × ℂ) : fastClockShift u 1 = u.2 := by
  unfold fastClockShift
  rw [if_neg (by decide)]

private lemma shSmall_kind (g : MixedUnbalancedGeometry A 0) (k : FastSlot m) (hk : FastSlot.Valid g k) :
    ((fastSlotEquiv g).symm (fastSlotEquiv g ⟨k, hk⟩)).1 = k := by
  have h := Equiv.symm_apply_apply (fastSlotEquiv g) (⟨k, hk⟩ : FastSlotIndex g)
  exact congrArg Subtype.val h

/-! ### Values of the shifted small arguments at a fixed kind -/

private lemma shSmall_val_charge (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (u : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (t : Fin (Fintype.card (FastSlotIndex g)))
    (h : ((fastSlotEquiv g).symm t).1 = .charge) :
    smallSlotShift g ν u z t = z t * Complex.exp (-(fastChargeWeight ν : ℂ) * u.1 +
      ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * u.2) := by
  simp only [smallSlotShift]
  split <;> simp_all [shSmall_otherClock_zero, shSmall_clockShift_zero, shSmall_clockShift_one]

private lemma shSmall_val_shift (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (u : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (t : Fin (Fintype.card (FastSlotIndex g)))
    (h : ((fastSlotEquiv g).symm t).1 = .shift) :
    smallSlotShift g ν u z t = z t * Complex.exp (-((smallOmega S : ℝ) : ℂ) * u.2) := by
  simp only [smallSlotShift, fastSlotShift]
  split <;> (try split) <;> simp_all [shSmall_otherClock_zero, shSmall_clockShift_one]

private lemma shSmall_val_thetaNode (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (u : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (t : Fin (Fintype.card (FastSlotIndex g)))
    (c : Fin 2) (l : Fin m) (h : ((fastSlotEquiv g).symm t).1 = .thetaNode c l) :
    smallSlotShift g ν u z t = z t := by
  simp only [smallSlotShift, fastSlotShift]
  split <;> (try split) <;> simp_all

private lemma shSmall_val_thetaOrdinary (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (u : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (t : Fin (Fintype.card (FastSlotIndex g)))
    (c : Fin 2) (h : ((fastSlotEquiv g).symm t).1 = .thetaOrdinary c) :
    smallSlotShift g ν u z t = z t + fastClockShift u c * fastSlotAt g z (.leadInverse c) trivial := by
  simp only [smallSlotShift, fastSlotShift]
  split <;> (try split) <;> simp_all

private lemma shSmall_val_inverse (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (u : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (t : Fin (Fintype.card (FastSlotIndex g)))
    (h : ((fastSlotEquiv g).symm t).1 = .inverse) :
    smallSlotShift g ν u z t = z t := by
  simp only [smallSlotShift, fastSlotShift]
  split <;> (try split) <;> simp_all

private lemma shSmall_val_leadInverse (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (u : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (t : Fin (Fintype.card (FastSlotIndex g)))
    (c : Fin 2) (h : ((fastSlotEquiv g).symm t).1 = .leadInverse c) :
    smallSlotShift g ν u z t = z t := by
  simp only [smallSlotShift, fastSlotShift]
  split <;> (try split) <;> simp_all

/-! ### The used slots of the shifted small arguments -/

private lemma shSmall_slot_charge (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (u : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    fastSlotAt g (smallSlotShift g ν u z) .charge trivial = fastSlotAt g z .charge trivial *
      Complex.exp (-(fastChargeWeight ν : ℂ) * u.1 +
        ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * u.2) := by
  simp only [fastSlotAt]
  rw [shSmall_val_charge g ν u z (fastSlotEquiv g ⟨.charge, trivial⟩) (shSmall_kind g .charge trivial)]

private lemma shSmall_slot_shift (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (u : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    fastSlotAt g (smallSlotShift g ν u z) .shift trivial = fastSlotAt g z .shift trivial *
      Complex.exp (-((smallOmega S : ℝ) : ℂ) * u.2) := by
  simp only [fastSlotAt]
  rw [shSmall_val_shift g ν u z (fastSlotEquiv g ⟨.shift, trivial⟩) (shSmall_kind g .shift trivial)]

private lemma shSmall_slot_leadInverse (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (u : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (c : Fin 2) :
    fastSlotAt g (smallSlotShift g ν u z) (.leadInverse c) trivial =
      fastSlotAt g z (.leadInverse c) trivial := by
  simp only [fastSlotAt]
  rw [shSmall_val_leadInverse g ν u z (fastSlotEquiv g ⟨.leadInverse c, trivial⟩) c
    (shSmall_kind g (.leadInverse c) trivial)]

private lemma shSmall_slot_inverse (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (u : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    smallSlotShift g ν u z (fastSlotEquiv g ⟨.inverse, trivial⟩) =
      z (fastSlotEquiv g ⟨.inverse, trivial⟩) := by
  rw [shSmall_val_inverse g ν u z (fastSlotEquiv g ⟨.inverse, trivial⟩) (shSmall_kind g .inverse trivial)]

/-! ### The correction sums of the shifted small arguments -/

private lemma shSmall_theta (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (u : ℂ × ℂ) (c : Fin 2)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    smallTheta g c (smallSlotShift g ν u z) = smallTheta g c z +
      fastClockShift u c * (fastSlotAt g z (.leadInverse c) trivial * ((g.leadingCoeff c : ℂ))⁻¹) := by
  unfold smallTheta
  have hterm : ∀ t : Fin (Fintype.card (FastSlotIndex g)),
      fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * smallSlotShift g ν u z t =
        fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t +
          if ((fastSlotEquiv g).symm t).1 = .thetaOrdinary c then
            fastClockShift u c * (fastSlotAt g z (.leadInverse c) trivial * ((g.leadingCoeff c : ℂ))⁻¹)
          else 0 := by
    intro t
    obtain ⟨s, rfl⟩ : ∃ s, t = fastSlotEquiv g s := ⟨(fastSlotEquiv g).symm t, by simp⟩
    rcases s with ⟨k, hk⟩
    rcases k with _ | _ | _ | _ | _ | ⟨c₁, l₁⟩ | c₂ | c₃
    · rw [shSmall_kind g _ hk]; simp [fastThetaCoeff]
    · rw [shSmall_kind g _ hk]; simp [fastThetaCoeff]
    · rw [shSmall_kind g _ hk]; simp [fastThetaCoeff]
    · rw [shSmall_kind g _ hk]; simp [fastThetaCoeff]
    · rw [shSmall_kind g _ hk]; simp [fastThetaCoeff]
    · rw [shSmall_val_thetaNode g ν u z (fastSlotEquiv g ⟨.thetaNode c₁ l₁, hk⟩) c₁ l₁
        (shSmall_kind g _ hk), shSmall_kind g _ hk]
      simp [fastThetaCoeff]
    · rw [shSmall_val_thetaOrdinary g ν u z (fastSlotEquiv g ⟨.thetaOrdinary c₂, hk⟩) c₂
        (shSmall_kind g _ hk), shSmall_kind g _ hk]
      by_cases h : c₂ = c
      · subst h
        simp [fastThetaCoeff, fastSlotAt] <;> ring
      · simp [fastThetaCoeff, fastSlotAt, h]
    · rw [shSmall_kind g _ hk]; simp [fastThetaCoeff]
  rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single (fastSlotEquiv g ⟨.thetaOrdinary c, trivial⟩)]
  · rw [shSmall_kind g (.thetaOrdinary c) trivial]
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

private lemma shSmall_den (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D)
    (w : ComplexSpace n) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    ∑ t, (fastPoleRatio g E).denominator t w * z t = smallTheta g 1 z := by
  simp only [fastPoleRatio, smallTheta, shSmall_otherClock_zero]

private lemma shSmall_num (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D)
    (w : ComplexSpace n) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    ∑ t, (fastPoleRatio g E).numerator t w * z t = smallTheta g 0 z := by
  simp only [fastPoleRatio, smallTheta]

private lemma shSmall_ratio (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    smallInverseRatio g E y = y.1 (fastSlotEquiv g ⟨.inverse, trivial⟩) * (1 + smallTheta g 1 y.1) /
      ((fastPoleRatio g E).unit y.2 * (1 + smallTheta g 0 y.1)) := by
  unfold smallInverseRatio
  rw [shSmall_den, shSmall_num]
  rfl

/-! ### Calculus on the shift space -/

/-- The first clock coordinate of a point of the shift space. -/
private abbrev shSmallFst1 (S : MixedSpec) : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (MixedCoefficientPoint S))

/-- The second clock coordinate of a point of the shift space. -/
private abbrev shSmallSnd1 (S : MixedSpec) : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (MixedCoefficientPoint S))

/-- The coefficient shift of a point of the shift space. -/
private abbrev shSmallSnd2 (S : MixedSpec) :
    ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] MixedCoefficientPoint S :=
  ContinuousLinearMap.snd ℂ (ℂ × ℂ) (MixedCoefficientPoint S)

private lemma shSmallFst1_apply (d : (ℂ × ℂ) × MixedCoefficientPoint S) : shSmallFst1 S d = d.1.1 := rfl

private lemma shSmallSnd1_apply (d : (ℂ × ℂ) × MixedCoefficientPoint S) : shSmallSnd1 S d = d.1.2 := rfl

private lemma shSmallSnd2_apply (d : (ℂ × ℂ) × MixedCoefficientPoint S) : shSmallSnd2 S d = d.2 := rfl

private lemma shSmall_hasFDerivAt_coord {S : MixedSpec} {G : ℂ → ℂ} {G' : ℂ}
    (ℓ : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ℂ) (hG : HasDerivAt G G' 0) :
    HasFDerivAt (fun v => G (ℓ v)) (G' • ℓ) 0 :=
  HasDerivAt.comp_hasFDerivAt_of_eq (x := (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) hG
    ℓ.hasFDerivAt (by simp)

private lemma shSmall_const_mul_exp (K a : ℂ) :
    HasDerivAt (fun t : ℂ => K * Complex.exp (a * t)) (K * a) 0 := by
  have hid : HasDerivAt (fun s : ℂ => s) 1 0 := hasDerivAt_id' _
  have h := ((hid.const_mul a).cexp).const_mul K
  refine h.congr_deriv ?_
  simp

private lemma shSmall_affine (P c : ℂ) : HasDerivAt (fun s : ℂ => P + s * c) c 0 := by
  have hid : HasDerivAt (fun s : ℂ => s) 1 0 := hasDerivAt_id' _
  have h := (hid.mul_const c).const_add P
  refine h.congr_deriv ?_
  simp

private lemma shSmall_inv_affine (K P c : ℂ) (h : K * P ≠ 0) :
    HasDerivAt (fun s : ℂ => (K * (P + s * c))⁻¹) (-(K * c) / (K * P) ^ 2) 0 := by
  have h0 : K * (P + 0 * c) ≠ 0 := by simpa using h
  have h1 := ((shSmall_affine P c).const_mul K).inv h0
  refine h1.congr_deriv ?_
  simp

private lemma shSmall_inv_affine' (P c : ℂ) (h : P ≠ 0) :
    HasDerivAt (fun s : ℂ => (P + s * c)⁻¹) (-c / P ^ 2) 0 := by
  have h0 : P + 0 * c ≠ 0 := by simpa using h
  have h1 := (shSmall_affine P c).inv h0
  refine h1.congr_deriv ?_
  simp

/-! ### The shifted small slot term as a formula in the scalar data -/

/-- The shifted small slot term as a function of the shift `v`, with the scalar data fixed. The clock factor
`(s₀ (pl + v₀ l₀ / s₀))`, the inverse leading factor `((s₁ pw(v))⁻¹ l₁)`, the ratio `zv pw(v) uv⁻¹ pl(v)⁻¹`, the
inverse of `L` and the constant `l₀^lead` are the values of the slot functions at the shifted point. -/
private def shSmall_formula (σ : MixedCoefficientPoint S → ℂ) (p : MixedCoefficientPoint S)
    (om ch sw qv dv zv uv pl pw l0 l1 s0 s1 : ℂ) (chg : Bool) (sh cl lead rt il iw : ℕ) :
    (ℂ × ℂ) × MixedCoefficientPoint S → ℂ := fun v =>
  σ (p + v.2) * ((if chg then qv else 1) * Complex.exp (-(if chg then ch else 0) * v.1.1 +
      (if chg then sw else 0) * v.1.2)) * (dv * Complex.exp (-om * v.1.2)) ^ sh *
    (s0 * (pl + v.1.1 * (l0 * s0⁻¹))) ^ cl *
    ((s1 * (pw + v.1.2 * (l1 * s1⁻¹)))⁻¹ * l1) ^ iw *
    (zv * (pw + v.1.2 * (l1 * s1⁻¹)) * uv⁻¹ * (pl + v.1.1 * (l0 * s0⁻¹))⁻¹) ^ rt *
    (l0 * (s0 * (pl + v.1.1 * (l0 * s0⁻¹)))⁻¹) ^ il * l0 ^ lead

private lemma shSmall_natPow_pred_mul (n : ℕ) (x : ℂ) : (n : ℂ) * x ^ (n - 1) * x = n * x ^ n := by
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

private lemma shSmall_formula_hasFDerivAt (σ : MixedCoefficientPoint S → ℂ) (p : MixedCoefficientPoint S)
    (hσ : DifferentiableAt ℂ σ p) (om ch sw qv dv zv uv pl pw l0 l1 s0 s1 : ℂ) (chg : Bool)
    (sh cl lead rt il iw : ℕ) (hpl : pl ≠ 0) (hpw : pw ≠ 0) (hs0 : s0 ≠ 0) (hs1 : s1 ≠ 0)
    (d : (ℂ × ℂ) × MixedCoefficientPoint S) :
    DifferentiableAt ℂ (shSmall_formula σ p om ch sw qv dv zv uv pl pw l0 l1 s0 s1 chg sh cl lead rt il iw) 0 ∧
      fderiv ℂ (shSmall_formula σ p om ch sw qv dv zv uv pl pw l0 l1 s0 s1 chg sh cl lead rt il iw) 0 d =
        fderiv ℂ σ p d.2 * (if chg then qv else 1) * dv ^ sh * (s0 * pl) ^ cl *
            ((s1 * pw)⁻¹ * l1) ^ iw * (zv * pw * uv⁻¹ * pl⁻¹) ^ rt * (l0 * (s0 * pl)⁻¹) ^ il * l0 ^ lead +
          (-(if chg then ch else 0) * d.1.1 + ((if chg then sw else 0) - om * (sh : ℂ)) * d.1.2) * σ p *
            (if chg then qv else 1) * dv ^ sh * (s0 * pl) ^ cl * ((s1 * pw)⁻¹ * l1) ^ iw *
            (zv * pw * uv⁻¹ * pl⁻¹) ^ rt * (l0 * (s0 * pl)⁻¹) ^ il * l0 ^ lead +
          (cl : ℂ) * d.1.1 * σ p * (if chg then qv else 1) * dv ^ sh * (s0 * pl) ^ (cl - 1) *
            ((s1 * pw)⁻¹ * l1) ^ iw * (zv * pw * uv⁻¹ * pl⁻¹) ^ rt * (l0 * (s0 * pl)⁻¹) ^ il *
            l0 ^ (lead + 1) +
          -(iw : ℂ) * d.1.2 * σ p * (if chg then qv else 1) * dv ^ sh * (s0 * pl) ^ cl *
            ((s1 * pw)⁻¹ * l1) ^ (iw + 1) * (zv * pw * uv⁻¹ * pl⁻¹) ^ rt *
            (l0 * (s0 * pl)⁻¹) ^ il * l0 ^ lead +
          (rt : ℂ) * d.1.2 * σ p * (if chg then qv else 1) * dv ^ sh * (s0 * pl) ^ cl *
            ((s1 * pw)⁻¹ * l1) ^ (iw + 1) * (zv * pw * uv⁻¹ * pl⁻¹) ^ rt *
            (l0 * (s0 * pl)⁻¹) ^ il * l0 ^ lead +
          -(rt : ℂ) * d.1.1 * σ p * (if chg then qv else 1) * dv ^ sh * (s0 * pl) ^ cl *
            ((s1 * pw)⁻¹ * l1) ^ iw * (zv * pw * uv⁻¹ * pl⁻¹) ^ rt *
            (l0 * (s0 * pl)⁻¹) ^ (il + 1) * l0 ^ lead +
          -(il : ℂ) * d.1.1 * σ p * (if chg then qv else 1) * dv ^ sh * (s0 * pl) ^ cl *
            ((s1 * pw)⁻¹ * l1) ^ iw * (zv * pw * uv⁻¹ * pl⁻¹) ^ rt *
            (l0 * (s0 * pl)⁻¹) ^ (il + 1) * l0 ^ lead := by
  have hs0pl : s0 * pl ≠ 0 := mul_ne_zero hs0 hpl
  have hs1pw : s1 * pw ≠ 0 := mul_ne_zero hs1 hpw
  have hσ' : HasFDerivAt σ (fderiv ℂ σ p) ((fun v : (ℂ × ℂ) × MixedCoefficientPoint S => p + v.2) 0) := by
    simpa using hσ.hasFDerivAt
  have h1 : HasFDerivAt (fun v : (ℂ × ℂ) × MixedCoefficientPoint S => σ (p + v.2))
      ((fderiv ℂ σ p).comp (shSmallSnd2 S)) 0 :=
    HasFDerivAt.comp (x := 0) hσ' ((shSmallSnd2 S).hasFDerivAt.const_add p)
  have hE := HasFDerivAt.cexp (x := 0) (((shSmallFst1 S).hasFDerivAt.const_mul
    (-(if chg then ch else 0))).add ((shSmallSnd1 S).hasFDerivAt.const_mul (if chg then sw else 0)))
  have hQ := hE.const_mul (if chg then qv else 1)
  have hD := (shSmall_hasFDerivAt_coord (shSmallSnd1 S) (shSmall_const_mul_exp dv (-om))).pow sh
  have hX := (shSmall_hasFDerivAt_coord (shSmallFst1 S)
    ((shSmall_affine pl (l0 * s0⁻¹)).const_mul s0)).pow cl
  have hW := (shSmall_hasFDerivAt_coord (shSmallSnd1 S)
    ((shSmall_inv_affine s1 pw (l1 * s1⁻¹) hs1pw).mul_const l1)).pow iw
  have hA := shSmall_hasFDerivAt_coord (shSmallSnd1 S)
    (((shSmall_affine pw (l1 * s1⁻¹)).const_mul zv).mul_const uv⁻¹)
  have hB := shSmall_hasFDerivAt_coord (shSmallFst1 S) (shSmall_inv_affine' pl (l0 * s0⁻¹) hpl)
  have hH := (hA.mul hB).pow rt
  have hL := (shSmall_hasFDerivAt_coord (shSmallFst1 S)
    ((shSmall_inv_affine s0 pl (l0 * s0⁻¹) hs0pl).const_mul l0)).pow il
  have hM := ((((((h1.mul hQ).mul hD).mul hX).mul hW).mul hH).mul hL).mul_const (l0 ^ lead)
  have hM' : HasFDerivAt (shSmall_formula σ p om ch sw qv dv zv uv pl pw l0 l1 s0 s1 chg sh cl lead rt il iw)
      _ 0 := hM
  refine ⟨hM'.differentiableAt, ?_⟩
  rw [hM'.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    shSmallFst1_apply, shSmallSnd1_apply, shSmallSnd2_apply, smul_eq_mul, nsmul_eq_mul, Prod.fst_zero,
    Prod.snd_zero, zero_add, add_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, one_mul, neg_zero,
    zero_div, Pi.mul_apply, Pi.add_apply, map_zero, Function.comp_apply]
  push_cast
  have hs0i : s0 * s0⁻¹ = 1 := mul_inv_cancel₀ hs0
  have hs1i : s1 * s1⁻¹ = 1 := mul_inv_cancel₀ hs1
  have hpwi : pw * pw⁻¹ = 1 := mul_inv_cancel₀ hpw
  have FIX : s0 * (l0 * s0⁻¹) = l0 := by
    linear_combination l0 * hs0i
  have FIW : l1 * (-(s1 * (l1 * s1⁻¹)) / (s1 * pw) ^ 2) = -((s1 * pw)⁻¹ * l1) ^ 2 := by
    linear_combination (-(l1 ^ 2 * s1⁻¹ ^ 2 * pw⁻¹ ^ 2)) * hs1i
  have FIL : l0 * (-(s0 * (l0 * s0⁻¹)) / (s0 * pl) ^ 2) = -(l0 * (s0 * pl)⁻¹) ^ 2 := by
    linear_combination (-(l0 ^ 2 * s0⁻¹ ^ 2 * pl⁻¹ ^ 2)) * hs0i
  have FIB : zv * (l1 * s1⁻¹) * uv⁻¹ * pl⁻¹ = zv * pw * uv⁻¹ * pl⁻¹ * ((s1 * pw)⁻¹ * l1) := by
    linear_combination (-(zv * uv⁻¹ * pl⁻¹ * s1⁻¹ * l1)) * hpwi
  have R_sh := shSmall_natPow_pred_mul sh dv
  have R_iw := shSmall_natPow_pred_mul iw ((s1 * pw)⁻¹ * l1)
  have R_il := shSmall_natPow_pred_mul il (l0 * (s0 * pl)⁻¹)
  have R_rt := shSmall_natPow_pred_mul rt (zv * pw * uv⁻¹ * pl⁻¹)
  linear_combination
    ((cl : ℂ) * (s0 * pl) ^ (cl - 1) * d.1.1 *
        (σ p * (if chg then qv else 1) * dv ^ sh * ((s1 * pw)⁻¹ * l1) ^ iw *
          (zv * pw * uv⁻¹ * pl⁻¹) ^ rt * (l0 * (s0 * pl)⁻¹) ^ il * l0 ^ lead)) * FIX +
    ((iw : ℂ) * ((s1 * pw)⁻¹ * l1) ^ (iw - 1) * d.1.2 *
        (σ p * (if chg then qv else 1) * dv ^ sh * (s0 * pl) ^ cl *
          (zv * pw * uv⁻¹ * pl⁻¹) ^ rt * (l0 * (s0 * pl)⁻¹) ^ il * l0 ^ lead)) * FIW +
    ((il : ℂ) * (l0 * (s0 * pl)⁻¹) ^ (il - 1) * d.1.1 *
        (σ p * (if chg then qv else 1) * dv ^ sh * (s0 * pl) ^ cl *
          ((s1 * pw)⁻¹ * l1) ^ iw * (zv * pw * uv⁻¹ * pl⁻¹) ^ rt * l0 ^ lead)) * FIL +
    ((rt : ℂ) * (zv * pw * uv⁻¹ * pl⁻¹) ^ (rt - 1) * d.1.2 *
        (σ p * (if chg then qv else 1) * dv ^ sh * (s0 * pl) ^ cl *
          ((s1 * pw)⁻¹ * l1) ^ iw * (l0 * (s0 * pl)⁻¹) ^ il * l0 ^ lead)) * FIB +
    ((((s1 * pw)⁻¹ * l1) * d.1.2 - (l0 * (s0 * pl)⁻¹) * d.1.1) *
        (σ p * (if chg then qv else 1) * dv ^ sh * (s0 * pl) ^ cl *
          ((s1 * pw)⁻¹ * l1) ^ iw * (l0 * (s0 * pl)⁻¹) ^ il * l0 ^ lead)) * R_rt +
    ((-d.1.1) * (σ p * (if chg then qv else 1) * dv ^ sh * (s0 * pl) ^ cl *
        ((s1 * pw)⁻¹ * l1) ^ iw * (zv * pw * uv⁻¹ * pl⁻¹) ^ rt * l0 ^ lead) *
        (l0 * (s0 * pl)⁻¹)) * R_il +
    ((-d.1.2) * (σ p * (if chg then qv else 1) * dv ^ sh * (s0 * pl) ^ cl *
        (zv * pw * uv⁻¹ * pl⁻¹) ^ rt * (l0 * (s0 * pl)⁻¹) ^ il * l0 ^ lead) *
        ((s1 * pw)⁻¹ * l1)) * R_iw +
    ((-(om * d.1.2)) * (σ p * (if chg then qv else 1) * (s0 * pl) ^ cl *
        ((s1 * pw)⁻¹ * l1) ^ iw * (zv * pw * uv⁻¹ * pl⁻¹) ^ rt *
        (l0 * (s0 * pl)⁻¹) ^ il * l0 ^ lead)) * R_sh

end SmallShiftHelpers

/-- **Shift rule of the small slot terms.** At a point where the two retained corrections do not vanish and the
coefficient is differentiable, the derivative at zero shift of a small slot term along the shift action, in a direction
`d`, is the sum of the terms of `smallSlotStep` at that point. Source: `08-mixed.tex:105–127,691–705,1130–1135`. -/
theorem smallSlotTerm_shift_fderiv {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (E : FlagChartExtension D) (ν : ℝ) (charge : Bool) (s : (MixedCoefficientPoint S → ℂ) × SmallSlotPowers)
    (x : SmallActionPoint g) (hc : DifferentiableAt ℂ s.1 x.2)
    (hL : 1 + smallTheta g 0 x.1.1 ≠ 0) (hW : 1 + smallTheta g 1 x.1.1 ≠ 0)
    (d : (ℂ × ℂ) × MixedCoefficientPoint S) :
    DifferentiableAt ℂ (fun v => smallSlotTerm g E charge s (smallShiftAction g ν v x)) 0 ∧
      fderiv ℂ (fun v => smallSlotTerm g E charge s (smallShiftAction g ν v x)) 0 d =
        termListFun (smallSlotTerm g E charge)
          (smallSlotStep (smallOmega S : ℝ) (fastChargeWeight ν)
            ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) charge d s) x := by
  have hs0 : (g.leadingCoeff 0 : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < g.leadingCoeff 0 := g.leading_pos 0
    exact_mod_cast hpos.ne'
  have hs1 : (g.leadingCoeff 1 : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < g.leadingCoeff 1 := g.leading_pos 1
    exact_mod_cast hpos.ne'
  have hfun : (fun v : (ℂ × ℂ) × MixedCoefficientPoint S =>
      smallSlotTerm g E charge s (smallShiftAction g ν v x)) =
      shSmall_formula s.1 x.2 ((smallOmega S : ℝ) : ℂ) ((fastChargeWeight ν : ℝ) : ℂ)
        ((((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ) : ℝ)) : ℂ)
        (fastSlotAt g x.1.1 .charge trivial) (fastSlotAt g x.1.1 .shift trivial)
        (x.1.1 (fastSlotEquiv g ⟨.inverse, trivial⟩)) ((fastPoleRatio g E).unit x.1.2)
        (1 + smallTheta g 0 x.1.1) (1 + smallTheta g 1 x.1.1)
        (fastSlotAt g x.1.1 (.leadInverse 0) trivial) (fastSlotAt g x.1.1 (.leadInverse 1) trivial)
        ((g.leadingCoeff 0 : ℂ)) ((g.leadingCoeff 1 : ℂ))
        charge s.2.shift s.2.clock s.2.lead s.2.ratio s.2.invL s.2.invW := by
    funext v
    have hpl' : 1 + smallTheta g 0 (smallSlotShift g ν v.1 x.1.1) = 1 + smallTheta g 0 x.1.1 +
        v.1.1 * (fastSlotAt g x.1.1 (.leadInverse 0) trivial * ((g.leadingCoeff 0 : ℂ))⁻¹) := by
      rw [shSmall_theta, shSmall_clockShift_zero]
      ring
    have hpw' : 1 + smallTheta g 1 (smallSlotShift g ν v.1 x.1.1) = 1 + smallTheta g 1 x.1.1 +
        v.1.2 * (fastSlotAt g x.1.1 (.leadInverse 1) trivial * ((g.leadingCoeff 1 : ℂ))⁻¹) := by
      rw [shSmall_theta, shSmall_clockShift_one]
      ring
    have hH' : smallInverseRatio g E (smallSlotShift g ν v.1 x.1.1, x.1.2) =
        x.1.1 (fastSlotEquiv g ⟨.inverse, trivial⟩) * (1 + smallTheta g 1 x.1.1 +
          v.1.2 * (fastSlotAt g x.1.1 (.leadInverse 1) trivial * ((g.leadingCoeff 1 : ℂ))⁻¹)) *
        ((fastPoleRatio g E).unit x.1.2)⁻¹ * (1 + smallTheta g 0 x.1.1 +
          v.1.1 * (fastSlotAt g x.1.1 (.leadInverse 0) trivial * ((g.leadingCoeff 0 : ℂ))⁻¹))⁻¹ := by
      rw [shSmall_ratio]
      simp only [shSmall_slot_inverse, hpl', hpw', div_eq_mul_inv, mul_inv]
      ring
    cases charge <;>
      simp only [smallSlotTerm, smallShiftAction, shSmall_formula, smallClockSlot, smallInvWSlot,
        smallInvLSlot, hH', hpl', hpw', shSmall_slot_charge, shSmall_slot_shift,
        shSmall_slot_leadInverse, eq_self_iff_true, if_true, if_false, Bool.false_eq_true, ↓reduceIte,
        Complex.exp_zero, mul_zero, zero_mul, neg_zero, add_zero, zero_add] <;>
      push_cast <;> ring
  have hHx : smallInverseRatio g E x.1 = x.1.1 (fastSlotEquiv g ⟨.inverse, trivial⟩) *
      (1 + smallTheta g 1 x.1.1) * ((fastPoleRatio g E).unit x.1.2)⁻¹ * (1 + smallTheta g 0 x.1.1)⁻¹ := by
    rw [shSmall_ratio]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hfun]
  have key := shSmall_formula_hasFDerivAt s.1 x.2 hc ((smallOmega S : ℝ) : ℂ) ((fastChargeWeight ν : ℝ) : ℂ)
    ((((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ) : ℝ)) : ℂ)
    (fastSlotAt g x.1.1 .charge trivial) (fastSlotAt g x.1.1 .shift trivial)
    (x.1.1 (fastSlotEquiv g ⟨.inverse, trivial⟩)) ((fastPoleRatio g E).unit x.1.2)
    (1 + smallTheta g 0 x.1.1) (1 + smallTheta g 1 x.1.1)
    (fastSlotAt g x.1.1 (.leadInverse 0) trivial) (fastSlotAt g x.1.1 (.leadInverse 1) trivial)
    ((g.leadingCoeff 0 : ℂ)) ((g.leadingCoeff 1 : ℂ))
    charge s.2.shift s.2.clock s.2.lead s.2.ratio s.2.invL s.2.invW hL hW hs0 hs1 d
  refine ⟨key.1, ?_⟩
  rw [key.2]
  simp only [termListFun, smallSlotStep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    smallSlotTerm, smallClockSlot, smallInvWSlot, smallInvLSlot, hHx]
  push_cast
  ring

end Hilbert16.MixedLayers
