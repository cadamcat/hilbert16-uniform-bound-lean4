import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FormalRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterSlowRoom
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorPolynomial
import Hilbert16.Blueprint.Elimination.FormalPrimitives.RationalResonanceInverse
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordForcing
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordPolynomials
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ZeroConstantPrimitive
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.PolydiscTaylor
/-! # The resonant logarithm of the slope primitive on the positive-profile slice -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators
open Polynomial Filter Topology

private lemma rationalResonanceInverse_coeff_one_of_natDegree_le_zero {c : ℚ} {P : ℂ[X]}
    (hP : P.natDegree ≤ 0) :
    (rationalResonanceInverse c P).coeff 1 = if c = 0 then P.coeff 0 else 0 := by
  have hr : P.natDegree + 1 = 1 := by omega
  have h1 : P.coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  split_ifs with hc
  · subst hc
    simp only [rationalResonanceInverse, ite_true, zeroConstantPrimitive, hr,
      Finset.range_one, Finset.sum_singleton, zero_add, Nat.cast_one, div_one, coeff_monomial,
      ite_true]
  · simp only [rationalResonanceInverse, hr, Finset.range_one, Finset.sum_singleton,
      pow_zero, Function.iterate_zero, id_eq]
    rw [ite_eq_right hc, coeff_C_mul, h1, mul_zero]

private lemma additiveSlowWeight_ne_zero (S : SlowProfileList) (i : Fin (S.count + 1)) :
    additiveSlowWeight S i ≠ 0 := by
  unfold additiveSlowWeight
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · simp only [Fin.append_left]
    exact S.nonzero j
  · simp only [Fin.append_right]
    norm_num

private lemma profile_sum_eq_zero_iff {S : SlowProfileList} (μ : Fin (S.count + 1) → ℕ)
    (hμ : ∀ i, additiveSlowWeight S i < 0 → μ i = 0)
    (hsum : ∑ a, additiveSlowWeight S a * (μ a : ℚ) = 0) : μ = 0 := by
  have hterm : ∀ a, 0 ≤ additiveSlowWeight S a * (μ a : ℚ) := by
    intro a
    by_cases hneg : additiveSlowWeight S a < 0
    · rw [hμ a hneg, Nat.cast_zero, mul_zero]
    · have hpos : 0 ≤ additiveSlowWeight S a := not_lt.mp hneg
      exact mul_nonneg hpos (Nat.cast_nonneg _)
  have hzero : ∀ a, additiveSlowWeight S a * (μ a : ℚ) = 0 := by
    have h := Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hterm a) |>.mp hsum
    intro a
    exact h a (Finset.mem_univ a)
  ext a
  have ha := hzero a
  have hne := additiveSlowWeight_ne_zero S a
  cases mul_eq_zero.mp ha with
  | inl h => exact False.elim (hne h)
  | inr h =>
    have : (μ a : ℚ) = 0 := h
    exact_mod_cast this

private lemma additiveAFormalStateSlope_zero (S : AdditiveASpec)
    (η : ComplexSpace S.ordinaryDimension)
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) :
    additiveAFormalStateSlope S (Fin.append 0 η) = 0 := by
  have heq : (fun v : ℂ => S.field.value (Fin.append (Fin.append
      (fun i => (Fin.append (0 : ComplexSpace (S.slow.count + 1)) η)
        (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i)))
      (fun _ : Fin 1 => v))
      (fun i => (Fin.append (0 : ComplexSpace (S.slow.count + 1)) η)
        (Fin.natAdd (S.slow.count + 1) i)))) =ᶠ[𝓝 0] fun _ => 0 := by
    have hfun : ∀ v : ℂ, (Fin.append (Fin.append
        (fun i => (Fin.append (0 : ComplexSpace (S.slow.count + 1)) η)
          (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i)))
        (fun _ : Fin 1 => v))
        (fun i => (Fin.append (0 : ComplexSpace (S.slow.count + 1)) η)
          (Fin.natAdd (S.slow.count + 1) i))) =
        Fin.append (Fin.append 0 (fun _ : Fin 1 => v)) η := by
      intro v
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
        · simp only [Fin.append_left, Pi.zero_apply]
        · simp only [Fin.append_left, Fin.append_right]
      · simp only [Fin.append_right]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) S.stateRadius_positive] with v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    rw [hfun v, S.zero_profiles v η hv hη]
  unfold additiveAFormalStateSlope
  rw [heq.deriv_eq, deriv_const]

private lemma profileTaylorPolynomial_one_coeff_one {s p : ℕ}
    (μ : Fin s → ℕ) (f : ComplexSpace (s + p) → ℂ[X]) (η : ComplexSpace p) :
    (profileTaylorPolynomial 1 μ f η).coeff 1 =
      profileTaylorCoefficient μ (fun x => (f x).coeff 1) η := by
  classical
  unfold profileTaylorPolynomial
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp [coeff_add]

private lemma complexProfileJet_zero_fun {s : ℕ} (word : List (Fin s)) :
    complexProfileJet word (fun _ : ComplexSpace s => (0 : ℂ)) = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons i rest ih =>
    unfold complexProfileJet
    rw [ih]
    ext X
    have h : fderiv ℂ (fun _ : ComplexSpace s => (0 : ℂ)) = 0 := fderiv_const (0 : ℂ)
    rw [h]
    rfl

private lemma profileTaylorCoefficient_zero_fun {s p : ℕ} (μ : Fin s → ℕ) (η : ComplexSpace p) :
    profileTaylorCoefficient μ (fun _ : ComplexSpace (s + p) => (0 : ℂ)) η = 0 := by
  unfold profileTaylorCoefficient
  rw [complexProfileJet_zero_fun]
  simp only [zero_div]

private lemma profileTaylorCoefficient_zero_eq {s p : ℕ}
    (f : ComplexSpace (s + p) → ℂ) (η : ComplexSpace p) :
    profileTaylorCoefficient (0 : Fin s → ℕ) f η = f (Fin.append 0 η) := by
  unfold profileTaylorCoefficient
  have hlist : (List.finRange s).flatMap (fun i => List.replicate ((0 : Fin s → ℕ) i) i) = [] := by
    simp only [Pi.zero_apply, List.replicate_zero]
    induction List.finRange s with
    | nil => rfl
    | cons x xs ih => simp only [List.flatMap_cons, List.nil_append, ih]
  rw [hlist]
  unfold complexProfileJet
  have hprod : (∏ i : Fin s, (((0 : Fin s → ℕ) i).factorial : ℂ)) = 1 := by
    simp only [Pi.zero_apply, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one]
  rw [hprod, div_one]

private lemma slowWordDegree_zero {length : ℕ} (i k : ℕ) :
    slowWordDegree (fun _ : Fin length => (0 : ℚ)) i k = 0 := by
  unfold slowWordDegree
  have h : (fun e : Fin length => (if i ≤ e.val ∧ e.val < k then (0 : ℚ) else 0)) = fun _ => 0 := by
    ext e
    split_ifs <;> rfl
  change (∑ e : Fin length, (if i ≤ e.val ∧ e.val < k then (0 : ℚ) else 0)) = 0
  rw [h, Finset.sum_const_zero]

private lemma slowWordForcing_one_zero_zero {S : SlowProfileList} {p : ℕ}
    (A : AdditiveSlowSeries S p 1) (B : SlowWordPolynomials (S.count + 1) p)
    (hB : B 1 1 0 = fun _ => 1) (x : ComplexSpace (S.count + 1 + p)) :
    slowWordForcing A B 0 1 0 x = C (A.coefficient 0 0 x) := by
  unfold slowWordForcing
  rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp [hB]

private lemma profileTaylorPolynomial_forcing {S : SlowProfileList} {p : ℕ}
    (A : AdditiveSlowSeries S p 1) (B : SlowWordPolynomials (S.count + 1) p)
    (hB : B 1 1 0 = fun _ => 1) (μ : Fin (S.count + 1) → ℕ) (η : ComplexSpace p) :
    profileTaylorPolynomial 1 μ (slowWordForcing A B 0 1 0) η =
      C (profileTaylorCoefficient μ (fun x => A.coefficient 0 0 x) η) := by
  classical
  unfold profileTaylorPolynomial
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h0 : (fun x => (slowWordForcing A B 0 1 0 x).coeff 0) = fun x => A.coefficient 0 0 x := by
    ext x
    rw [slowWordForcing_one_zero_zero A B hB x, coeff_C_zero]
  have h1 : (fun x => (slowWordForcing A B 0 1 0 x).coeff 1) = fun _ => 0 := by
    ext x
    rw [slowWordForcing_one_zero_zero A B hB x, coeff_C_of_ne_zero (by decide)]
  rw [h0, h1, profileTaylorCoefficient_zero_fun]
  simp only [monomial_zero_left, monomial_zero_right, add_zero]

private lemma slopeResonant_profileTaylorCoefficient_zero {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A)
    (μ : Fin (S.slow.count + 1) → ℕ)
    (hμ : ∀ i, additiveSlowWeight S.slow i < 0 → μ i = 0)
    (η : ComplexSpace S.ordinaryDimension)
    (hη : ‖η - complexify S.parameterCenter‖ < 2 * P.parameterRadius) :
    profileTaylorCoefficient μ
      (fun x => ((P.formal 1 (fun _ => .slope) (fun _ => 0)).polynomial 0 1 0 x).coeff 1) η = 0 := by
  let B := P.formal 1 (fun _ => .slope) (fun _ => 0)
  let A_ser := A.formal.series (length := 1) (fun _ : Fin 1 => .slope) (fun _ : Fin 1 => 0)
  have h8 : 8 * P.parameterRadius ≤ B.parameterRadius :=
    P.formal_parameter 1 (fun _ => .slope) (fun _ => 0)
  have hp : 0 < P.parameterRadius := P.parameterRadius_positive
  have hparam : ‖η - A_ser.parameterCenter‖ < B.parameterRadius := by
    change ‖η - complexify S.parameterCenter‖ < B.parameterRadius
    linarith [h8, hp, hη]
  have hcan := B.canonical 0 1 0 μ η (by decide) (le_refl 1) hparam
  dsimp only [Fin.val_zero, Nat.sub_zero] at hcan
  have hdeg : slowWordDegree A_ser.degree 0 1 = 0 := slowWordDegree_zero 0 1
  have hB1 : B.polynomial 1 1 0 = fun _ => 1 := by
    funext x
    rw [B.empty_word 1 0 x (le_refl 1)]
    rfl
  have hforc := profileTaylorPolynomial_forcing A_ser B.polynomial hB1 μ η
  rw [hforc, hdeg] at hcan
  have hcoeff := congrArg (fun Q : ℂ[X] => Q.coeff 1) hcan
  rw [profileTaylorPolynomial_one_coeff_one] at hcoeff
  have hCdeg : (C (profileTaylorCoefficient μ (fun x => A_ser.coefficient 0 0 x) η)).natDegree ≤ 0 := by
    simp
  rw [rationalResonanceInverse_coeff_one_of_natDegree_le_zero hCdeg, coeff_C_zero] at hcoeff
  rw [hcoeff]
  split_ifs with hc
  · have hc' : ∑ a, additiveSlowWeight S.slow a * (μ a : ℚ) = 0 := by
      simpa only [Nat.cast_zero, add_zero, sub_zero] using hc
    have hμ0 : μ = 0 := profile_sum_eq_zero_iff μ hμ hc'
    subst hμ0
    rw [profileTaylorCoefficient_zero_eq]
    have hlead : A_ser.coefficient 0 0 = fun x => additiveAFormalStateSlope S x := by
      funext x
      exact A.formal.leading_slope x
    rw [hlead]
    have hηS : ‖η - complexify S.parameterCenter‖ < S.parameterRadius := by
      have h1 := P.parameter_inside
      have h2 := A.formal.parameterRoom
      have h3 := L.parameterRadius_small
      have ha := A.formal.parameterRadius_positive
      have hl := L.parameterRadius_positive
      linarith
    exact additiveAFormalStateSlope_zero S η hηS
  · rfl

/-- On the positive-profile slice (negative profiles and clock correction zero) the logarithmic coefficient of order `0`
of the formal slope primitive vanishes.
Proof sketch. `f X := ((P.formal 1 _ _).polynomial 0 1 0 X).coeff 1` is analytic on the room of the formal primitive
(`FormalSlowPrimitives.analytic`). By `FormalSlowPrimitives.canonical` (`e = 0`, `k = 1`, `j = 0`, word degree `0`), for every
profile multi-index `μ` the profile Taylor polynomial of `polynomial 0 1 0` at `μ` is `rationalResonanceInverse (r·μ) F_μ` with
`F_μ` the profile Taylor polynomial of the forcing (`slowWordForcing` with the empty tail, `empty_word`: the slope coefficient
`A.formal.coefficient .slope 0`, of log degree `0`). If `r·μ ≠ 0` the inverse has log degree `0` (its `coeff 1` is `0`); if
`r·μ = 0` it is `zeroConstantPrimitive F_μ`, whose `coeff 1` is `F_μ.coeff 0`. For `μ` supported on positive slots, `r·μ > 0`
unless `μ = 0`; at `μ = 0`, `F_0.coeff 0 = A.formal.coefficient .slope 0 (0, η) = additiveAFormalStateSlope S (0, η) = 0`
(`leading_slope`, `S.zero_profiles`: `v ↦ field.value (0, v, η)` is identically `0`). So the Taylor coefficients at `(0, η)` of
the restriction of `f` to the positive slice vanish (`profileTaylorCoefficient` of the restriction is that of `f` at those `μ`),
and the restriction, analytic on a polydisc (convex, contains `0`), is `0` there (identity theorem or Taylor expansion).
Source: `06-additive.tex:795–822`. -/
theorem slopeResonant_vanish {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A)
    (X : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    (hX : X ∈ formalSlowRoom S (P.profileRadius / 2) (P.parameterRadius / 2))
    (hneg : ∀ i : Fin (S.slow.count + 1), additiveSlowWeight S.slow i < 0 →
      X (Fin.castAdd S.ordinaryDimension i) = 0) :
    ((P.formal 1 (fun _ => .slope) (fun _ => 0)).polynomial 0 1 0 X).coeff 1 = 0 := by
  let n := S.slow.count + 1
  let p := S.ordinaryDimension
  let B := P.formal 1 (fun _ => .slope) (fun _ => 0)
  let A_ser := A.formal.series (length := 1) (fun _ : Fin 1 => .slope) (fun _ : Fin 1 => 0)
  let Y : ComplexSpace n := fun i => X (Fin.castAdd p i)
  let η : ComplexSpace p := fun i => X (Fin.natAdd n i)
  have hXY : X = Fin.append Y η := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  have hX_mem : ‖Y‖ < 2 * P.profileRadius ∧ ‖η - complexify S.parameterCenter‖ < 2 * P.parameterRadius := by
    unfold formalSlowRoom at hX
    rcases hX with ⟨h1, h2⟩
    constructor
    · linarith
    · linarith
  have hY : ‖Y‖ < 2 * P.profileRadius := hX_mem.1
  have hη : ‖η - complexify S.parameterCenter‖ < 2 * P.parameterRadius := hX_mem.2
  have hp_prof : 0 < P.profileRadius := P.profileRadius_positive
  have hp_param : 0 < P.parameterRadius := P.parameterRadius_positive
  have h8_prof : 8 * P.profileRadius ≤ B.profileRadius :=
    P.formal_profile 1 (fun _ => .slope) (fun _ => 0)
  have h8_param : 8 * P.parameterRadius ≤ B.parameterRadius :=
    P.formal_parameter 1 (fun _ => .slope) (fun _ => 0)

  set V := {x : ComplexSpace (n + p) | ‖fun a => x (Fin.castAdd p a)‖ < B.profileRadius ∧
    ‖(fun a => x (Fin.natAdd n a)) - A_ser.parameterCenter‖ < B.parameterRadius}
  have hB_an : AnalyticOnNhd ℂ (fun x => (B.polynomial 0 1 0 x).coeff 1) V :=
    B.analytic 0 1 0 1 (by decide) (le_refl 1)

  let g : ℂ → ℂ := fun t => (B.polynomial 0 1 0 (Fin.append (t • Y) η)).coeff 1
  let phi : ℂ → ComplexSpace (n + p) := fun t => Fin.append (t • Y) η
  have hphi : AnalyticOnNhd ℂ phi univ := by
    apply AnalyticOnNhd.pi
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      have hsmul : (fun t : ℂ => (t • Y) j) = fun t => t * Y j := rfl
      rw [hsmul]
      exact (analyticOnNhd_id : AnalyticOnNhd ℂ id univ).mul analyticOnNhd_const
    · simp only [Fin.append_right]
      exact analyticOnNhd_const
  have hmaps : Set.MapsTo phi (Metric.ball (0 : ℂ) 2) V := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    change ‖fun a => (phi t) (Fin.castAdd p a)‖ < B.profileRadius ∧
      ‖(fun a => (phi t) (Fin.natAdd n a)) - A_ser.parameterCenter‖ < B.parameterRadius
    dsimp [phi]
    have hY_part : (fun a => (Fin.append (t • Y) η) (Fin.castAdd p a)) = t • Y := by
      ext a; simp only [Fin.append_left]
    have hη_part : (fun a => (Fin.append (t • Y) η) (Fin.natAdd n a)) = η := by
      ext a; simp only [Fin.append_right]
    rw [hY_part, hη_part]
    constructor
    · calc
        ‖t • Y‖ = ‖t‖ * ‖Y‖ := norm_smul t Y
        _ < 2 * (2 * P.profileRadius) := by nlinarith [norm_nonneg Y]
        _ = 4 * P.profileRadius := by ring
        _ < B.profileRadius := by linarith
    · change ‖η - complexify S.parameterCenter‖ < B.parameterRadius
      linarith
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 2) :=
    hB_an.comp (hphi.mono (subset_univ _)) hmaps

  let f0 : ComplexSpace n → ℂ := fun Z => (B.polynomial 0 1 0 (Fin.append Z η)).coeff 1
  let psi : ComplexSpace n → ComplexSpace (n + p) := fun Z => Fin.append Z η
  have hpsi : AnalyticOnNhd ℂ psi univ := by
    apply AnalyticOnNhd.pi
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact (analyticOnNhd_pi_iff.1 (analyticOnNhd_id (𝕜 := ℂ) (s := univ))) j
    · simp only [Fin.append_right]
      exact analyticOnNhd_const
  have hmaps_f0 : Set.MapsTo psi (Metric.ball (0 : ComplexSpace n) (4 * P.profileRadius)) V := by
    intro Z hZ
    rw [Metric.mem_ball, dist_zero_right] at hZ
    change ‖fun a => (psi Z) (Fin.castAdd p a)‖ < B.profileRadius ∧
      ‖(fun a => (psi Z) (Fin.natAdd n a)) - A_ser.parameterCenter‖ < B.parameterRadius
    dsimp [psi]
    have hZ_part : (fun a => (Fin.append Z η) (Fin.castAdd p a)) = Z := by
      ext a; simp only [Fin.append_left]
    have hη_part : (fun a => (Fin.append Z η) (Fin.natAdd n a)) = η := by
      ext a; simp only [Fin.append_right]
    rw [hZ_part, hη_part]
    constructor
    · linarith
    · change ‖η - complexify S.parameterCenter‖ < B.parameterRadius
      linarith
  have hf0 : AnalyticOnNhd ℂ f0 (Metric.ball (0 : ComplexSpace n) (4 * P.profileRadius)) :=
    hB_an.comp (hpsi.mono (subset_univ _)) hmaps_f0

  let R0 : ℝ := 3 * P.profileRadius
  have hR0_pos : 0 < R0 := mul_pos (by norm_num) hp_prof
  have hcl_sub : Metric.closedBall (0 : ComplexSpace n) R0 ⊆
      Metric.ball 0 (4 * P.profileRadius) := by
    intro Z hZ
    rw [Metric.mem_closedBall, dist_zero_right] at hZ
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hcompact : IsCompact (Metric.closedBall (0 : ComplexSpace n) R0) := isCompact_closedBall 0 R0
  have hcont : ContinuousOn f0 (Metric.closedBall 0 R0) := (hf0.mono hcl_sub).continuousOn
  obtain ⟨z_max, _, h_max⟩ :=
    hcompact.exists_isMaxOn ⟨0, Metric.mem_closedBall_self hR0_pos.le⟩ hcont.norm
  let M0 : ℝ := ‖f0 z_max‖
  have hM0 : ∀ Z ∈ Metric.closedBall (0 : ComplexSpace n) R0, ‖f0 Z‖ ≤ M0 := fun Z hZ => h_max hZ
  obtain ⟨c, hc_pos, hc_taylor⟩ := Hilbert16.MixedLayers.exists_polydisc_taylor n

  let r_ball : ℝ := min 1 ((c * R0) / (‖Y‖ + 1))
  have hr_ball_pos : 0 < r_ball := lt_min (by norm_num) (div_pos (mul_pos hc_pos hR0_pos) (by positivity))

  have hgt_zero : ∀ t ∈ Metric.ball (0 : ℂ) r_ball, g t = 0 := by
    intro t ht
    let Z : ComplexSpace n := t • Y
    have hZ_norm : ‖Z‖ < c * R0 := by
      rw [norm_smul]
      have ht_lt : ‖t‖ < (c * R0) / (‖Y‖ + 1) := by
        rw [Metric.mem_ball, dist_zero_right] at ht
        exact ht.trans_le (min_le_right _ _)
      calc
        ‖t‖ * ‖Y‖ ≤ ‖t‖ * (‖Y‖ + 1) := mul_le_mul_of_nonneg_left (by linarith [norm_nonneg Y]) (norm_nonneg t)
        _ < ((c * R0) / (‖Y‖ + 1)) * (‖Y‖ + 1) := mul_lt_mul_of_pos_right ht_lt (by positivity)
        _ = c * R0 := div_mul_cancel₀ (c * R0) (by positivity)
    have hsum := hc_taylor f0 (Metric.ball 0 (4 * P.profileRadius)) R0 M0 hR0_pos hf0 hcl_sub hM0 Z hZ_norm
    have hzero_sum : (fun (α : Fin n → ℕ) =>
        (complexProfileJet ((List.finRange n).flatMap (fun i => List.replicate (α i) i)) f0 0 /
            ∏ i, ↑(α i).factorial) * ∏ i, Z i ^ α i) = fun _ => 0 := by
      funext (α : Fin n → ℕ)
      by_cases h : ∃ i, additiveSlowWeight S.slow i < 0 ∧ α i ≠ 0
      · rcases h with ⟨i, hi_neg, hi_ne⟩
        have hZi : Z i = 0 := by
          dsimp [Z]
          have : Y i = 0 := hneg i hi_neg
          rw [this, mul_zero]
        have hprod : (∏ j, Z j ^ α j) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          rw [hZi, zero_pow hi_ne]
        rw [hprod, mul_zero]
      · push Not at h
        have hα : ∀ i, additiveSlowWeight S.slow i < 0 → α i = 0 := fun i hi => h i hi
        have hcoeff : (complexProfileJet ((List.finRange n).flatMap (fun i => List.replicate (α i) i)) f0 0 /
            ∏ i, ↑(α i).factorial) = 0 := by
          have h_def : (complexProfileJet ((List.finRange n).flatMap (fun i => List.replicate (α i) i)) f0 0 /
              ∏ i, ↑(α i).factorial) =
            profileTaylorCoefficient α (fun x => (B.polynomial 0 1 0 x).coeff 1) η := rfl
          rw [h_def]
          exact slopeResonant_profileTaylorCoefficient_zero P α hα η hη
        rw [hcoeff, zero_mul]
    rw [hzero_sum] at hsum
    have hfZ_zero : f0 Z = 0 := hsum.unique hasSum_zero
    exact hfZ_zero

  have hball_nhds : Metric.ball (0 : ℂ) r_ball ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hr_ball_pos
  have hfg0 : g =ᶠ[𝓝 0] 0 := by
    filter_upwards [hball_nhds] with t ht
    exact hgt_zero t ht

  have hU : IsPreconnected (Metric.ball (0 : ℂ) 2) := (convex_ball (0 : ℂ) 2).isPreconnected
  have h0_mem : (0 : ℂ) ∈ Metric.ball 0 2 := by rw [Metric.mem_ball, dist_self]; norm_num
  have heq0 := hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU h0_mem hfg0

  have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]
    norm_num
  have hg1 : g 1 = 0 := heq0 h1_mem
  have h1Y : (1 : ℂ) • Y = Y := one_smul ℂ Y
  have hg1_eq : g 1 = (B.polynomial 0 1 0 X).coeff 1 := by
    dsimp [g]
    rw [h1Y, ← hXY]
  rw [hg1_eq] at hg1
  exact hg1

end Hilbert16.AdditiveA
