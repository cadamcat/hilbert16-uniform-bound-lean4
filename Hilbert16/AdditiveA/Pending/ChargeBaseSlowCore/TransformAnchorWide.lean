import Hilbert16.AdditiveA.NeighborCore
import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.NeighborTransformComplex
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.CharDiagGain
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.CharGraphDiff
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.CharPathDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.CharPathGeometry
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.CharPathTransport
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.GraphAnchorWide
import Hilbert16.AdditiveA.Pending.NeighborBox
import Hilbert16.AdditiveA.Pending.NeighborField
import Hilbert16.AdditiveA.Pending.PolygonArc
import Hilbert16.AdditiveA.Pending.PolygonPrimitive
import Hilbert16.AdditiveA.Pending.PolygonStar
import Hilbert16.AdditiveA.Pending.ProfilesAgree
import Hilbert16.AdditiveA.Pending.SlopeAnalytic
import Hilbert16.AdditiveA.Pending.SlopeLipschitz
import Hilbert16.AdditiveA.Pending.TransformCurve
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAEquation
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Neighbouring outer moduli of the lateral fiber changes up to the anchor -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- A polynomial factor against the exponential decay: `(1 + x)^a e^{-b x}` is bounded on `x ≥ 0`. -/
private theorem decay_poly_exp (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ a * Real.exp (-(b * x)) ≤ K := by
  refine ⟨Real.exp b * (Nat.factorial ⌈a⌉₊ : ℝ) / b ^ ⌈a⌉₊, by positivity, ?_⟩
  intro x hx
  have h1 : (1 + x) ^ a ≤ (1 + x) ^ (⌈a⌉₊ : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil a)
  rw [Real.rpow_natCast] at h1
  have ht : (0 : ℝ) ≤ b * (1 + x) := by positivity
  have hfac := Real.pow_div_factorial_le_exp (b * (1 + x)) ht ⌈a⌉₊
  rw [div_le_iff₀ (by positivity)] at hfac
  have hpow : (1 + x) ^ ⌈a⌉₊ = (b * (1 + x)) ^ ⌈a⌉₊ / b ^ ⌈a⌉₊ := by
    rw [eq_div_iff (by positivity), mul_pow]
    ring
  have hexp : Real.exp (b * (1 + x)) = Real.exp b * Real.exp (b * x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcancel : Real.exp (b * x) * Real.exp (-(b * x)) = 1 := by
    rw [← Real.exp_add]; simp
  have hE : 0 ≤ Real.exp (-(b * x)) := (Real.exp_pos _).le
  calc (1 + x) ^ a * Real.exp (-(b * x))
      ≤ (1 + x) ^ ⌈a⌉₊ * Real.exp (-(b * x)) := mul_le_mul_of_nonneg_right h1 hE
    _ = (b * (1 + x)) ^ ⌈a⌉₊ / b ^ ⌈a⌉₊ * Real.exp (-(b * x)) := by rw [hpow]
    _ ≤ (Real.exp (b * (1 + x)) * (Nat.factorial ⌈a⌉₊ : ℝ)) / b ^ ⌈a⌉₊ *
          Real.exp (-(b * x)) := by gcongr
    _ = Real.exp b * (Nat.factorial ⌈a⌉₊ : ℝ) / b ^ ⌈a⌉₊ *
          (Real.exp (b * x) * Real.exp (-(b * x))) := by rw [hexp]; ring
    _ = Real.exp b * (Nat.factorial ⌈a⌉₊ : ℝ) / b ^ ⌈a⌉₊ := by rw [hcancel, mul_one]

/-- The exponential minus one is at most `2 ‖z‖ e^{‖z‖}` for every complex `z`. -/
private theorem norm_exp_sub_one_le_all (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ * Real.exp ‖z‖ := by
  have h3 : 1 ≤ Real.exp ‖z‖ := Real.one_le_exp (norm_nonneg z)
  by_cases hz : ‖z‖ ≤ 1
  · have h := Complex.norm_exp_sub_one_le (x := z) hz
    have : 0 ≤ ‖z‖ * Real.exp ‖z‖ := by positivity
    nlinarith
  · push_neg at hz
    have h1 : ‖Complex.exp z - 1‖ ≤ ‖Complex.exp z‖ + 1 := by
      have := norm_sub_le (Complex.exp z) 1
      simpa using this
    have h2 : ‖Complex.exp z‖ ≤ Real.exp ‖z‖ := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr (Complex.re_le_norm z)
    nlinarith [mul_le_mul_of_nonneg_right hz.le (Real.exp_pos ‖z‖).le]

/-- Along one segment of a characteristic path, the increment of a primitive is the integral of its derivative. -/
private theorem seg_ftc {F f : ℂ → ℂ} {V : Set ℂ} {P : Fin 5 → ℂ} (j : Fin 4) {t₁ : ℝ}
    (hV : ∀ t ∈ uIcc (0 : ℝ) t₁, charPathPoint P j t ∈ V)
    (hF : ∀ ζ ∈ V, HasDerivAt F (f ζ) ζ) (hf : ContinuousOn f V) :
    ∫ t in (0 : ℝ)..t₁, f (charPathPoint P j t) * (P j.succ - P j.castSucc) =
      F (charPathPoint P j t₁) - F (charPathPoint P j 0) := by
  have hlin : ∀ t : ℝ, HasDerivAt (fun t : ℝ => charPathPoint P j t) (P j.succ - P j.castSucc) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have h2 := (h1.mul_const (P j.succ - P j.castSucc)).const_add (P j.castSucc)
    simpa [charPathPoint] using h2
  have hcomp : ∀ t ∈ uIcc (0 : ℝ) t₁, HasDerivAt (fun t => F (charPathPoint P j t))
      (f (charPathPoint P j t) * (P j.succ - P j.castSucc)) t := by
    intro t ht
    have := (hF _ (hV t ht)).scomp t (hlin t)
    refine this.congr_deriv ?_
    rw [smul_eq_mul, mul_comm]
  have hcont : ContinuousOn (fun t : ℝ => charPathPoint P j t) (uIcc (0 : ℝ) t₁) := by
    unfold charPathPoint
    fun_prop
  have hint : IntervalIntegrable
      (fun t => f (charPathPoint P j t) * (P j.succ - P j.castSucc)) MeasureTheory.volume 0 t₁ := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul _ continuousOn_const
    refine hf.comp hcont ?_
    intro t ht
    exact hV t ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hint]

private theorem charPathPoint_zero' (P : Fin 5 → ℂ) (j : Fin 4) :
    charPathPoint P j 0 = P j.castSucc := by
  simp [charPathPoint]

private theorem charPathPoint_one' (P : Fin 5 → ℂ) (j : Fin 4) :
    charPathPoint P j 1 = P j.succ := by
  simp [charPathPoint]

/-- The increment of a primitive along the path up to a point of the `k`-th segment is the path integral of its
derivative. -/
private theorem ftc_path_gen {F f : ℂ → ℂ} {V : Set ℂ} {P : Fin 5 → ℂ} (k : Fin 4) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1)
    (hV : ∀ (j : Fin 4) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → (j < k ∨ (j = k ∧ t ≤ s)) →
      charPathPoint P j t ∈ V)
    (hF : ∀ ζ ∈ V, HasDerivAt F (f ζ) ζ) (hf : ContinuousOn f V) :
    F (charPathPoint P k s) - F (P 0) = charPathIntegral f P k s := by
  have hu1 : uIcc (0 : ℝ) 1 = Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hus : uIcc (0 : ℝ) s = Icc 0 s := Set.uIcc_of_le hs.1
  have hsegfull : ∀ j : Fin 4, j < k →
      ∫ t in (0 : ℝ)..1, f (charPathPoint P j t) * (P j.succ - P j.castSucc) =
        F (charPathPoint P j 1) - F (charPathPoint P j 0) :=
    fun j hj => seg_ftc j (fun t ht => by rw [hu1] at ht; exact hV j t ht (Or.inl hj)) hF hf
  have hseg : ∫ t in (0 : ℝ)..s, f (charPathPoint P k t) * (P k.succ - P k.castSucc) =
      F (charPathPoint P k s) - F (charPathPoint P k 0) :=
    seg_ftc k (fun t ht => by
      rw [hus] at ht
      exact hV k t ⟨ht.1, ht.2.trans hs.2⟩ (Or.inr ⟨rfl, ht.2⟩)) hF hf
  have hsum : (∑ j : Fin 4, (if j < k then ∫ t in (0 : ℝ)..1,
      f (charPathPoint P j t) * (P j.succ - P j.castSucc) else 0)) =
      ∑ j : Fin 4, (if j < k then (F (charPathPoint P j 1) - F (charPathPoint P j 0)) else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · exact hsegfull j hj
    · rfl
  have htele : ∀ k' : Fin 4, (∑ j : Fin 4, (if j < k' then
      (F (charPathPoint P j 1) - F (charPathPoint P j 0)) else 0)) =
      F (charPathPoint P k' 0) - F (P 0) := by
    intro k'
    have s0 : (Fin.succ (0 : Fin 4) : Fin 5) = 1 := rfl
    have s1 : (Fin.succ (1 : Fin 4) : Fin 5) = 2 := rfl
    have s2 : (Fin.succ (2 : Fin 4) : Fin 5) = 3 := rfl
    have s3 : (Fin.succ (3 : Fin 4) : Fin 5) = 4 := rfl
    have c0 : (Fin.castSucc (0 : Fin 4) : Fin 5) = 0 := rfl
    have c1 : (Fin.castSucc (1 : Fin 4) : Fin 5) = 1 := rfl
    have c2 : (Fin.castSucc (2 : Fin 4) : Fin 5) = 2 := rfl
    have c3 : (Fin.castSucc (3 : Fin 4) : Fin 5) = 3 := rfl
    fin_cases k' <;> simp only [Fin.sum_univ_four, charPathPoint_zero', charPathPoint_one',
      s0, s1, s2, s3, c0, c1, c2, c3] <;> simp <;> ring
  unfold charPathIntegral
  rw [hseg, hsum, htele k]
  ring

/-- Bound for the path integral by the sup of the integrand times the arc length. -/
private theorem norm_charPathIntegral_le (f : ℂ → ℂ) (P : Fin 5 → ℂ) (k : Fin 4) {s M : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1)
    (hf : ∀ (j : Fin 4) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → (j < k ∨ (j = k ∧ t ≤ s)) →
      ‖f (charPathPoint P j t)‖ ≤ M) :
    ‖charPathIntegral f P k s‖ ≤ M * charPathLength P k s := by
  unfold charPathIntegral charPathLength
  have hA : ‖∑ j : Fin 4, (if j < k then ∫ t in (0 : ℝ)..1,
      f (charPathPoint P j t) * (P j.succ - P j.castSucc) else 0)‖ ≤
      M * ∑ j : Fin 4, (if j < k then ‖P j.succ - P j.castSucc‖ else 0) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs with hjk
    · have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
        (C := M * ‖P j.succ - P j.castSucc‖)
        (f := fun t => f (charPathPoint P j t) * (P j.succ - P j.castSucc)) ?_
      · simpa using hb
      · intro t ht
        have ht' : t ∈ Icc (0 : ℝ) 1 := by
          have := Set.uIoc_subset_uIcc ht
          rwa [Set.uIcc_of_le zero_le_one] at this
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hf j t ht' (Or.inl hjk)) (norm_nonneg _)
    · simp
  have hB : ‖∫ t in (0 : ℝ)..s, f (charPathPoint P k t) * (P k.succ - P k.castSucc)‖ ≤
      M * ‖P k.succ - P k.castSucc‖ * s := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
      (C := M * ‖P k.succ - P k.castSucc‖)
      (f := fun t => f (charPathPoint P k t) * (P k.succ - P k.castSucc)) ?_
    · simpa [abs_of_nonneg hs.1] using hb
    · intro t ht
      have ht' : t ∈ Icc (0 : ℝ) s := by
        have := Set.uIoc_subset_uIcc ht
        rwa [Set.uIcc_of_le hs.1] at this
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (hf k t ⟨ht'.1, ht'.2.trans hs.2⟩ (Or.inr ⟨rfl, ht'.2⟩)) (norm_nonneg _)
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ M * (∑ j : Fin 4, (if j < k then ‖P j.succ - P j.castSucc‖ else 0)) +
          M * ‖P k.succ - P k.castSucc‖ * s := add_le_add hA hB
    _ = M * ((∑ j : Fin 4, (if j < k then ‖P j.succ - P j.castSucc‖ else 0)) +
          s * ‖P k.succ - P k.castSucc‖) := by ring

/-- The linear characteristic `u exp(Λ ζ − Λ w)` of a primitive `Λ` of `lam` has derivative `lam` times itself. -/
private theorem linear_char_hasDerivAt {Λ lam : ℂ → ℂ} {U : Set ℂ} {ζ₀ w u : ℂ}
    (hΛ : ∀ ζ ∈ U, HasDerivAt Λ (lam ζ) ζ) (hζ : ζ₀ ∈ U) :
    HasDerivAt (fun ζ => u * Complex.exp (Λ ζ - Λ w)) (lam ζ₀ * (u * Complex.exp (Λ ζ₀ - Λ w))) ζ₀ := by
  have h := (((hΛ ζ₀ hζ).sub_const (Λ w)).cexp).const_mul u
  exact h.congr_deriv (by ring)

/-- The fiber change is differentiable along a path where its linearized equation holds. -/
private theorem transform_hasDerivAt_along {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {upper : Bool} {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R) {z ζ₀ : ℂ}
    {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)} {c : ℂ → ℂ} {l : ℂ}
    (hx : (z, ζ₀, a) ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    (hu : ‖c ζ₀‖ < L.stateRadius)
    (hc : HasDerivAt c (l * c ζ₀) ζ₀)
    (hl : l = additiveALinearSlope L.geometry S upper q R (z, ζ₀, a) (L.graph upper q R (z, ζ₀, a))) :
    HasDerivAt (fun ζ => L.transform upper q R (z, ζ, a) (c ζ))
      (additiveAEquation L.geometry S upper q R (z, ζ₀, a) (L.transform upper q R (z, ζ₀, a) (c ζ₀))) ζ₀ := by
  set p₀ : ℂ × ℂ := (ζ₀, c ζ₀) with hp₀
  set H : ℂ × ℂ → ℂ := fun p => L.transform upper q R (z, p.1, a) p.2 with hH
  have hHan : AnalyticAt ℂ H p₀ := by
    have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ => ((z, p.1, a), p.2)) p₀ :=
      (analyticAt_const.prod (analyticAt_fst.prod analyticAt_const)).prod analyticAt_snd
    have h2 := L.transform_analytic upper q R hq hR ((z, ζ₀, a), c ζ₀) ⟨hx, hu⟩
    exact AnalyticAt.comp (f := fun p : ℂ × ℂ => ((z, p.1, a), p.2)) (x := p₀) h2 h1
  have hfd : HasFDerivAt H (fderiv ℂ H p₀) p₀ := hHan.differentiableAt.hasFDerivAt
  have hcurve : HasDerivAt (fun ζ : ℂ => ((ζ, c ζ) : ℂ × ℂ)) ((1 : ℂ), l * c ζ₀) ζ₀ :=
    (hasDerivAt_id' ζ₀).prodMk hc
  have hmain := hfd.comp_hasDerivAt ζ₀ hcurve
  have hA0 : HasDerivAt (H ∘ fun ζ : ℂ => ((ζ, c ζ₀) : ℂ × ℂ)) (fderiv ℂ H p₀ ((1 : ℂ), (0 : ℂ))) ζ₀ :=
    hfd.comp_hasDerivAt ζ₀ ((hasDerivAt_id' ζ₀).prodMk (hasDerivAt_const ζ₀ (c ζ₀)))
  have hA : HasDerivAt (fun ζ => L.transform upper q R (z, ζ, a) (c ζ₀))
      (fderiv ℂ H p₀ ((1 : ℂ), (0 : ℂ))) ζ₀ := hA0
  have hB0 : HasDerivAt (H ∘ fun u : ℂ => ((ζ₀, u) : ℂ × ℂ)) (fderiv ℂ H p₀ ((0 : ℂ), (1 : ℂ))) (c ζ₀) :=
    hfd.comp_hasDerivAt (c ζ₀) ((hasDerivAt_const (c ζ₀) ζ₀).prodMk (hasDerivAt_id' (c ζ₀)))
  have hB : HasDerivAt (L.transform upper q R (z, ζ₀, a))
      (fderiv ℂ H p₀ ((0 : ℂ), (1 : ℂ))) (c ζ₀) := hB0
  have hsplit : fderiv ℂ H p₀ ((1 : ℂ), l * c ζ₀) =
      fderiv ℂ H p₀ ((1 : ℂ), (0 : ℂ)) + (l * c ζ₀) • fderiv ℂ H p₀ ((0 : ℂ), (1 : ℂ)) := by
    have e : ((1 : ℂ), l * c ζ₀) = ((1 : ℂ), (0 : ℂ)) + (l * c ζ₀) • ((0 : ℂ), (1 : ℂ)) := by
      ext <;> simp
    rw [e, map_add, map_smul]
  have hlin := L.linearization upper q R (z, ζ₀, a) (c ζ₀) hq hR hx hu
  dsimp only at hlin
  rw [hA.deriv, hB.deriv, ← hl] at hlin
  refine (hmain.congr_deriv ?_)
  rw [hsplit, smul_eq_mul]
  exact hlin

/-- Away from the state origin the fiber change is the graph plus the linear term, up to a quadratic error
controlled by the majorants. -/
private theorem transform_quadratic_error {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {upper : Bool} {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    {x : AdditiveLateralPoint S}
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    {c : ℂ} (hc : ‖c‖ ≤ L.stateRadius / 2) :
    ‖L.transform upper q R x c - (L.graph upper q R x + c)‖ ≤ ‖c‖ ^ 2 / (4 * L.stateRadius) := by
  have hr : 0 < L.stateRadius := L.stateRadius_positive
  have hcr : ‖c‖ < L.stateRadius := by linarith [norm_nonneg c]
  have hS := L.converges upper q R x c hq hR hx hcr
  have hS2 := (hasSum_nat_add_iff' 2).mpr hS
  have hsum2 : ∑ i ∈ Finset.range 2, L.coefficient upper q R x i * c ^ i =
      L.graph upper q R x + c := by
    simp [Finset.sum_range_succ, L.zero_coefficient, L.linear_coefficient]
  rw [hsum2] at hS2
  set ρ := ‖c‖ / L.stateRadius with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (norm_nonneg c) hr.le
  have hρ1 : ρ ≤ 1 / 2 := by
    rw [hρ, div_le_iff₀ hr]; linarith
  have hG : HasSum (fun n : ℕ => ρ ^ 2 * (L.majorant (n + 2) * L.stateRadius ^ (n + 2)))
      (ρ ^ 2 * ∑' n : ℕ, L.majorant (n + 2) * L.stateRadius ^ (n + 2)) :=
    (L.majorant_summable.hasSum).mul_left _
  have hbound : ∀ n : ℕ, ‖L.coefficient upper q R x (n + 2) * c ^ (n + 2)‖ ≤
      ρ ^ 2 * (L.majorant (n + 2) * L.stateRadius ^ (n + 2)) := by
    intro n
    have hco := L.majorizes upper q R x (n + 2) hq hR hx (by omega)
    rw [norm_mul, norm_pow]
    have hcn : ‖c‖ ^ (n + 2) ≤ ρ ^ 2 * L.stateRadius ^ (n + 2) := by
      have hc' : ‖c‖ = ρ * L.stateRadius := by
        rw [hρ]; field_simp
      rw [hc', mul_pow]
      have hp : ρ ^ (n + 2) ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ0 (hρ1.trans (by norm_num)) (by omega)
      exact mul_le_mul_of_nonneg_right hp (by positivity)
    calc ‖L.coefficient upper q R x (n + 2)‖ * ‖c‖ ^ (n + 2)
        ≤ L.majorant (n + 2) * (ρ ^ 2 * L.stateRadius ^ (n + 2)) :=
          mul_le_mul hco hcn (by positivity) (L.majorant_nonnegative _)
      _ = ρ ^ 2 * (L.majorant (n + 2) * L.stateRadius ^ (n + 2)) := by ring
  have key := hS2.norm_le_of_bounded hG hbound
  have hfin : ρ ^ 2 * ∑' n : ℕ, L.majorant (n + 2) * L.stateRadius ^ (n + 2) ≤
      ρ ^ 2 * (L.stateRadius / 4) :=
    mul_le_mul_of_nonneg_left L.majorant_small (by positivity)
  have hval : ρ ^ 2 * (L.stateRadius / 4) = ‖c‖ ^ 2 / (4 * L.stateRadius) := by
    rw [hρ]; field_simp
  linarith [key, hfin, hval]

/-- The real-number bookkeeping at the vertex: a bound on the vertex difference, with the characteristic
sizes, gives the final estimate of the transported difference. -/
private theorem final_vertex_bound {e ν G c₁ c₂ U₀ N ε B₁ K r : ℝ}
    (he : 0 ≤ e) (hν : 0 ≤ ν) (hG : 0 ≤ G) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hU : 0 ≤ U₀)
    (hε : 0 ≤ ε) (hB : 0 ≤ B₁) (hK : 0 ≤ K) (hr : 0 < r) (heν : e * ν = 1)
    (hN : N ≤ ε * e + c₂ * (2 * B₁ * K) + (c₁ ^ 2 + c₂ ^ 2) / (4 * r))
    (hc₁le : c₁ ≤ U₀ * e * G) (hc₂le : c₂ ≤ U₀ * e * G) :
    N * ν * G ≤ ε * G + 2 * B₁ * K * U₀ * G ^ 2 + U₀ ^ 2 * e * G ^ 3 / (2 * r) := by
  have hνG : 0 ≤ ν * G := mul_nonneg hν hG
  have hA : c₁ ^ 2 ≤ (U₀ * e * G) ^ 2 := pow_le_pow_left₀ hc₁ hc₁le 2
  have hB' : c₂ ^ 2 ≤ (U₀ * e * G) ^ 2 := pow_le_pow_left₀ hc₂ hc₂le 2
  have hZ : (c₁ ^ 2 + c₂ ^ 2) / (4 * r) ≤ 2 * (U₀ * e * G) ^ 2 / (4 * r) := by
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith
  have hY : c₂ * (2 * B₁ * K) ≤ U₀ * e * G * (2 * B₁ * K) :=
    mul_le_mul_of_nonneg_right hc₂le (mul_nonneg (mul_nonneg (by norm_num) hB) hK)
  have hX : ε * e * ν * G = ε * G := by
    have : ε * e * ν * G = ε * G * (e * ν) := by ring
    rw [this, heν, mul_one]
  have hYν : c₂ * (2 * B₁ * K) * ν * G ≤ 2 * B₁ * K * U₀ * G ^ 2 := by
    have h1 : c₂ * (2 * B₁ * K) * ν * G ≤ U₀ * e * G * (2 * B₁ * K) * ν * G := by
      have := mul_le_mul_of_nonneg_right hY hνG
      calc c₂ * (2 * B₁ * K) * ν * G = c₂ * (2 * B₁ * K) * (ν * G) := by ring
        _ ≤ U₀ * e * G * (2 * B₁ * K) * (ν * G) := this
        _ = U₀ * e * G * (2 * B₁ * K) * ν * G := by ring
    have h2 : U₀ * e * G * (2 * B₁ * K) * ν * G = 2 * B₁ * K * U₀ * G ^ 2 * (e * ν) := by ring
    rw [heν, mul_one] at h2
    linarith
  have hZν : (c₁ ^ 2 + c₂ ^ 2) / (4 * r) * ν * G ≤ U₀ ^ 2 * e * G ^ 3 / (2 * r) := by
    have h1 : (c₁ ^ 2 + c₂ ^ 2) / (4 * r) * ν * G ≤ 2 * (U₀ * e * G) ^ 2 / (4 * r) * ν * G := by
      have := mul_le_mul_of_nonneg_right hZ hνG
      calc (c₁ ^ 2 + c₂ ^ 2) / (4 * r) * ν * G = (c₁ ^ 2 + c₂ ^ 2) / (4 * r) * (ν * G) := by ring
        _ ≤ 2 * (U₀ * e * G) ^ 2 / (4 * r) * (ν * G) := this
        _ = 2 * (U₀ * e * G) ^ 2 / (4 * r) * ν * G := by ring
    have h2 : 2 * (U₀ * e * G) ^ 2 / (4 * r) * ν * G = U₀ ^ 2 * e * G ^ 3 / (2 * r) * (e * ν) := by
      field_simp
      ring
    rw [heν, mul_one] at h2
    linarith
  have hsum : N * ν * G ≤ (ε * e + c₂ * (2 * B₁ * K) + (c₁ ^ 2 + c₂ ^ 2) / (4 * r)) * ν * G :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN hν) hG
  have hexp : (ε * e + c₂ * (2 * B₁ * K) + (c₁ ^ 2 + c₂ ^ 2) / (4 * r)) * ν * G =
      ε * e * ν * G + c₂ * (2 * B₁ * K) * ν * G + (c₁ ^ 2 + c₂ ^ 2) / (4 * r) * ν * G := by
    ring
  linarith

/-- The arc length up to a point of the last segment is at most the full arc length. -/
private theorem charPathLength_three_mono (P : Fin 5 → ℂ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    charPathLength P 3 s ≤ charPathLength P 3 1 := by
  unfold charPathLength
  have := mul_le_mul_of_nonneg_right hs.2
    (norm_nonneg (P (Fin.succ (3 : Fin 4)) - P (Fin.castSucc (3 : Fin 4))))
  linarith

/-- The norm of the zero-data vertex is the outer modulus times the factor. -/
private theorem norm_fiberVertex {S : AdditiveASpec} (L : AdditiveALateralLinearization S) {R : ℝ}
    (hR : 0 < R) : ‖fiberVertex L R‖ = L.geometry.factor * R := by
  have hf : 0 < L.geometry.factor * R := mul_pos (by linarith [L.geometry.factor_large]) hR
  unfold fiberVertex
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hf]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hf]

/-- The integral along the path up to a point of the last segment is continuous in the endpoint, when the
integrand is analytic along the last segment (which reaches the zero-data vertex). -/
private theorem charPathIntegral_three_continuousOn {f : ℂ → ℂ} (γ : Fin 5 → ℂ)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ f (charPathPoint γ 3 t)) :
    ContinuousOn (fun s : ℝ => charPathIntegral f γ 3 s) (Icc 0 1) := by
  have hu1 : uIcc (0 : ℝ) 1 = Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hcont : ContinuousOn (fun t : ℝ => f (charPathPoint γ 3 t) *
      (γ (Fin.succ (3 : Fin 4)) - γ (Fin.castSucc (3 : Fin 4)))) (Icc 0 1) := by
    refine ContinuousOn.mul ?_ continuousOn_const
    intro t ht
    have hc : Continuous fun t : ℝ => charPathPoint γ 3 t := by
      unfold charPathPoint; fun_prop
    exact (hA t ht).continuousAt.comp_continuousWithinAt hc.continuousWithinAt
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ => f (charPathPoint γ 3 t) *
      (γ (Fin.succ (3 : Fin 4)) - γ (Fin.castSucc (3 : Fin 4)))) (uIcc 0 1) MeasureTheory.volume := by
    rw [hu1]; exact hcont.integrableOn_Icc
  have hprim := intervalIntegral.continuousOn_primitive_interval hint
  rw [hu1] at hprim
  unfold charPathIntegral
  exact continuousOn_const.add hprim

/-- The linear slope at a parameter point differs from the diagonal coefficient by a state slope divided by `ζ`. -/
private theorem linear_slope_diag_bound {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {upper : Bool} {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R) {z ζ : ℂ}
    {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hx : (z, ζ, a) ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    {v : ℂ} (hv : ‖v‖ < S.stateRadius / 2) :
    ‖additiveALinearSlope L.geometry S upper q R (z, ζ, a) v - lateralDiag L upper q R z a ζ‖ ≤
      neighborC S / ‖ζ‖ := by
  have hsl := (neighbor_field_estimates L hq hR hx).2.2 v hv
  have e : additiveALinearSlope L.geometry S upper q R (z, ζ, a) v - lateralDiag L upper q R z a ζ =
      additiveAStateSlope L.geometry S upper q R (z, ζ, a) v / ζ := by
    simp only [additiveALinearSlope, lateralDiag]
    ring
  rw [e, norm_div]
  exact div_le_div_of_nonneg_right (by simpa [neighborC] using hsl) (norm_nonneg _)

/-- The linear slope at a parameter point differs at two state values by the slope Lipschitz bound divided by `ζ`. -/
private theorem linear_slope_difference_bound {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {upper : Bool} {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R) {z ζ : ℂ}
    {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hx : (z, ζ, a) ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    {v₁ v₂ : ℂ} (hv₁ : ‖v₁‖ ≤ S.stateRadius / 4) (hv₂ : ‖v₂‖ ≤ S.stateRadius / 4) :
    ‖additiveALinearSlope L.geometry S upper q R (z, ζ, a) v₁ -
        additiveALinearSlope L.geometry S upper q R (z, ζ, a) v₂‖ ≤
      neighborCs S * ‖v₁ - v₂‖ / ‖ζ‖ := by
  have hlip := neighbor_slope_lipschitz L hq hR hx v₁ v₂ hv₁ hv₂
  have e : additiveALinearSlope L.geometry S upper q R (z, ζ, a) v₁ -
      additiveALinearSlope L.geometry S upper q R (z, ζ, a) v₂ =
      (additiveAStateSlope L.geometry S upper q R (z, ζ, a) v₁ -
        additiveAStateSlope L.geometry S upper q R (z, ζ, a) v₂) / ζ := by
    simp only [additiveALinearSlope]
    ring
  rw [e, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  simpa [neighborCs] using hlip

/-- The nonlinear equation at a parameter point, minus its diagonal part, is Lipschitz with constant `C / |ζ|`. -/
private theorem equation_diff_bound {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {upper : Bool} {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R) {z ζ : ℂ}
    {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hx : (z, ζ, a) ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    (hζ : ζ ≠ 0) {y₁ y₂ : ℂ} (h₁ : ‖y₁‖ ≤ S.stateRadius / 2) (h₂ : ‖y₂‖ ≤ S.stateRadius / 2) :
    ‖additiveAEquation L.geometry S upper q R (z, ζ, a) y₁ -
        additiveAEquation L.geometry S upper q R (z, ζ, a) y₂ -
        lateralDiag L upper q R z a ζ * (y₁ - y₂)‖ ≤ neighborC S / ‖ζ‖ * ‖y₁ - y₂‖ := by
  have hfield := (neighbor_field_estimates L hq hR hx).2.1 y₁ y₂ h₁ h₂
  have heq : additiveAEquation L.geometry S upper q R (z, ζ, a) y₁ -
        additiveAEquation L.geometry S upper q R (z, ζ, a) y₂ -
        lateralDiag L upper q R z a ζ * (y₁ - y₂) =
      (additiveAFieldValue L.geometry S upper q R (z, ζ, a) y₁ -
        additiveAFieldValue L.geometry S upper q R (z, ζ, a) y₂) / ζ := by
    simp only [additiveAEquation, lateralDiag]
    field_simp
    ring
  rw [heq, norm_div]
  have hn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  rw [div_le_iff₀ hn]
  calc _ ≤ 2 * S.field.bound / S.stateRadius * ‖y₁ - y₂‖ := hfield
    _ = neighborC S / ‖ζ‖ * ‖y₁ - y₂‖ * ‖ζ‖ := by
        rw [neighborC]; field_simp

/-- The zero-data vertex of the modulus `R` lies in the extended domain of every outer modulus `R' ≥ R`. -/
private theorem fiberVertex_mem_domain {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {upper : Bool} {q R R' : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R) (hRR : R ≤ R')
    (hR' : 4 * q < R') :
    fiberVertex L R ∈ L.geometry.domain upper q R' := by
  have hr : 0 < L.geometry.vertexRadius := L.geometry.vertexRadius_positive
  have hf : 8 < L.geometry.factor := L.geometry.factor_large
  have hq0 : 0 < q := by linarith [L.geometry.threshold_large]
  rcases eq_or_lt_of_le hRR with rfl | hlt
  · unfold fiberVertex AdditiveLateralGeometry.domain additiveExtendedPolygon
    split_ifs with hs
    · exact Or.inr (Metric.mem_ball_self hr)
    · exact Or.inl (Or.inr (by rw [Complex.ofReal_neg]; exact Metric.mem_ball_self hr))
  · have key : ∀ x : ℝ, |x| = L.geometry.factor * R →
        (x : ℂ) ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
          L.geometry.tilt q R' upper := by
      intro x hx
      have hfR : L.geometry.factor * R < L.geometry.factor * R' :=
        mul_lt_mul_of_pos_left hlt (by linarith)
      have hx1 : -L.geometry.factor * R' < x := by
        rw [neg_mul]
        have := neg_abs_le x; linarith
      have hx2 : x < L.geometry.factor * R' := by
        have := le_abs_self x; linarith
      have hslope : 0 < L.geometry.slope * (L.geometry.factor * R' - L.geometry.factor * R) := by
        apply mul_pos (by linarith [L.geometry.slope_large])
        linarith
      have hob : L.geometry.obstacle * q < L.geometry.tilt * (L.geometry.factor * R) := by
        have h1 : L.geometry.obstacle * q < L.geometry.tilt * q := by
          have := L.geometry.obstacle_small
          have := L.geometry.tilt_positive
          nlinarith
        have h2 : L.geometry.tilt * q ≤ L.geometry.tilt * (L.geometry.factor * R) := by
          have := L.geometry.tilt_positive
          have : q ≤ L.geometry.factor * R := by nlinarith
          nlinarith
        linarith
      simp only [additivePolygon, Set.mem_setOf_eq, Complex.ofReal_re, Complex.ofReal_im,
        abs_zero, hx, neg_zero, ite_self]
      refine ⟨hx1, hx2, hslope, ?_⟩
      linarith
    unfold fiberVertex AdditiveLateralGeometry.domain additiveExtendedPolygon
    refine Or.inl (Or.inl ?_)
    have hfR0 : 0 < L.geometry.factor * R := mul_pos (by linarith) (by linarith)
    split_ifs with hs
    · apply key
      rw [abs_of_pos hfR0]
    · apply key
      rw [abs_neg, abs_of_pos hfR0]

/-- The arc length of a path up to a point of its parameter range is nonnegative. -/
private theorem charPathLength_nonneg (P : Fin 5 → ℂ) (k : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ charPathLength P k s := by
  unfold charPathLength
  refine add_nonneg (Finset.sum_nonneg fun j _ => ?_) (mul_nonneg hs.1 (norm_nonneg _))
  split_ifs
  · exact norm_nonneg _
  · exact le_rfl

/-- The endpoint of the path is at most the arc length away from its start. -/
private theorem norm_sub_le_charPathLength (P : Fin 5 → ℂ) :
    ‖P 4 - P 0‖ ≤ charPathLength P 3 1 := by
  have s0 : (Fin.succ (0 : Fin 4) : Fin 5) = 1 := rfl
  have s1 : (Fin.succ (1 : Fin 4) : Fin 5) = 2 := rfl
  have s2 : (Fin.succ (2 : Fin 4) : Fin 5) = 3 := rfl
  have s3 : (Fin.succ (3 : Fin 4) : Fin 5) = 4 := rfl
  have c0 : (Fin.castSucc (0 : Fin 4) : Fin 5) = 0 := rfl
  have c1 : (Fin.castSucc (1 : Fin 4) : Fin 5) = 1 := rfl
  have c2 : (Fin.castSucc (2 : Fin 4) : Fin 5) = 2 := rfl
  have c3 : (Fin.castSucc (3 : Fin 4) : Fin 5) = 3 := rfl
  have hlen : charPathLength P 3 1 =
      ‖P 1 - P 0‖ + ‖P 2 - P 1‖ + ‖P 3 - P 2‖ + ‖P 4 - P 3‖ := by
    unfold charPathLength
    simp only [Fin.sum_univ_four, s0, s1, s2, s3, c0, c1, c2, c3]
    simp
  have e : P 4 - P 0 = (P 1 - P 0) + (P 2 - P 1) + (P 3 - P 2) + (P 4 - P 3) := by ring
  rw [hlen, e]
  have h1 := norm_add_le ((P 1 - P 0) + (P 2 - P 1) + (P 3 - P 2)) (P 4 - P 3)
  have h2 := norm_add_le ((P 1 - P 0) + (P 2 - P 1)) (P 3 - P 2)
  have h3 := norm_add_le (P 1 - P 0) (P 2 - P 1)
  linarith

/-- The fiber change at a point of the parameter domain is bounded when the state input is at most half the
state radius. -/
private theorem fiber_transform_norm_bound {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {upper : Bool} {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    {x : AdditiveLateralPoint S}
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    {c : ℂ} (hc : ‖c‖ ≤ L.stateRadius / 2) :
    ‖L.transform upper q R x c‖ ≤ 5 * L.stateRadius / 8 := by
  have hr : 0 < L.stateRadius := L.stateRadius_positive
  have h1 := transform_quadratic_error L hq hR hx hc
  have h2 : ‖c‖ ^ 2 / (4 * L.stateRadius) ≤ L.stateRadius / 16 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg c]
  have h3 := L.graph_small upper q R x hq hR hx
  have h4 : ‖L.transform upper q R x c‖ ≤
      ‖L.transform upper q R x c - (L.graph upper q R x + c)‖ +
        (‖L.graph upper q R x‖ + ‖c‖) := by
    calc ‖L.transform upper q R x c‖
        = ‖(L.transform upper q R x c - (L.graph upper q R x + c)) + (L.graph upper q R x + c)‖ := by
          rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith [norm_add_le (L.graph upper q R x) c])
  linarith

/-- The exponential loss along a characteristic path, with the polynomial factor, is bounded by a constant. -/
private theorem path_factor_bound {ℓ m C K₀ : ℝ} (hℓ : 0 ≤ ℓ) (hm : 1 ≤ m) (hC : 0 ≤ C)
    (hdec : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ (96 * C) * Real.exp (-(1 / 5 * x)) ≤ K₀) :
    Real.exp (-(ℓ / 5)) * (Real.exp (400 * C) * (1 + ℓ / m) ^ (96 * C)) ≤
      Real.exp (400 * C) * K₀ := by
  have hm0 : 0 < m := by linarith
  have h1 : (1 + ℓ / m) ^ (96 * C) ≤ (1 + ℓ) ^ (96 * C) :=
    Real.rpow_le_rpow (by positivity) (by linarith [div_le_self hℓ hm]) (by positivity)
  have h2 := hdec ℓ hℓ
  have h3 : Real.exp (-(ℓ / 5)) = Real.exp (-(1 / 5 * ℓ)) := by
    congr 1; ring
  calc Real.exp (-(ℓ / 5)) * (Real.exp (400 * C) * (1 + ℓ / m) ^ (96 * C))
      ≤ Real.exp (-(ℓ / 5)) * (Real.exp (400 * C) * (1 + ℓ) ^ (96 * C)) := by gcongr
    _ = Real.exp (400 * C) * ((1 + ℓ) ^ (96 * C) * Real.exp (-(1 / 5 * ℓ))) := by
        rw [h3]; ring
    _ ≤ Real.exp (400 * C) * K₀ := by gcongr

set_option maxHeartbeats 8000000 in
/-- Outer moduli `R₁ ≤ R₂ ≤ 16 R₁` change the lateral fiber change by `e^{-c R₁}` with a fixed polynomial loss at every point
of the right half of the polygon of modulus at most `R₁`, for states in a fixed fraction of the fiber disk.
Proof plan (no new idea left; inputs `exists_charPath`, `charPath_transport`, `charPath_diagGain`, `charPath_graphDiff`,
`lateral_graph_anchor_wide`). Restricted to the inner-point geometry (`z = w/2`, the angle condition, small correction), which is all
`lateral_inner_anchor` needs. Notation and set-up exactly as in the proof of `neighbor_transform_complex` (NeighborTransformComplex.lean
lines 92–205: `U` the polygon of `R₁`, `P ζ := (z, ζ, a)`, `μ'`, its primitive `μ`, the graphs `v₁ v₂`, `δ := v₁ - v₂`, `E`, the linear slopes
`lam₁ lam₂` and primitives `Λ₁ Λ₂`, `hE`, `hslb`, `hdiffn : ‖lam₁ - lam₂‖ ≤ Cs ‖δ‖/‖ζ‖`). Let `γ` be the path of `exists_charPath`, `v` its
vertex, `ℓ_tot := charPathLength P 3 1 ≥ (factor - 1) R₁` (gain), `I := charPathIntegral (lateralDiag …) P 3 1`, `Re I ≤ -ℓ_tot/5`
(`charPath_diagGain`), `Γ := e^{400 C} (1 + ℓ_tot/‖w‖)^{96 C}` (polynomial in `R₁`: `‖w‖ = 2‖z‖ > q₀ > 1`).
(1) `c_i ζ := u exp (Λ_i ζ - Λ_i w)` on `U`: `c_i' = lam_i c_i`, so `‖c_i' - μ' c_i‖ ≤ C/‖ζ‖ ‖c_i‖` and `charPath_transport` (V = U) gives
`‖c_i(γ)‖ ≤ ‖u‖ e^{Re (μ γ - μ w)} Γ(ℓ) ≤ ‖u‖ e^{-ℓ/5} Γ(ℓ) ≤ ‖u‖ e^{Ξ}` (`μ γ - μ w = charPathIntegral …` by the FTC; `Ξ := 400 C +
sup_ℓ (96 C log (1 + 2ℓ) - ℓ/5)`, a constant). Take `ρf := e^{-Ξ}/8`.
(2) `g_i ζ := T_i(P ζ, c_i ζ)` on `V := {ζ ∈ U | ‖c₁ ζ‖ < r/2 ∧ ‖c₂ ζ‖ < r/2}` (open): `g_i' = E(ζ, g_i)` (`linearization`, chain rule,
`transform_analytic`); `h := g₁ - g₂` has `‖h' - μ' h‖ ≤ C/‖ζ‖ ‖h‖` (`hE`, `‖g_i‖ ≤ r/16 + r/2 + r/4 < S.stateRadius/2`). By (1) the path up
to `P 3` lies in `V`; `charPath_transport` (reverse inequality) at `P 3 = charPathPoint P 2 1`: `‖h w‖ ≤ ‖h (P 3)‖ e^{-Re (μ (P 3) - μ w)} Γ`.
(3) Last segment by the parameter Grönwall `norm_le_of_deriv_sub_mul_le` on `t ∈ [0, 1]` (no primitive needed at the vertex): `γ₃ t :=
charPathPoint P 3 t`, `c̃_i t := c_i (P 3) exp (∫_0^t lam_i (γ₃) γ₃')` (FTC: `lam_i` is continuous on the extended domain, where the parameter
domain contains the vertex disk), `f t := T₁(P (γ₃ t), c̃₁ t) - T₂(P (γ₃ t), c̃₂ t)`, `M t := ∫_0^t μ'(γ₃) γ₃'`, `K := 4 C` (`‖γ₃'‖ ≤ 2V`,
`‖γ₃‖ ≥ V/2`): `‖f 0‖ ≤ ‖f 1‖ e^{-Re (M 1 - M 0) + 4C}`; `f 0 = h (P 3)` and `Re (μ (P 3) - μ w) + Re (M 1) = Re I`.
(4) Vertex: `T₁(P v, c) = v₁ v + c` (`converges`, `zero_coefficient`, `linear_coefficient`, `fiber_boundary`) and
`‖T₂(P v, c) - v₂ v - c‖ ≤ ‖c‖²/(4 r)` (`majorizes`, `majorant_small`; `P v` in the parameter domain of `R₂`). So
`‖f 1‖ ≤ ‖δ v‖ + ‖c̃₁ 1 - c̃₂ 1‖ + ‖c̃₂ 1‖²/(4r)`.
(5) Estimates: `‖δ v‖ ≤ ε_g e^{Re I}` (`charPath_graphDiff` at the endpoint); `‖c̃_i 1‖ ≤ ‖u‖ e^{Re I} Γ e^{4C}`; `‖c̃₁ 1 - c̃₂ 1‖ ≤
‖u‖ e^{Re I} Γ e^{4C} · 4 Cs ε_g Γ (3 ℓ_tot/‖w‖ + 4)` (mean value inequality for `Λ₁ - Λ₂` on the segments with `‖lam₁ - lam₂‖ ≤ Cs ‖δ‖/‖ζ‖`,
`‖δ‖ ≤ ε_g Γ`, `‖ζ‖ ≥ ‖w‖/3`; `|e^x - 1| ≤ 2|x|` for `|x| ≤ 1`, `R₁` large, bounded `R₁` absorbed by the constant). Multiply by
`e^{-Re I} Γ e^{4C}` (from (2)–(3)): `‖h w‖ ≤ ε_g Γ e^{4C} + poly(R₁) ε_g + ‖u‖² Γ³ e^{12C} e^{Re I}/(4r)` with `e^{Re I} ≤ e^{-(factor-1)R₁/5}`.
`ε_g = Kn (1 + R₁)^{P'} e^{-c R₁}` from `charPath_graphDiff`. Source: `06-additive.tex:351–364,696–726`.
Source: `06-additive.tex:696–726`. -/
theorem lateral_transform_anchor_wide {S : AdditiveASpec} (L : AdditiveALateralLinearization S) :
    ∃ ρf Kn c P : ℝ, 0 < ρf ∧ ρf ≤ 1 / 4 ∧ 0 < Kn ∧ 0 < c ∧ 0 < P ∧ ∀ (upper : Bool) (q₀ R₁ R₂ : ℝ) (z w : ℂ) (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)),
      L.geometry.threshold < q₀ → 4 * q₀ < R₁ → R₁ ≤ R₂ → R₂ ≤ 16 * R₁ →
      z ∈ L.geometry.innerRoom upper q₀ R₁ →
      w ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R₁ upper →
      0 < w.re → ‖w‖ ≤ R₁ → z = w / 2 →
      -(L.geometry.tilt / 64 * w.re) < (if upper then w.im else -w.im) →
      ‖a (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))‖ ≤ 1 / 64 →
      a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius R₂ →
      ∀ u : ℂ, ‖u‖ ≤ ρf * L.stateRadius →
        ‖L.transform upper q₀ R₁ (z, w, a) u - L.transform upper q₀ R₂ (z, w, a) u‖ ≤
          Kn * (1 + R₁) ^ P * Real.exp (-c * R₁) := by
  classical
  have hr0 : 0 < L.stateRadius := L.stateRadius_positive
  have hrS : L.stateRadius < S.stateRadius / 4 := L.stateRadius_small
  have hC0 : 0 ≤ neighborC S := neighborC_nonneg S
  have hCs0 : 0 ≤ neighborCs S := neighborCs_nonneg S
  obtain ⟨Kn₀, c₀, P₀, hKn₀, hc₀, hP₀, hgd⟩ := charPath_graphDiff L
  obtain ⟨K₀, hK₀, hdec₀⟩ := decay_poly_exp (96 * neighborC S) (1 / 5)
    (by linarith) (by norm_num)
  obtain ⟨K₂, hK₂, hdec₂⟩ := decay_poly_exp (P₀ + 1) c₀ (by linarith) hc₀
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = max K₀ 1 := ⟨_, rfl⟩
  have hK₁1 : 1 ≤ K₁ := by rw [hK₁]; exact le_max_right _ _
  obtain ⟨ρf, hρf⟩ : ∃ ρf : ℝ, ρf = 1 / (8 * Real.exp (400 * neighborC S) * K₁) := ⟨_, rfl⟩
  have hexp400 : 1 ≤ Real.exp (400 * neighborC S) := Real.one_le_exp (by linarith)
  have hρf0 : 0 < ρf := by
    rw [hρf]; apply div_pos one_pos; positivity
  have hρf1 : ρf ≤ 1 / 8 := by
    rw [hρf, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min c₀ ((L.geometry.factor - 1) / 5) := ⟨_, rfl⟩
  have hfac8 : 8 < L.geometry.factor := L.geometry.factor_large
  have hcpos : 0 < c := by
    rw [hc]; apply lt_min hc₀; linarith
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 288 * neighborC S + P₀ + 1 := ⟨_, rfl⟩
  have hPpos : 0 < P := by rw [hP]; nlinarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 3 * (L.geometry.factor + 2) + 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; linarith
  obtain ⟨G₀, hG₀⟩ : ∃ G₀ : ℝ, G₀ = Real.exp (400 * neighborC S) * M ^ (96 * neighborC S) := ⟨_, rfl⟩
  have hG₀pos : 0 < G₀ := by
    rw [hG₀]; exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by linarith) _)
  obtain ⟨Bmax, hBmax⟩ : ∃ B : ℝ, B = 9 * neighborCs S * (L.geometry.factor + 2) * Kn₀ * K₂ :=
    ⟨_, rfl⟩
  obtain ⟨Kn, hKn⟩ : ∃ Kn : ℝ, Kn = G₀ * Kn₀ + 18 * neighborCs S * (L.geometry.factor + 2) *
      Real.exp Bmax * L.stateRadius * G₀ ^ 2 * Kn₀ + L.stateRadius / 2 * G₀ ^ 3 := ⟨_, rfl⟩
  have hKnpos : 0 < Kn := by
    rw [hKn]
    have h1 : 0 ≤ neighborCs S := hCs0
    have h2 : 0 < L.geometry.factor + 2 := by linarith
    positivity
  refine ⟨ρf, Kn, c, P, hρf0, hρf1.trans (by norm_num), hKnpos, hcpos, hPpos, ?_⟩
  intro upper q₀ R₁ R₂ z w a hq hR hRR hR2 hz hw hre hwR hzw hang haZ ha u hu
  subst hzw
  have hq0 : 0 < q₀ := by linarith [L.geometry.threshold_large]
  have hq1 : 1 < q₀ := lt_trans L.geometry.threshold_large hq
  have hR0 : 0 < R₁ := by linarith
  have hR1 : 1 ≤ R₁ := by linarith
  have hqR2 : 4 * q₀ < R₂ := by linarith
  have hnw : q₀ < ‖w‖ := by
    have h := hz.2.1
    rw [norm_div, Complex.norm_two] at h
    linarith
  have hm1 : 1 < ‖w‖ := by linarith
  have hwpos : 0 < ‖w‖ := by linarith
  obtain ⟨-, -, -, -, hmono⟩ := polygon_facts L.geometry upper hq0 hR
  have hUR2 := hmono R₂ hRR
  obtain ⟨hboxsub, -⟩ :=
    neighbor_box_facts S L.profileRadius_positive L.parameterRadius_positive hR1 hRR
  have haR1 := hboxsub ha
  have hzR2 : w / 2 ∈ L.geometry.innerRoom upper q₀ R₂ := ⟨hUR2 hz.1, hz.2.1, hz.2.2⟩
  set U := additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀
    R₁ upper with hU
  have hdom1 : ∀ ζ ∈ U, (w / 2, ζ, a) ∈
      additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q₀ R₁ :=
    fun ζ hζ => ⟨hz, Set.mem_union_left _ (Set.mem_union_left _ hζ), haR1⟩
  have hdom2 : ∀ ζ ∈ U, (w / 2, ζ, a) ∈
      additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q₀ R₂ :=
    fun ζ hζ => ⟨hzR2, Set.mem_union_left _ (Set.mem_union_left _ (hUR2 hζ)), ha⟩
  have hvdom1 : (w / 2, fiberVertex L R₁, a) ∈
      additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q₀ R₁ :=
    ⟨hz, fiberVertex_mem_domain L hq hR le_rfl hR, haR1⟩
  have hvdom2 : (w / 2, fiberVertex L R₁, a) ∈
      additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q₀ R₂ :=
    ⟨hzR2, fiberVertex_mem_domain L hq hR hRR hqR2, ha⟩
  -- the characteristic path
  obtain ⟨γ, hγ0, hγ4, hγpath⟩ := exists_charPath L upper hq hR hw hre hwR hz hang
  have hγU : ∀ (k : Fin 4) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ((k : ℕ) < 3 ∨ s < 1) →
      charPathPoint γ k s ∈ U :=
    fun k s hs h => (hγpath k s hs).1 h
  have hγlow : ∀ (k : Fin 4) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      ‖w‖ / 3 ≤ ‖charPathPoint γ k s‖ ∧ charPathLength γ k s / 24 ≤ ‖charPathPoint γ k s‖ :=
    fun k s hs => ⟨(hγpath k s hs).2.1, (hγpath k s hs).2.2.1⟩
  -- primitives of the diagonal coefficient and of the linear slopes on the polygon
  have hPan : AnalyticOnNhd ℂ (fun ζ : ℂ => ((w / 2, ζ, a) : AdditiveLateralPoint S)) U :=
    analyticOnNhd_const.prod (analyticOnNhd_id.prod analyticOnNhd_const)
  have hμdAn : AnalyticOnNhd ℂ (lateralDiag L upper q₀ R₁ (w / 2) a) U := by
    have hZ := ((slope_entry_analytic L (upper := upper) hq hR).2.2 (Fin.last S.slow.count)).comp
      hPan (fun ζ hζ => hdom1 ζ hζ)
    exact analyticOnNhd_const.mul (analyticOnNhd_const.add hZ)
  have hμcont : ContinuousOn (lateralDiag L upper q₀ R₁ (w / 2) a) U := hμdAn.continuousOn
  obtain ⟨μ, hμ⟩ := exists_polygon_primitive L.geometry upper hq0 hR hμdAn
  set lam₁ : ℂ → ℂ := fun ζ => additiveALinearSlope L.geometry S upper q₀ R₁ (w / 2, ζ, a)
    (L.graph upper q₀ R₁ (w / 2, ζ, a)) with hlam₁
  set lam₂ : ℂ → ℂ := fun ζ => additiveALinearSlope L.geometry S upper q₀ R₂ (w / 2, ζ, a)
    (L.graph upper q₀ R₂ (w / 2, ζ, a)) with hlam₂
  have hlam₁an : AnalyticOnNhd ℂ lam₁ U :=
    ((slope_entry_analytic L (upper := upper) hq hR).2.1).comp hPan (fun ζ hζ => hdom1 ζ hζ)
  have hlam₂an : AnalyticOnNhd ℂ lam₂ U :=
    ((slope_entry_analytic L (upper := upper) hq hqR2).2.1).comp hPan (fun ζ hζ => hdom2 ζ hζ)
  obtain ⟨Λ₁, hΛ₁⟩ := exists_polygon_primitive L.geometry upper hq0 hR hlam₁an
  obtain ⟨Λ₂, hΛ₂⟩ := exists_polygon_primitive L.geometry upper hq0 hR hlam₂an
  -- the two outer moduli agree on the polygon of `R₁`
  have hagree : ∀ ζ ∈ U, ∀ v : ℂ,
      additiveALinearSlope L.geometry S upper q₀ R₁ (w / 2, ζ, a) v =
        additiveALinearSlope L.geometry S upper q₀ R₂ (w / 2, ζ, a) v :=
    fun ζ hζ v => congrFun
      (lateral_profiles_agree L.geometry S upper hq hR hRR (x := (w / 2, ζ, a)) hz.1 hζ).2.2.2.2 v
  have heqagree : ∀ ζ ∈ U, ∀ y : ℂ,
      additiveAEquation L.geometry S upper q₀ R₂ (w / 2, ζ, a) y =
        additiveAEquation L.geometry S upper q₀ R₁ (w / 2, ζ, a) y :=
    fun ζ hζ y => (congrFun
      (lateral_profiles_agree L.geometry S upper hq hR hRR (x := (w / 2, ζ, a)) hz.1 hζ).2.2.1 y).symm
  have hlam₂eq : ∀ ζ ∈ U, lam₂ ζ = additiveALinearSlope L.geometry S upper q₀ R₁ (w / 2, ζ, a)
      (L.graph upper q₀ R₂ (w / 2, ζ, a)) := fun ζ hζ => (hagree ζ hζ _).symm
  -- the diagonal bounds
  have hgr1 : ∀ ζ ∈ U, ‖L.graph upper q₀ R₁ (w / 2, ζ, a)‖ ≤ L.stateRadius / 16 :=
    fun ζ hζ => L.graph_small upper q₀ R₁ _ hq hR (hdom1 ζ hζ)
  have hgr2 : ∀ ζ ∈ U, ‖L.graph upper q₀ R₂ (w / 2, ζ, a)‖ ≤ L.stateRadius / 16 :=
    fun ζ hζ => L.graph_small upper q₀ R₂ _ hq hqR2 (hdom2 ζ hζ)
  have hdiag1 : ∀ ζ ∈ U, ‖lam₁ ζ - lateralDiag L upper q₀ R₁ (w / 2) a ζ‖ ≤ neighborC S / ‖ζ‖ :=
    fun ζ hζ => linear_slope_diag_bound L hq hR (hdom1 ζ hζ) (by linarith [hgr1 ζ hζ])
  have hdiag2 : ∀ ζ ∈ U, ‖lam₂ ζ - lateralDiag L upper q₀ R₁ (w / 2) a ζ‖ ≤ neighborC S / ‖ζ‖ := by
    intro ζ hζ
    rw [hlam₂eq ζ hζ]
    exact linear_slope_diag_bound L hq hR (hdom1 ζ hζ) (by linarith [hgr2 ζ hζ])
  -- the linear characteristics and their transports
  set c₁ : ℂ → ℂ := fun ζ => u * Complex.exp (Λ₁ ζ - Λ₁ w) with hc₁
  set c₂ : ℂ → ℂ := fun ζ => u * Complex.exp (Λ₂ ζ - Λ₂ w) with hc₂
  have hc₁w : c₁ w = u := by simp [hc₁]
  have hc₂w : c₂ w = u := by simp [hc₂]
  have hc₁d : ∀ ζ ∈ U, HasDerivAt c₁ (lam₁ ζ * c₁ ζ) ζ :=
    fun ζ hζ => linear_char_hasDerivAt hΛ₁ hζ
  have hc₂d : ∀ ζ ∈ U, HasDerivAt c₂ (lam₂ ζ * c₂ ζ) ζ :=
    fun ζ hζ => linear_char_hasDerivAt hΛ₂ hζ
  have hcb1 : ∀ ζ ∈ U, ‖lam₁ ζ * c₁ ζ - lateralDiag L upper q₀ R₁ (w / 2) a ζ * c₁ ζ‖ ≤
      neighborC S / ‖ζ‖ * ‖c₁ ζ‖ := fun ζ hζ => by
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hdiag1 ζ hζ) (norm_nonneg _)
  have hcb2 : ∀ ζ ∈ U, ‖lam₂ ζ * c₂ ζ - lateralDiag L upper q₀ R₁ (w / 2) a ζ * c₂ ζ‖ ≤
      neighborC S / ‖ζ‖ * ‖c₂ ζ‖ := fun ζ hζ => by
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hdiag2 ζ hζ) (norm_nonneg _)
  have hTc : ∀ (k : Fin 4) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ((k : ℕ) < 3 ∨ s < 1) →
      PathTransport μ (lateralDiag L upper q₀ R₁ (w / 2) a) (neighborC S) U (γ 0)
        (charPathPoint γ k s)
        (Real.exp (400 * neighborC S) * (1 + charPathLength γ k s / ‖w‖) ^ (96 * neighborC S)) :=
    fun k s hs hks => charPath_transport (neighborC_nonneg S) hμ hwpos hγU hγlow k hs hks
  -- the phase of the diagonal coefficient along the path
  have hμexp : ∀ (k : Fin 4) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ((k : ℕ) < 3 ∨ s < 1) →
      (μ (charPathPoint γ k s) - μ w).re ≤ -(charPathLength γ k s / 5) := by
    intro k s hs hks
    have hV' : ∀ (j : Fin 4) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → (j < k ∨ (j = k ∧ t ≤ s)) →
        charPathPoint γ j t ∈ U := by
      intro j t ht hjt
      apply hγU j t ht
      rcases hjt with hjk | ⟨rfl, hts⟩
      · left
        have h1 : (j : ℕ) < (k : ℕ) := hjk
        have h2 := k.isLt
        omega
      · rcases hks with hk | hs1
        · exact Or.inl hk
        · exact Or.inr (lt_of_le_of_lt hts hs1)
    have hF := ftc_path_gen (F := μ) (f := lateralDiag L upper q₀ R₁ (w / 2) a) (V := U) k hs
      hV' hμ hμcont
    rw [hγ0] at hF
    rw [hF]
    exact charPath_diagGain L upper hq hR hz hre haZ hγ0
      (fun j t ht => ⟨(hγpath j t ht).1, (hγpath j t ht).2.1, (hγpath j t ht).2.2.2.1⟩) k hs
  -- the linear characteristics stay small along the path
  have hρ8 : ρf * Real.exp (400 * neighborC S) * K₁ = 1 / 8 := by
    have hK₁ne : K₁ ≠ 0 := ne_of_gt (by linarith)
    rw [hρf]
    field_simp
  have hK0K1 : K₀ ≤ K₁ := by rw [hK₁]; exact le_max_left _ _
  have hsmall_bound : ∀ x : ℝ, ‖u‖ * (Real.exp (400 * neighborC S) * K₀) ≤ L.stateRadius / 8 := by
    intro x
    have h1 : ‖u‖ * (Real.exp (400 * neighborC S) * K₀) ≤
        ρf * L.stateRadius * (Real.exp (400 * neighborC S) * K₁) :=
      mul_le_mul hu (mul_le_mul_of_nonneg_left hK0K1 (Real.exp_pos _).le)
        (by positivity) (by positivity)
    have h2 : ρf * L.stateRadius * (Real.exp (400 * neighborC S) * K₁) = L.stateRadius / 8 := by
      calc ρf * L.stateRadius * (Real.exp (400 * neighborC S) * K₁)
          = L.stateRadius * (ρf * Real.exp (400 * neighborC S) * K₁) := by ring
        _ = L.stateRadius * (1 / 8) := by rw [hρ8]
        _ = L.stateRadius / 8 := by ring
    linarith
  have hsmallc : ∀ (k : Fin 4) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ((k : ℕ) < 3 ∨ s < 1) →
      ‖c₁ (charPathPoint γ k s)‖ ≤ L.stateRadius / 8 ∧
        ‖c₂ (charPathPoint γ k s)‖ ≤ L.stateRadius / 8 := by
    intro k s hs hks
    have hℓ := charPathLength_nonneg γ k hs
    have hfb := path_factor_bound hℓ hm1.le (neighborC_nonneg S) hdec₀
    have hexpμ := Real.exp_le_exp.mpr (hμexp k s hs hks)
    have hΓ : 0 ≤ Real.exp (400 * neighborC S) * (1 + charPathLength γ k s / ‖w‖) ^ (96 * neighborC S) :=
      by positivity
    constructor
    · have e1 := (hTc k s hs hks).2 c₁ (fun ζ => lam₁ ζ * c₁ ζ) hc₁d hcb1
      rw [hγ0, hc₁w] at e1
      have e2 : ‖u‖ * Real.exp ((μ (charPathPoint γ k s) - μ w).re) *
          (Real.exp (400 * neighborC S) * (1 + charPathLength γ k s / ‖w‖) ^ (96 * neighborC S)) ≤
          ‖u‖ * (Real.exp (400 * neighborC S) * K₀) := by
        calc _ ≤ ‖u‖ * Real.exp (-(charPathLength γ k s / 5)) *
              (Real.exp (400 * neighborC S) * (1 + charPathLength γ k s / ‖w‖) ^ (96 * neighborC S)) := by
              gcongr
          _ = ‖u‖ * (Real.exp (-(charPathLength γ k s / 5)) *
              (Real.exp (400 * neighborC S) * (1 + charPathLength γ k s / ‖w‖) ^ (96 * neighborC S))) := by
              ring
          _ ≤ ‖u‖ * (Real.exp (400 * neighborC S) * K₀) := by gcongr
      linarith [hsmall_bound 0]
    · have e1 := (hTc k s hs hks).2 c₂ (fun ζ => lam₂ ζ * c₂ ζ) hc₂d hcb2
      rw [hγ0, hc₂w] at e1
      have e2 : ‖u‖ * Real.exp ((μ (charPathPoint γ k s) - μ w).re) *
          (Real.exp (400 * neighborC S) * (1 + charPathLength γ k s / ‖w‖) ^ (96 * neighborC S)) ≤
          ‖u‖ * (Real.exp (400 * neighborC S) * K₀) := by
        calc _ ≤ ‖u‖ * Real.exp (-(charPathLength γ k s / 5)) *
              (Real.exp (400 * neighborC S) * (1 + charPathLength γ k s / ‖w‖) ^ (96 * neighborC S)) := by
              gcongr
          _ = ‖u‖ * (Real.exp (-(charPathLength γ k s / 5)) *
              (Real.exp (400 * neighborC S) * (1 + charPathLength γ k s / ‖w‖) ^ (96 * neighborC S))) := by
              ring
          _ ≤ ‖u‖ * (Real.exp (400 * neighborC S) * K₀) := by gcongr
      linarith [hsmall_bound 0]
  -- the fiber changes at the two outer moduli along the coefficient path
  set V : Set ℂ := {ζ | ζ ∈ U ∧ ‖c₁ ζ‖ < L.stateRadius / 2 ∧ ‖c₂ ζ‖ < L.stateRadius / 2} with hV
  have hγV : ∀ (k : Fin 4) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ((k : ℕ) < 3 ∨ s < 1) →
      charPathPoint γ k s ∈ V := by
    intro k s hs hks
    obtain ⟨h1, h2⟩ := hsmallc k s hs hks
    exact ⟨hγU k s hs hks, by linarith, by linarith⟩
  have hVU : ∀ ζ ∈ V, ζ ∈ U := fun ζ hζ => hζ.1
  have hVc1 : ∀ ζ ∈ V, ‖c₁ ζ‖ < L.stateRadius / 2 := fun ζ hζ => hζ.2.1
  have hVc2 : ∀ ζ ∈ V, ‖c₂ ζ‖ < L.stateRadius / 2 := fun ζ hζ => hζ.2.2
  have hne : ∀ ζ ∈ U, ζ ≠ 0 := by
    intro ζ hζ h0
    have h1 := (polygon_arc_facts L.geometry upper hq1 hR).1 ζ hζ
    rw [h0, norm_zero] at h1
    have h2 : 0 < L.geometry.obstacle * q₀ / 2 :=
      div_pos (mul_pos L.geometry.obstacle_positive hq0) two_pos
    linarith
  set g₁ : ℂ → ℂ := fun ζ => L.transform upper q₀ R₁ (w / 2, ζ, a) (c₁ ζ) with hg₁
  set g₂ : ℂ → ℂ := fun ζ => L.transform upper q₀ R₂ (w / 2, ζ, a) (c₂ ζ) with hg₂
  have hg₁d : ∀ ζ ∈ V, HasDerivAt g₁
      (additiveAEquation L.geometry S upper q₀ R₁ (w / 2, ζ, a) (g₁ ζ)) ζ :=
    fun ζ hζ => transform_hasDerivAt_along L hq hR (hdom1 ζ (hVU ζ hζ))
      (by linarith [hVc1 ζ hζ]) (hc₁d ζ (hVU ζ hζ)) rfl
  have hg₂d : ∀ ζ ∈ V, HasDerivAt g₂
      (additiveAEquation L.geometry S upper q₀ R₂ (w / 2, ζ, a) (g₂ ζ)) ζ :=
    fun ζ hζ => transform_hasDerivAt_along L hq hqR2 (hdom2 ζ (hVU ζ hζ))
      (by linarith [hVc2 ζ hζ]) (hc₂d ζ (hVU ζ hζ)) rfl
  have hgb1 : ∀ ζ ∈ V, ‖g₁ ζ‖ ≤ S.stateRadius / 2 := fun ζ hζ =>
    (fiber_transform_norm_bound L hq hR (hdom1 ζ (hVU ζ hζ)) (c := c₁ ζ)
      (by linarith [hVc1 ζ hζ])).trans (by linarith [hrS])
  have hgb2 : ∀ ζ ∈ V, ‖g₂ ζ‖ ≤ S.stateRadius / 2 := fun ζ hζ =>
    (fiber_transform_norm_bound L hq hqR2 (hdom2 ζ (hVU ζ hζ)) (c := c₂ ζ)
      (by linarith [hVc2 ζ hζ])).trans (by linarith [hrS])
  have hhb : ∀ ζ ∈ V, ‖(additiveAEquation L.geometry S upper q₀ R₁ (w / 2, ζ, a) (g₁ ζ) -
      additiveAEquation L.geometry S upper q₀ R₂ (w / 2, ζ, a) (g₂ ζ)) -
      lateralDiag L upper q₀ R₁ (w / 2) a ζ * (g₁ ζ - g₂ ζ)‖ ≤
      neighborC S / ‖ζ‖ * ‖g₁ ζ - g₂ ζ‖ := by
    intro ζ hζ
    have hζU := hVU ζ hζ
    rw [heqagree ζ hζU (g₂ ζ)]
    exact equation_diff_bound L hq hR (hdom1 ζ hζU) (hne ζ hζU) (hgb1 ζ hζ) (hgb2 ζ hζ)
  set h : ℂ → ℂ := fun ζ => g₁ ζ - g₂ ζ with hh
  set h' : ℂ → ℂ := fun ζ => additiveAEquation L.geometry S upper q₀ R₁ (w / 2, ζ, a) (g₁ ζ) -
    additiveAEquation L.geometry S upper q₀ R₂ (w / 2, ζ, a) (g₂ ζ) with hh'
  have hhd : ∀ ζ ∈ V, HasDerivAt h (h' ζ) ζ := fun ζ hζ => (hg₁d ζ hζ).sub (hg₂d ζ hζ)
  have hμV : ∀ ζ ∈ V, HasDerivAt μ (lateralDiag L upper q₀ R₁ (w / 2) a ζ) ζ :=
    fun ζ hζ => hμ ζ (hVU ζ hζ)
  have hhT : ∀ (k : Fin 4) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ((k : ℕ) < 3 ∨ s < 1) →
      PathTransport μ (lateralDiag L upper q₀ R₁ (w / 2) a) (neighborC S) V (γ 0)
        (charPathPoint γ k s)
        (Real.exp (400 * neighborC S) * (1 + charPathLength γ k s / ‖w‖) ^ (96 * neighborC S)) :=
    fun k s hs hks => charPath_transport (neighborC_nonneg S) hμV hwpos hγV hγlow k hs hks
  -- the transport inequality for the difference of the two fiber changes, before the vertex
  have hstar : ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 → s < 1 →
      ‖h w‖ ≤ ‖h (charPathPoint γ 3 s)‖ * Real.exp (-(μ (charPathPoint γ 3 s) - μ w).re) *
        (Real.exp (400 * neighborC S) * (1 + charPathLength γ 3 s / ‖w‖) ^ (96 * neighborC S)) := by
    intro s hs hs1
    have h2 := ((hhT 3 s hs (Or.inr hs1)).2 h h' hhd hhb).2
    rw [hγ0] at h2
    exact h2
  -- the vertex limit s → 1⁻ of the characteristics and of the transported difference
  set v := fiberVertex L R₁ with hv
  have hpt1 : charPathPoint γ 3 1 = v := by
    rw [charPathPoint_one']; exact hγ4
  have hPa : AnalyticAt ℂ (fun ζ : ℂ => ((w / 2, ζ, a) : AdditiveLateralPoint S)) v :=
    analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
  have hμdv : AnalyticAt ℂ (lateralDiag L upper q₀ R₁ (w / 2) a) v := by
    have hZ := (slope_entry_analytic L (upper := upper) hq hR).2.2 (Fin.last S.slow.count) _ hvdom1
    exact analyticAt_const.mul (analyticAt_const.add
      (AnalyticAt.comp (f := fun ζ : ℂ => ((w / 2, ζ, a) : AdditiveLateralPoint S)) (x := v) hZ hPa))
  have hlam₁v : AnalyticAt ℂ lam₁ v :=
    AnalyticAt.comp (f := fun ζ : ℂ => ((w / 2, ζ, a) : AdditiveLateralPoint S)) (x := v)
      ((slope_entry_analytic L (upper := upper) hq hR).2.1 _ hvdom1) hPa
  have hlam₂v : AnalyticAt ℂ lam₂ v :=
    AnalyticAt.comp (f := fun ζ : ℂ => ((w / 2, ζ, a) : AdditiveLateralPoint S)) (x := v)
      ((slope_entry_analytic L (upper := upper) hq hqR2).2.1 _ hvdom2) hPa
  have hAseg : ∀ F : ℂ → ℂ, AnalyticOnNhd ℂ F U → AnalyticAt ℂ F v →
      ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ F (charPathPoint γ 3 t) := by
    intro F hF hFv t ht
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1, hpt1]; exact hFv
    · exact hF _ (hγU 3 t ht (Or.inr h1))
  have hV3 : ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 → s < 1 → ∀ (j : Fin 4) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      (j < 3 ∨ (j = 3 ∧ t ≤ s)) → charPathPoint γ j t ∈ U := by
    intro s hs hs1 j t ht hjt
    apply hγU j t ht
    rcases hjt with hj | ⟨rfl, hts⟩
    · exact Or.inl (show (j : ℕ) < 3 from hj)
    · exact Or.inr (lt_of_le_of_lt hts hs1)
  have hfilt : nhdsWithin (1 : ℝ) (Set.Iio 1) ≤ nhdsWithin (1 : ℝ) (Set.Icc 0 1) :=
    nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one)
  have hev : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) := Ioo_mem_nhdsLT zero_lt_one
  have hA₁t : Filter.Tendsto (fun s => charPathIntegral lam₁ γ 3 s) (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (nhds (charPathIntegral lam₁ γ 3 1)) :=
    ((charPathIntegral_three_continuousOn γ (hAseg lam₁ hlam₁an hlam₁v) 1 ⟨zero_le_one, le_rfl⟩).tendsto).mono_left hfilt
  have hA₂t : Filter.Tendsto (fun s => charPathIntegral lam₂ γ 3 s) (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (nhds (charPathIntegral lam₂ γ 3 1)) :=
    ((charPathIntegral_three_continuousOn γ (hAseg lam₂ hlam₂an hlam₂v) 1 ⟨zero_le_one, le_rfl⟩).tendsto).mono_left hfilt
  have hJt : Filter.Tendsto (fun s => charPathIntegral (lateralDiag L upper q₀ R₁ (w / 2) a) γ 3 s)
      (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (nhds (charPathIntegral (lateralDiag L upper q₀ R₁ (w / 2) a) γ 3 1)) :=
    ((charPathIntegral_three_continuousOn γ (hAseg _ hμdAn hμdv) 1 ⟨zero_le_one, le_rfl⟩).tendsto).mono_left hfilt
  -- on the path, the characteristic is `u exp` of the integral of the linear slope
  have hcA₁ : ∀ s ∈ Set.Ioo (0 : ℝ) 1, c₁ (charPathPoint γ 3 s) =
      u * Complex.exp (charPathIntegral lam₁ γ 3 s) := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have hF := ftc_path_gen (F := Λ₁) (f := lam₁) (V := U) 3 hs' (hV3 s hs' hs.2) hΛ₁
      hlam₁an.continuousOn
    rw [hγ0] at hF
    show u * Complex.exp (Λ₁ (charPathPoint γ 3 s) - Λ₁ w) = _
    rw [hF]
  have hcA₂ : ∀ s ∈ Set.Ioo (0 : ℝ) 1, c₂ (charPathPoint γ 3 s) =
      u * Complex.exp (charPathIntegral lam₂ γ 3 s) := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have hF := ftc_path_gen (F := Λ₂) (f := lam₂) (V := U) 3 hs' (hV3 s hs' hs.2) hΛ₂
      hlam₂an.continuousOn
    rw [hγ0] at hF
    show u * Complex.exp (Λ₂ (charPathPoint γ 3 s) - Λ₂ w) = _
    rw [hF]
  have hc₁lim : Filter.Tendsto (fun s => c₁ (charPathPoint γ 3 s)) (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (nhds (u * Complex.exp (charPathIntegral lam₁ γ 3 1))) := by
    have h := (tendsto_const_nhds (x := u)).mul ((Complex.continuous_exp.tendsto _).comp hA₁t)
    exact Filter.Tendsto.congr' (by filter_upwards [hev] with s hs; exact (hcA₁ s hs).symm) h
  have hc₂lim : Filter.Tendsto (fun s => c₂ (charPathPoint γ 3 s)) (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (nhds (u * Complex.exp (charPathIntegral lam₂ γ 3 1))) := by
    have h := (tendsto_const_nhds (x := u)).mul ((Complex.continuous_exp.tendsto _).comp hA₂t)
    exact Filter.Tendsto.congr' (by filter_upwards [hev] with s hs; exact (hcA₂ s hs).symm) h
  have hcont_pt : Continuous fun s : ℝ => charPathPoint γ 3 s := by
    unfold charPathPoint; fun_prop
  have hpt_lim : Filter.Tendsto (fun s : ℝ => charPathPoint γ 3 s) (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (nhds v) := by
    have h : Filter.Tendsto (fun s : ℝ => charPathPoint γ 3 s) (nhdsWithin (1 : ℝ) (Set.Iio 1))
        (nhds (charPathPoint γ 3 1)) :=
      (hcont_pt.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    rw [hpt1] at h
    exact h
  have hx_lim : Filter.Tendsto (fun s : ℝ => ((w / 2, charPathPoint γ 3 s, a) : AdditiveLateralPoint S))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds ((w / 2, v, a) : AdditiveLateralPoint S)) :=
    tendsto_const_nhds.prodMk_nhds (hpt_lim.prodMk_nhds tendsto_const_nhds)
  -- the path factor and the characteristic bounds for s < 1
  obtain ⟨Γt, hΓt⟩ : ∃ G : ℝ, G = Real.exp (400 * neighborC S) *
      (1 + charPathLength γ 3 1 / ‖w‖) ^ (96 * neighborC S) := ⟨_, rfl⟩
  have hΓmono : ∀ s ∈ Icc (0 : ℝ) 1, Real.exp (400 * neighborC S) *
      (1 + charPathLength γ 3 s / ‖w‖) ^ (96 * neighborC S) ≤ Γt := by
    intro s hs
    rw [hΓt]
    have hℓ := charPathLength_nonneg γ 3 hs
    have hle : charPathLength γ 3 s / ‖w‖ ≤ charPathLength γ 3 1 / ‖w‖ :=
      div_le_div_of_nonneg_right (charPathLength_three_mono γ hs) hwpos.le
    have hC : 0 ≤ 96 * neighborC S := by have := neighborC_nonneg S; linarith
    have hb : 0 ≤ 1 + charPathLength γ 3 s / ‖w‖ := by
      have := div_nonneg hℓ hwpos.le; linarith
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb (by linarith) hC) (Real.exp_pos _).le
  have hcbd1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ‖c₁ (charPathPoint γ 3 s)‖ ≤
      ‖u‖ * Real.exp (μ (charPathPoint γ 3 s) - μ w).re * Γt := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have e := (hTc 3 s hs' (Or.inr hs.2)).2 c₁ (fun ζ => lam₁ ζ * c₁ ζ) hc₁d hcb1
    rw [hγ0, hc₁w] at e
    exact e.1.trans (mul_le_mul_of_nonneg_left (hΓmono s hs') (by positivity))
  have hcbd2 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ‖c₂ (charPathPoint γ 3 s)‖ ≤
      ‖u‖ * Real.exp (μ (charPathPoint γ 3 s) - μ w).re * Γt := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have e := (hTc 3 s hs' (Or.inr hs.2)).2 c₂ (fun ζ => lam₂ ζ * c₂ ζ) hc₂d hcb2
    rw [hγ0, hc₂w] at e
    exact e.1.trans (mul_le_mul_of_nonneg_left (hΓmono s hs') (by positivity))
  -- the phase of the transported difference along the path
  have hμpt : ∀ s ∈ Set.Ioo (0 : ℝ) 1, μ (charPathPoint γ 3 s) - μ w =
      charPathIntegral (lateralDiag L upper q₀ R₁ (w / 2) a) γ 3 s := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have hF := ftc_path_gen (F := μ) (f := lateralDiag L upper q₀ R₁ (w / 2) a) (V := U) 3 hs'
      (hV3 s hs' hs.2) hμ hμcont
    rw [hγ0] at hF
    exact hF
  have hμre : Filter.Tendsto (fun s => (μ (charPathPoint γ 3 s) - μ w).re)
      (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (nhds (charPathIntegral (lateralDiag L upper q₀ R₁ (w / 2) a) γ 3 1).re) := by
    have h := (Complex.continuous_re.tendsto _).comp hJt
    refine Filter.Tendsto.congr' ?_ h
    filter_upwards [hev] with s hs
    show (charPathIntegral (lateralDiag L upper q₀ R₁ (w / 2) a) γ 3 s).re =
      (μ (charPathPoint γ 3 s) - μ w).re
    rw [hμpt s hs]
  -- the limiting characteristics
  have hcinf₁s : ‖u * Complex.exp (charPathIntegral lam₁ γ 3 1)‖ ≤ L.stateRadius / 8 :=
    le_of_tendsto hc₁lim.norm (by
      filter_upwards [hev] with s hs
      exact (hsmallc 3 s ⟨hs.1.le, hs.2.le⟩ (Or.inr hs.2)).1)
  have hcinf₂s : ‖u * Complex.exp (charPathIntegral lam₂ γ 3 1)‖ ≤ L.stateRadius / 8 :=
    le_of_tendsto hc₂lim.norm (by
      filter_upwards [hev] with s hs
      exact (hsmallc 3 s ⟨hs.1.le, hs.2.le⟩ (Or.inr hs.2)).2)
  have hcinf₁b : ‖u * Complex.exp (charPathIntegral lam₁ γ 3 1)‖ ≤
      ‖u‖ * Real.exp (charPathIntegral (lateralDiag L upper q₀ R₁ (w / 2) a) γ 3 1).re * Γt := by
    have hR := (tendsto_const_nhds (x := ‖u‖)).mul ((Real.continuous_exp.tendsto _).comp hμre) |>.mul
      (tendsto_const_nhds (x := Γt))
    exact le_of_tendsto_of_tendsto hc₁lim.norm hR (by
      filter_upwards [hev] with s hs
      exact hcbd1 s hs)
  have hcinf₂b : ‖u * Complex.exp (charPathIntegral lam₂ γ 3 1)‖ ≤
      ‖u‖ * Real.exp (charPathIntegral (lateralDiag L upper q₀ R₁ (w / 2) a) γ 3 1).re * Γt := by
    have hR := (tendsto_const_nhds (x := ‖u‖)).mul ((Real.continuous_exp.tendsto _).comp hμre) |>.mul
      (tendsto_const_nhds (x := Γt))
    exact le_of_tendsto_of_tendsto hc₂lim.norm hR (by
      filter_upwards [hev] with s hs
      exact hcbd2 s hs)
  -- the graph difference and the linear slope difference along the path
  obtain ⟨ε₀, hε₀⟩ : ∃ e : ℝ, e = Kn₀ * (1 + R₁) ^ P₀ * Real.exp (-c₀ * R₁) := ⟨_, rfl⟩
  have hε₀0 : 0 ≤ ε₀ := by
    rw [hε₀]
    exact mul_nonneg (mul_nonneg hKn₀.le (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le
  have hgraphall := hgd upper q₀ R₁ R₂ w a γ hq hR hRR hR2 hz hw hre hwR hang haZ ha hγ0 hγ4 hγpath
  have hJre : ∀ (j : Fin 4) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      (charPathIntegral (lateralDiag L upper q₀ R₁ (w / 2) a) γ j t).re ≤ 0 := by
    intro j t ht
    have hd := charPath_diagGain L upper hq hR hz hre haZ hγ0
      (fun j' t' ht' => ⟨(hγpath j' t' ht').1, (hγpath j' t' ht').2.1, (hγpath j' t' ht').2.2.2.1⟩) j ht
    have hℓ := charPathLength_nonneg γ j ht
    linarith
  have hδ : ∀ (j : Fin 4) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ‖L.graph upper q₀ R₁ (w / 2, charPathPoint γ j t, a) -
        L.graph upper q₀ R₂ (w / 2, charPathPoint γ j t, a)‖ ≤ ε₀ := by
    intro j t ht
    have h := hgraphall j t ht
    rw [← hε₀] at h
    have he : Real.exp (charPathIntegral (lateralDiag L upper q₀ R₁ (w / 2) a) γ j t).re ≤ 1 :=
      Real.exp_le_one_iff.mpr (hJre j t ht)
    calc _ ≤ ε₀ * Real.exp (charPathIntegral (lateralDiag L upper q₀ R₁ (w / 2) a) γ j t).re := h
      _ ≤ ε₀ * 1 := mul_le_mul_of_nonneg_left he hε₀0
      _ = ε₀ := mul_one _
  have hpos3 : 0 < ‖w‖ / 3 := by linarith
  have hlamdiff : ∀ (j : Fin 4) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ((j : ℕ) < 3 ∨ t < 1) →
      ‖lam₁ (charPathPoint γ j t) - lam₂ (charPathPoint γ j t)‖ ≤ neighborCs S * ε₀ / (‖w‖ / 3) := by
    intro j t ht hjt
    have hζ := hγU j t ht hjt
    rw [hlam₂eq _ hζ]
    have hv₁ : ‖L.graph upper q₀ R₁ (w / 2, charPathPoint γ j t, a)‖ ≤ S.stateRadius / 4 := by
      have := hgr1 _ hζ; linarith
    have hv₂ : ‖L.graph upper q₀ R₂ (w / 2, charPathPoint γ j t, a)‖ ≤ S.stateRadius / 4 := by
      have := hgr2 _ hζ; linarith
    have h1 : ‖lam₁ (charPathPoint γ j t) - additiveALinearSlope L.geometry S upper q₀ R₁
        (w / 2, charPathPoint γ j t, a) (L.graph upper q₀ R₂ (w / 2, charPathPoint γ j t, a))‖ ≤
        neighborCs S * ‖L.graph upper q₀ R₁ (w / 2, charPathPoint γ j t, a) -
          L.graph upper q₀ R₂ (w / 2, charPathPoint γ j t, a)‖ / ‖charPathPoint γ j t‖ :=
      linear_slope_difference_bound L hq hR (hdom1 _ hζ) hv₁ hv₂
    have hlow := (hγlow j t ht).1
    have hδt := hδ j t ht
    calc _ ≤ _ := h1
      _ ≤ neighborCs S * ε₀ / ‖charPathPoint γ j t‖ := by
          apply div_le_div_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left hδt hCs0
      _ ≤ neighborCs S * ε₀ / (‖w‖ / 3) :=
          div_le_div_of_nonneg_left (mul_nonneg hCs0 hε₀0) hpos3 hlow
  -- the primitives of the linear slopes and their difference
  have hLam₁ : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      Λ₁ (charPathPoint γ 3 s) - Λ₁ w = charPathIntegral lam₁ γ 3 s := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have hF := ftc_path_gen (F := Λ₁) (f := lam₁) (V := U) 3 hs' (hV3 s hs' hs.2) hΛ₁
      hlam₁an.continuousOn
    rw [hγ0] at hF
    exact hF
  have hLam₂ : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      Λ₂ (charPathPoint γ 3 s) - Λ₂ w = charPathIntegral lam₂ γ 3 s := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have hF := ftc_path_gen (F := Λ₂) (f := lam₂) (V := U) 3 hs' (hV3 s hs' hs.2) hΛ₂
      hlam₂an.continuousOn
    rw [hγ0] at hF
    exact hF
  have hLamD : ∀ s ∈ Set.Ioo (0 : ℝ) 1, charPathIntegral (fun ζ => lam₁ ζ - lam₂ ζ) γ 3 s =
      charPathIntegral lam₁ γ 3 s - charPathIntegral lam₂ γ 3 s := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have hD : ∀ ζ ∈ U, HasDerivAt (fun ζ => Λ₁ ζ - Λ₂ ζ) ((fun ζ => lam₁ ζ - lam₂ ζ) ζ) ζ :=
      fun ζ hζ => (hΛ₁ ζ hζ).sub (hΛ₂ ζ hζ)
    have hF := ftc_path_gen (F := fun ζ => Λ₁ ζ - Λ₂ ζ) (f := fun ζ => lam₁ ζ - lam₂ ζ) (V := U) 3
      hs' (hV3 s hs' hs.2) hD (hlam₁an.continuousOn.sub hlam₂an.continuousOn)
    rw [hγ0] at hF
    have h1 := hLam₁ s hs
    have h2 := hLam₂ s hs
    linear_combination -hF + h1 - h2
  have hdiffA : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ‖charPathIntegral lam₁ γ 3 s - charPathIntegral lam₂ γ 3 s‖ ≤
        neighborCs S * ε₀ / (‖w‖ / 3) * charPathLength γ 3 s := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    rw [← hLamD s hs]
    exact norm_charPathIntegral_le (fun ζ => lam₁ ζ - lam₂ ζ) γ 3 hs' (fun j t ht hjt => by
      apply hlamdiff j t ht
      rcases hjt with h | ⟨rfl, h⟩
      · exact Or.inl (show (j : ℕ) < 3 from h)
      · exact Or.inr (lt_of_le_of_lt h hs.2))
  have hBlim : ‖charPathIntegral lam₁ γ 3 1 - charPathIntegral lam₂ γ 3 1‖ ≤
      neighborCs S * ε₀ / (‖w‖ / 3) * charPathLength γ 3 1 := by
    have hT : Filter.Tendsto (fun s => ‖charPathIntegral lam₁ γ 3 s - charPathIntegral lam₂ γ 3 s‖)
        (nhdsWithin (1 : ℝ) (Set.Iio 1))
        (nhds ‖charPathIntegral lam₁ γ 3 1 - charPathIntegral lam₂ γ 3 1‖) :=
      (hA₁t.sub hA₂t).norm
    refine le_of_tendsto hT ?_
    filter_upwards [hev] with s hs
    exact (hdiffA s hs).trans (mul_le_mul_of_nonneg_left
      (charPathLength_three_mono γ ⟨hs.1.le, hs.2.le⟩)
      (div_nonneg (mul_nonneg hCs0 hε₀0) hpos3.le))
  have hℓtot : charPathLength γ 3 1 ≤ 3 * (L.geometry.factor + 2) * R₁ :=
    (hγpath 3 1 ⟨zero_le_one, le_rfl⟩).2.2.2.2
  have hMle : neighborCs S * ε₀ / (‖w‖ / 3) ≤ 3 * neighborCs S * ε₀ := by
    rw [div_le_iff₀ hpos3]
    have e : 3 * neighborCs S * ε₀ * (‖w‖ / 3) = neighborCs S * ε₀ * ‖w‖ := by ring
    rw [e]
    exact le_mul_of_one_le_right (mul_nonneg hCs0 hε₀0) hm1.le
  have hBε : ‖charPathIntegral lam₁ γ 3 1 - charPathIntegral lam₂ γ 3 1‖ ≤
      9 * neighborCs S * (L.geometry.factor + 2) * R₁ * ε₀ := by
    refine hBlim.trans ?_
    have hℓ0 := charPathLength_nonneg γ 3 ⟨zero_le_one, le_rfl⟩
    calc neighborCs S * ε₀ / (‖w‖ / 3) * charPathLength γ 3 1
        ≤ 3 * neighborCs S * ε₀ * (3 * (L.geometry.factor + 2) * R₁) :=
          mul_le_mul hMle hℓtot hℓ0 (by have := mul_nonneg hCs0 hε₀0; linarith)
      _ = 9 * neighborCs S * (L.geometry.factor + 2) * R₁ * ε₀ := by ring
  have hRε : R₁ * ε₀ ≤ Kn₀ * K₂ := by
    have hd := hdec₂ R₁ (by linarith)
    rw [hε₀]
    have hX : (0 : ℝ) < 1 + R₁ := by linarith
    have hpow : (1 + R₁) ^ (P₀ + 1) = (1 + R₁) ^ P₀ * (1 + R₁) := by
      rw [Real.rpow_add hX, Real.rpow_one]
    have hrp : 0 ≤ (1 + R₁) ^ P₀ := Real.rpow_nonneg hX.le _
    have hkey : 0 ≤ Kn₀ * (1 + R₁) ^ P₀ * Real.exp (-(c₀ * R₁)) :=
      mul_nonneg (mul_nonneg hKn₀.le hrp) (Real.exp_pos _).le
    have hneg : Real.exp (-c₀ * R₁) = Real.exp (-(c₀ * R₁)) := by rw [neg_mul]
    rw [hneg]
    calc R₁ * (Kn₀ * (1 + R₁) ^ P₀ * Real.exp (-(c₀ * R₁)))
        ≤ Kn₀ * (1 + R₁) ^ P₀ * (1 + R₁) * Real.exp (-(c₀ * R₁)) := by
          have e : Kn₀ * (1 + R₁) ^ P₀ * (1 + R₁) * Real.exp (-(c₀ * R₁)) =
              Kn₀ * (1 + R₁) ^ P₀ * Real.exp (-(c₀ * R₁)) +
                R₁ * (Kn₀ * (1 + R₁) ^ P₀ * Real.exp (-(c₀ * R₁))) := by ring
          rw [e]
          exact le_add_of_nonneg_left hkey
      _ = Kn₀ * ((1 + R₁) ^ (P₀ + 1) * Real.exp (-(c₀ * R₁))) := by rw [hpow]; ring
      _ ≤ Kn₀ * K₂ := mul_le_mul_of_nonneg_left hd hKn₀.le
  have hBbd : ‖charPathIntegral lam₁ γ 3 1 - charPathIntegral lam₂ γ 3 1‖ ≤ Bmax := by
    refine hBε.trans ?_
    rw [hBmax]
    have h9 : 0 ≤ 9 * neighborCs S * (L.geometry.factor + 2) := by
      have : 0 ≤ L.geometry.factor + 2 := by linarith
      exact mul_nonneg (mul_nonneg (by norm_num) hCs0) this
    calc 9 * neighborCs S * (L.geometry.factor + 2) * R₁ * ε₀
        = 9 * neighborCs S * (L.geometry.factor + 2) * (R₁ * ε₀) := by ring
      _ ≤ 9 * neighborCs S * (L.geometry.factor + 2) * (Kn₀ * K₂) :=
          mul_le_mul_of_nonneg_left hRε h9
      _ = 9 * neighborCs S * (L.geometry.factor + 2) * Kn₀ * K₂ := by ring
  set c₁inf := u * Complex.exp (charPathIntegral lam₁ γ 3 1) with hc₁inf
  set c₂inf := u * Complex.exp (charPathIntegral lam₂ γ 3 1) with hc₂inf
  set xv : AdditiveLateralPoint S := (w / 2, v, a) with hxv
  have hF₁_an : AnalyticAt ℂ (fun y : AdditiveLateralPoint S × ℂ => L.transform upper q₀ R₁ y.1 y.2)
      (xv, c₁inf) :=
    L.transform_analytic upper q₀ R₁ hq hR (xv, c₁inf) ⟨hvdom1, by linarith [hcinf₁s, hr0]⟩
  have hF₂_an : AnalyticAt ℂ (fun y : AdditiveLateralPoint S × ℂ => L.transform upper q₀ R₂ y.1 y.2)
      (xv, c₂inf) :=
    L.transform_analytic upper q₀ R₂ hq hqR2 (xv, c₂inf) ⟨hvdom2, by linarith [hcinf₂s, hr0]⟩
  have hg₁_lim : Filter.Tendsto (fun s => g₁ (charPathPoint γ 3 s)) (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (nhds (L.transform upper q₀ R₁ xv c₁inf)) :=
    hF₁_an.continuousAt.tendsto.comp (hx_lim.prodMk_nhds hc₁lim)
  have hg₂_lim : Filter.Tendsto (fun s => g₂ (charPathPoint γ 3 s)) (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (nhds (L.transform upper q₀ R₂ xv c₂inf)) :=
    hF₂_an.continuousAt.tendsto.comp (hx_lim.prodMk_nhds hc₂lim)
  have hh_lim : Filter.Tendsto (fun s => h (charPathPoint γ 3 s)) (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (nhds (L.transform upper q₀ R₁ xv c₁inf - L.transform upper q₀ R₂ xv c₂inf)) :=
    hg₁_lim.sub hg₂_lim
  set N := ‖L.transform upper q₀ R₁ xv c₁inf - L.transform upper q₀ R₂ xv c₂inf‖ with hN
  have hN_lim : Filter.Tendsto (fun s => ‖h (charPathPoint γ 3 s)‖) (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (nhds N) :=
    hh_lim.norm
  have hμre_neg : Filter.Tendsto (fun s => -(μ (charPathPoint γ 3 s) - μ w).re)
      (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (nhds (-(charPathIntegral (lateralDiag L upper q₀ R₁ (w / 2) a) γ 3 1).re)) :=
    hμre.neg
  have hexp_lim : Filter.Tendsto (fun s => Real.exp (-(μ (charPathPoint γ 3 s) - μ w).re))
      (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (nhds (Real.exp (-(charPathIntegral (lateralDiag L upper q₀ R₁ (w / 2) a) γ 3 1).re))) :=
    (Real.continuous_exp.tendsto _).comp hμre_neg
  have hprod_lim : Filter.Tendsto (fun s => ‖h (charPathPoint γ 3 s)‖ *
      Real.exp (-(μ (charPathPoint γ 3 s) - μ w).re) * Γt)
      (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (nhds (N * Real.exp (-(charPathIntegral (lateralDiag L upper q₀ R₁ (w / 2) a) γ 3 1).re) * Γt)) :=
    (hN_lim.mul hexp_lim).mul (tendsto_const_nhds (x := Γt))
  have hhw_le_lim : ‖h w‖ ≤ N * Real.exp (-(charPathIntegral (lateralDiag L upper q₀ R₁ (w / 2) a) γ 3 1).re) * Γt := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hprod_lim ?_
    filter_upwards [hev] with s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have h1 := hstar s hs' hs.2
    have h2 := hΓmono s hs'
    have hpos : 0 ≤ ‖h (charPathPoint γ 3 s)‖ * Real.exp (-(μ (charPathPoint γ 3 s) - μ w).re) := by positivity
    calc ‖h w‖ ≤ ‖h (charPathPoint γ 3 s)‖ * Real.exp (-(μ (charPathPoint γ 3 s) - μ w).re) *
          (Real.exp (400 * neighborC S) * (1 + charPathLength γ 3 s / ‖w‖) ^ (96 * neighborC S)) := h1
      _ ≤ ‖h (charPathPoint γ 3 s)‖ * Real.exp (-(μ (charPathPoint γ 3 s) - μ w).re) * Γt :=
          mul_le_mul_of_nonneg_left h2 hpos
  set e := Real.exp (charPathIntegral (lateralDiag L upper q₀ R₁ (w / 2) a) γ 3 1).re with he
  set ν := Real.exp (-(charPathIntegral (lateralDiag L upper q₀ R₁ (w / 2) a) γ 3 1).re) with hν
  have heν : e * ν = 1 := by
    rw [he, hν, ← Real.exp_add]
    have : (charPathIntegral (lateralDiag L upper q₀ R₁ (w / 2) a) γ 3 1).re +
        (-(charPathIntegral (lateralDiag L upper q₀ R₁ (w / 2) a) γ 3 1).re) = 0 := by ring
    rw [this, Real.exp_zero]
  set B₁ := 9 * neighborCs S * (L.geometry.factor + 2) * R₁ * ε₀ with hB₁
  set K := Real.exp Bmax with hK
  set T₁ := L.transform upper q₀ R₁ xv c₁inf
  set T₂ := L.transform upper q₀ R₂ xv c₂inf
  set G₁ := L.graph upper q₀ R₁ xv
  set G₂ := L.graph upper q₀ R₂ xv
  have hT₁ : ‖T₁ - (G₁ + c₁inf)‖ ≤ ‖c₁inf‖ ^ 2 / (4 * L.stateRadius) :=
    transform_quadratic_error L hq hR hvdom1 (by linarith [hcinf₁s, hr0])
  have hT₂ : ‖T₂ - (G₂ + c₂inf)‖ ≤ ‖c₂inf‖ ^ 2 / (4 * L.stateRadius) :=
    transform_quadratic_error L hq hqR2 hvdom2 (by linarith [hcinf₂s, hr0])
  have hGr : ‖G₁ - G₂‖ ≤ ε₀ * e := by
    have h := hgraphall 3 1 ⟨zero_le_one, le_rfl⟩
    rw [hpt1] at h
    rw [hε₀, he]
    exact h
  set Δ := charPathIntegral lam₁ γ 3 1 - charPathIntegral lam₂ γ 3 1 with hΔ
  have hΔeq : c₁inf - c₂inf = c₂inf * (Complex.exp Δ - 1) := by
    dsimp [c₁inf, c₂inf]
    have : charPathIntegral lam₁ γ 3 1 = charPathIntegral lam₂ γ 3 1 + Δ := by
      dsimp [Δ]; ring
    rw [this, Complex.exp_add]
    ring_nf
  have hΔnorm : ‖Complex.exp Δ - 1‖ ≤ 2 * B₁ * K := by
    have h1 := norm_exp_sub_one_le_all Δ
    have h2 : 2 * ‖Δ‖ * Real.exp ‖Δ‖ ≤ 2 * B₁ * K := by
      have hΔle : ‖Δ‖ ≤ B₁ := hBε
      have hΔBmax : ‖Δ‖ ≤ Bmax := hBbd
      have hexp : Real.exp ‖Δ‖ ≤ Real.exp Bmax := Real.exp_le_exp.mpr hΔBmax
      have hB₁pos : 0 ≤ B₁ := by
        have : 0 ≤ L.geometry.factor + 2 := by linarith
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCs0) this) hR0.le) hε₀0
      calc 2 * ‖Δ‖ * Real.exp ‖Δ‖ ≤ 2 * B₁ * Real.exp ‖Δ‖ := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔle (by norm_num)) (Real.exp_pos _).le
        _ ≤ 2 * B₁ * Real.exp Bmax := by
            exact mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 2 * B₁ * K := rfl
    exact h1.trans h2
  have hCc : ‖c₁inf - c₂inf‖ ≤ ‖c₂inf‖ * (2 * B₁ * K) := by
    calc ‖c₁inf - c₂inf‖ = ‖c₂inf * (Complex.exp Δ - 1)‖ := by rw [hΔeq]
      _ = ‖c₂inf‖ * ‖Complex.exp Δ - 1‖ := norm_mul _ _
      _ ≤ ‖c₂inf‖ * (2 * B₁ * K) := mul_le_mul_of_nonneg_left hΔnorm (norm_nonneg _)
  have hN_le : N ≤ ε₀ * e + ‖c₂inf‖ * (2 * B₁ * K) + (‖c₁inf‖ ^ 2 + ‖c₂inf‖ ^ 2) / (4 * L.stateRadius) := by
    have hsplit : T₁ - T₂ = (G₁ - G₂) + (c₁inf - c₂inf) + (T₁ - (G₁ + c₁inf)) - (T₂ - (G₂ + c₂inf)) := by ring
    rw [hN, hsplit]
    have hA := norm_sub_le ((G₁ - G₂) + (c₁inf - c₂inf) + (T₁ - (G₁ + c₁inf))) (T₂ - (G₂ + c₂inf))
    have hB := norm_add_le ((G₁ - G₂) + (c₁inf - c₂inf)) (T₁ - (G₁ + c₁inf))
    have hC := norm_add_le (G₁ - G₂) (c₁inf - c₂inf)
    have hdiv : (‖c₁inf‖ ^ 2 + ‖c₂inf‖ ^ 2) / (4 * L.stateRadius) =
        ‖c₁inf‖ ^ 2 / (4 * L.stateRadius) + ‖c₂inf‖ ^ 2 / (4 * L.stateRadius) := add_div _ _ _
    rw [hdiv]
    linarith [hA, hB, hC, hGr, hCc, hT₁, hT₂]
  have hB₁_nonneg : 0 ≤ B₁ := by
    have : 0 ≤ L.geometry.factor + 2 := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCs0) this) hR0.le) hε₀0
  have hlen0 := charPathLength_nonneg γ 3 ⟨zero_le_one, le_rfl⟩
  have h1len0 : 0 ≤ 1 + charPathLength γ 3 1 / ‖w‖ := by
    have := div_nonneg hlen0 hwpos.le; linarith
  have hG_nonneg : 0 ≤ Γt := by
    rw [hΓt]
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg h1len0 _)
  have hVbd := final_vertex_bound (e := e) (ν := ν) (G := Γt)
    (c₁ := ‖c₁inf‖) (c₂ := ‖c₂inf‖) (U₀ := ‖u‖) (N := N) (ε := ε₀) (B₁ := B₁) (K := K) (r := L.stateRadius)
    (Real.exp_pos _).le (Real.exp_pos _).le hG_nonneg (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    hε₀0 hB₁_nonneg (Real.exp_pos _).le hr0 heν hN_le hcinf₁b hcinf₂b
  have hhw_vertex : ‖h w‖ ≤ ε₀ * Γt + 2 * B₁ * K * ‖u‖ * Γt ^ 2 + ‖u‖ ^ 2 * e * Γt ^ 3 / (2 * L.stateRadius) :=
    hhw_le_lim.trans hVbd
  have hsub := norm_sub_le_charPathLength γ
  rw [hγ0, hγ4] at hsub
  have hnv : ‖fiberVertex L R₁‖ = L.geometry.factor * R₁ := norm_fiberVertex L hR0
  have htri : ‖fiberVertex L R₁‖ - ‖w‖ ≤ ‖fiberVertex L R₁ - w‖ := norm_sub_norm_le _ _
  have hℓgain : (L.geometry.factor - 1) * R₁ ≤ charPathLength γ 3 1 := by
    linarith [htri, hnv, hsub, hwR]
  have hJre_endpoint : (charPathIntegral (lateralDiag L upper q₀ R₁ (w / 2) a) γ 3 1).re ≤
      -((L.geometry.factor - 1) / 5 * R₁) := by
    have hd := charPath_diagGain L upper hq hR hz hre haZ hγ0
      (fun j' t' ht' => ⟨(hγpath j' t' ht').1, (hγpath j' t' ht').2.1, (hγpath j' t' ht').2.2.2.1⟩) 3 ⟨zero_le_one, le_rfl⟩
    linarith [hℓgain]
  have he_le : e ≤ Real.exp (-c * R₁) := by
    rw [he]
    refine Real.exp_le_exp.mpr (hJre_endpoint.trans ?_)
    have hc_le : c ≤ (L.geometry.factor - 1) / 5 := by rw [hc]; exact min_le_right _ _
    have : c * R₁ ≤ (L.geometry.factor - 1) / 5 * R₁ := mul_le_mul_of_nonneg_right hc_le hR0.le
    linarith
  set X := 1 + R₁ with hX
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hR₁X : R₁ ≤ X := by linarith
  have hR₁nonneg : 0 ≤ R₁ := by linarith
  have hlen_w : charPathLength γ 3 1 / ‖w‖ ≤ 3 * (L.geometry.factor + 2) * R₁ := by
    calc charPathLength γ 3 1 / ‖w‖ ≤ charPathLength γ 3 1 / 1 :=
        div_le_div_of_nonneg_left (charPathLength_nonneg γ 3 ⟨zero_le_one, le_rfl⟩) one_pos hm1.le
      _ = charPathLength γ 3 1 := div_one _
      _ ≤ 3 * (L.geometry.factor + 2) * R₁ := hℓtot
  have h1len_w : 1 + charPathLength γ 3 1 / ‖w‖ ≤ M * X := by
    have : 1 + 3 * (L.geometry.factor + 2) * R₁ ≤ (3 * (L.geometry.factor + 2) + 1) * (1 + R₁) := by
      have hfac : 0 ≤ 3 * (L.geometry.factor + 2) + R₁ := by linarith
      nlinarith
    rw [hM]
    linarith [hlen_w]
  have hΓt_le : Γt ≤ G₀ * X ^ (96 * neighborC S) := by
    rw [hΓt, hG₀]
    have hpow : (1 + charPathLength γ 3 1 / ‖w‖) ^ (96 * neighborC S) ≤
        (M * X) ^ (96 * neighborC S) :=
      Real.rpow_le_rpow h1len0 h1len_w (by linarith [hC0])
    rw [Real.mul_rpow (by linarith [hM1]) hXpos.le] at hpow
    calc Real.exp (400 * neighborC S) * (1 + charPathLength γ 3 1 / ‖w‖) ^ (96 * neighborC S)
        ≤ Real.exp (400 * neighborC S) * (M ^ (96 * neighborC S) * X ^ (96 * neighborC S)) := by gcongr
      _ = (Real.exp (400 * neighborC S) * M ^ (96 * neighborC S)) * X ^ (96 * neighborC S) := by ring
  have hc_le_c₀ : c ≤ c₀ := by rw [hc]; exact min_le_left _ _
  have hexp_c₀ : Real.exp (-c₀ * R₁) ≤ Real.exp (-c * R₁) := by
    refine Real.exp_le_exp.mpr ?_
    have : c * R₁ ≤ c₀ * R₁ := mul_le_mul_of_nonneg_right hc_le_c₀ hR0.le
    linarith
  have hX_p0 : X ^ (96 * neighborC S + P₀) ≤ X ^ P := by
    refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
    rw [hP]; linarith [hC0]
  have hterm1 : ε₀ * Γt ≤ (G₀ * Kn₀) * X ^ P * Real.exp (-c * R₁) := by
    rw [hε₀]
    have h1 : Kn₀ * X ^ P₀ * Real.exp (-c₀ * R₁) * Γt ≤
        Kn₀ * X ^ P₀ * Real.exp (-c * R₁) * (G₀ * X ^ (96 * neighborC S)) := by
      refine mul_le_mul ?_ hΓt_le (by positivity) ?_
      · exact mul_le_mul_of_nonneg_left hexp_c₀ (by positivity)
      · exact mul_nonneg (mul_nonneg hKn₀.le (Real.rpow_nonneg hXpos.le _)) (Real.exp_pos _).le
    have h2 : Kn₀ * X ^ P₀ * Real.exp (-c * R₁) * (G₀ * X ^ (96 * neighborC S)) =
        (G₀ * Kn₀) * (X ^ (96 * neighborC S) * X ^ P₀) * Real.exp (-c * R₁) := by ring
    have h3 : X ^ (96 * neighborC S) * X ^ P₀ = X ^ (96 * neighborC S + P₀) := by
      rw [← Real.rpow_add hXpos]
    rw [h2, h3] at h1
    refine h1.trans ?_
    have hGKn : 0 ≤ G₀ * Kn₀ := by positivity
    have hexp_pos : 0 ≤ Real.exp (-c * R₁) := (Real.exp_pos _).le
    gcongr
  have hu_le_r : ‖u‖ ≤ L.stateRadius := by
    calc ‖u‖ ≤ ρf * L.stateRadius := hu
      _ ≤ (1 / 4) * L.stateRadius := mul_le_mul_of_nonneg_right (hρf1.trans (by norm_num)) hr0.le
      _ ≤ 1 * L.stateRadius := by nlinarith [hr0]
      _ = L.stateRadius := one_mul _
  have hRε_le : R₁ * ε₀ ≤ Kn₀ * X ^ (P₀ + 1) * Real.exp (-c * R₁) := by
    rw [hε₀]
    have hpow : X * X ^ P₀ = X ^ (P₀ + 1) := by
      calc X * X ^ P₀ = X ^ (1 : ℝ) * X ^ P₀ := by rw [Real.rpow_one]
        _ = X ^ (1 + P₀) := by rw [← Real.rpow_add hXpos]
        _ = X ^ (P₀ + 1) := by rw [add_comm]
    calc R₁ * (Kn₀ * X ^ P₀ * Real.exp (-c₀ * R₁))
        ≤ X * (Kn₀ * X ^ P₀ * Real.exp (-c * R₁)) := by
          refine mul_le_mul hR₁X (mul_le_mul_of_nonneg_left hexp_c₀ (by positivity)) ?_ (by positivity)
          exact mul_nonneg (mul_nonneg hKn₀.le (Real.rpow_nonneg hXpos.le _)) (Real.exp_pos _).le
      _ = Kn₀ * (X * X ^ P₀) * Real.exp (-c * R₁) := by ring
      _ = Kn₀ * X ^ (P₀ + 1) * Real.exp (-c * R₁) := by rw [hpow]
  have hΓt2 : Γt ^ 2 ≤ G₀ ^ 2 * X ^ (192 * neighborC S) := by
    have hG_sq : (G₀ * X ^ (96 * neighborC S)) ^ 2 = G₀ ^ 2 * (X ^ (96 * neighborC S)) ^ 2 := mul_pow _ _ _
    have hX_sq : (X ^ (96 * neighborC S)) ^ 2 = X ^ (192 * neighborC S) := by
      rw [sq, ← Real.rpow_add hXpos]
      congr 1; ring
    calc Γt ^ 2 ≤ (G₀ * X ^ (96 * neighborC S)) ^ 2 := by
          exact pow_le_pow_left₀ (by positivity) hΓt_le 2
      _ = G₀ ^ 2 * X ^ (192 * neighborC S) := by rw [hG_sq, hX_sq]
  have hX_p1 : X ^ (192 * neighborC S + P₀ + 1) ≤ X ^ P := by
    refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
    rw [hP]; linarith [hC0]
  have hterm2 : 2 * B₁ * K * ‖u‖ * Γt ^ 2 ≤
      (18 * neighborCs S * (L.geometry.factor + 2) * Real.exp Bmax * L.stateRadius * G₀ ^ 2 * Kn₀) *
        X ^ P * Real.exp (-c * R₁) := by
    rw [hB₁, hK]
    have hfac18 : 2 * (9 * neighborCs S * (L.geometry.factor + 2) * R₁ * ε₀) * Real.exp Bmax * ‖u‖ * Γt ^ 2 =
        (18 * neighborCs S * (L.geometry.factor + 2) * Real.exp Bmax) * ‖u‖ * (R₁ * ε₀) * Γt ^ 2 := by ring
    rw [hfac18]
    have hpos18 : 0 ≤ 18 * neighborCs S * (L.geometry.factor + 2) * Real.exp Bmax := by
      have : 0 ≤ L.geometry.factor + 2 := by linarith
      positivity
    have h1 : (18 * neighborCs S * (L.geometry.factor + 2) * Real.exp Bmax) * ‖u‖ * (R₁ * ε₀) * Γt ^ 2 ≤
        (18 * neighborCs S * (L.geometry.factor + 2) * Real.exp Bmax) * L.stateRadius *
          (Kn₀ * X ^ (P₀ + 1) * Real.exp (-c * R₁)) * (G₀ ^ 2 * X ^ (192 * neighborC S)) := by
      refine mul_le_mul ?_ hΓt2 (by positivity) (by positivity)
      refine mul_le_mul ?_ hRε_le (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hu_le_r hpos18
    have h2 : (18 * neighborCs S * (L.geometry.factor + 2) * Real.exp Bmax) * L.stateRadius *
          (Kn₀ * X ^ (P₀ + 1) * Real.exp (-c * R₁)) * (G₀ ^ 2 * X ^ (192 * neighborC S)) =
        (18 * neighborCs S * (L.geometry.factor + 2) * Real.exp Bmax * L.stateRadius * G₀ ^ 2 * Kn₀) *
          (X ^ (192 * neighborC S) * X ^ (P₀ + 1)) * Real.exp (-c * R₁) := by ring
    have h3 : X ^ (192 * neighborC S) * X ^ (P₀ + 1) = X ^ (192 * neighborC S + P₀ + 1) := by
      rw [← Real.rpow_add hXpos, add_assoc]
    rw [h2, h3] at h1
    refine h1.trans ?_
    gcongr
  have hu2_le : ‖u‖ ^ 2 / (2 * L.stateRadius) ≤ L.stateRadius / 2 := by
    have hu2 : ‖u‖ ^ 2 ≤ L.stateRadius ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_le_r 2
    have hr2 : 0 < 2 * L.stateRadius := by linarith
    calc ‖u‖ ^ 2 / (2 * L.stateRadius) ≤ L.stateRadius ^ 2 / (2 * L.stateRadius) :=
          div_le_div_of_nonneg_right hu2 hr2.le
      _ = L.stateRadius / 2 := by
          have : L.stateRadius ≠ 0 := ne_of_gt hr0
          field_simp
  have hΓt3 : Γt ^ 3 ≤ G₀ ^ 3 * X ^ (288 * neighborC S) := by
    have hG_cu : (G₀ * X ^ (96 * neighborC S)) ^ 3 = G₀ ^ 3 * (X ^ (96 * neighborC S)) ^ 3 := mul_pow _ _ _
    have hX_cu : (X ^ (96 * neighborC S)) ^ 3 = X ^ (288 * neighborC S) := by
      rw [pow_succ, sq, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
      congr 1; ring
    calc Γt ^ 3 ≤ (G₀ * X ^ (96 * neighborC S)) ^ 3 := by
          exact pow_le_pow_left₀ (by positivity) hΓt_le 3
      _ = G₀ ^ 3 * X ^ (288 * neighborC S) := by rw [hG_cu, hX_cu]
  have hX_p2 : X ^ (288 * neighborC S) ≤ X ^ P := by
    refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
    rw [hP]; linarith [hP₀]
  have hterm3 : ‖u‖ ^ 2 * e * Γt ^ 3 / (2 * L.stateRadius) ≤
      (L.stateRadius / 2 * G₀ ^ 3) * X ^ P * Real.exp (-c * R₁) := by
    have hsplit : ‖u‖ ^ 2 * e * Γt ^ 3 / (2 * L.stateRadius) =
        (‖u‖ ^ 2 / (2 * L.stateRadius)) * e * Γt ^ 3 := by ring
    rw [hsplit]
    have h1 : (‖u‖ ^ 2 / (2 * L.stateRadius)) * e * Γt ^ 3 ≤
        (L.stateRadius / 2) * Real.exp (-c * R₁) * (G₀ ^ 3 * X ^ (288 * neighborC S)) := by
      refine mul_le_mul ?_ hΓt3 (by positivity) (by positivity)
      exact mul_le_mul hu2_le he_le (Real.exp_pos _).le (by linarith)
    have h2 : (L.stateRadius / 2) * Real.exp (-c * R₁) * (G₀ ^ 3 * X ^ (288 * neighborC S)) =
        (L.stateRadius / 2 * G₀ ^ 3) * X ^ (288 * neighborC S) * Real.exp (-c * R₁) := by ring
    rw [h2] at h1
    refine h1.trans ?_
    gcongr
  have hKn_sum : Kn * X ^ P * Real.exp (-c * R₁) =
      (G₀ * Kn₀) * X ^ P * Real.exp (-c * R₁) +
      (18 * neighborCs S * (L.geometry.factor + 2) * Real.exp Bmax * L.stateRadius * G₀ ^ 2 * Kn₀) *
        X ^ P * Real.exp (-c * R₁) +
      (L.stateRadius / 2 * G₀ ^ 3) * X ^ P * Real.exp (-c * R₁) := by
    rw [hKn]
    ring
  have hweq : h w = L.transform upper q₀ R₁ (w / 2, w, a) u - L.transform upper q₀ R₂ (w / 2, w, a) u := by
    simp [hh, hg₁, hg₂, hc₁w, hc₂w]
  rw [← hweq]
  linarith [hhw_vertex, hterm1, hterm2, hterm3, hKn_sum]

end Hilbert16.AdditiveA
