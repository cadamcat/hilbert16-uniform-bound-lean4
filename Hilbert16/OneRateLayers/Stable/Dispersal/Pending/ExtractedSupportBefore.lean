import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.Pending.ExtractedSupportBefore
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableClockPrimary
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
/-!
# The extracted stable array lives on the nodes from the leading node on

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- Exponent coordinates are additive. -/
private theorem extSupp_coords_add (m : ℕ) :
    ∀ x y : Hilbert16.Retest.FlagExponent m,
      exponentCoordinates m (x + y) = exponentCoordinates m x + exponentCoordinates m y := by
  induction m with
  | zero => intro x y; exact Subsingleton.elim _ _
  | succ m ih =>
    intro x y
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact congrFun (ih (ofLex x).2 (ofLex y).2) j

/-- The zero exponent has zero coordinates. -/
private theorem extSupp_coords_zero (m : ℕ) : exponentCoordinates m 0 = 0 := by
  have h := exponentCoordinates_ofCoordinates m 0
  rw [exponentOfCoordinates_zero] at h
  exact h

/-- Products of arrays supported in a set `T` are supported in `T` when `T` is closed under addition. -/
private theorem extSupp_mul_aux {m : ℕ} {R : Type*} [CommRing R]
    {T : Set (Hilbert16.Retest.FlagExponent m)}
    (hadd : ∀ a ∈ T, ∀ b ∈ T, a + b ∈ T) {x y : Hilbert16.Retest.CoefficientArray m R}
    (hx : Function.support x.coeff ⊆ T) (hy : Function.support y.coeff ⊆ T) :
    Function.support (x * y).coeff ⊆ T := by
  intro ν hν
  obtain ⟨μ, hμ, η, hη, rfl⟩ := Hilbert16.Retest.CoefficientArray.support_mul_subset x y hν
  exact hadd μ (hx hμ) η (hy hη)

/-- Sums of arrays supported in `T` are supported in `T`. -/
private theorem extSupp_add_aux {m : ℕ} {R : Type*} [CommRing R]
    {T : Set (Hilbert16.Retest.FlagExponent m)}
    {x y : Hilbert16.Retest.CoefficientArray m R}
    (hx : Function.support x.coeff ⊆ T) (hy : Function.support y.coeff ⊆ T) :
    Function.support (x + y).coeff ⊆ T := by
  intro ν hν
  rw [Hilbert16.Retest.CoefficientArray.coeff_add] at hν
  rcases Function.support_add _ _ hν with h | h
  · exact hx h
  · exact hy h

/-- Finite sums of arrays supported in `T` are supported in `T`. -/
private theorem extSupp_sum_aux {m : ℕ} {R : Type*} [CommRing R]
    {T : Set (Hilbert16.Retest.FlagExponent m)} {ι : Type*} (s : Finset ι)
    (f : ι → Hilbert16.Retest.CoefficientArray m R)
    (hf : ∀ i ∈ s, Function.support (f i).coeff ⊆ T) :
    Function.support (∑ i ∈ s, f i).coeff ⊆ T := by
  refine Finset.sum_induction f
    (fun x : Hilbert16.Retest.CoefficientArray m R => Function.support x.coeff ⊆ T)
    (fun a b ha hb => extSupp_add_aux ha hb) ?_ hf
  intro ν hν
  simp at hν

/-- The unit array has support at the zero exponent only. -/
private theorem extSupp_one_aux {m : ℕ} {R : Type*} [CommRing R]
    {T : Set (Hilbert16.Retest.FlagExponent m)} (h0 : (0 : Hilbert16.Retest.FlagExponent m) ∈ T) :
    Function.support (1 : Hilbert16.Retest.CoefficientArray m R).coeff ⊆ T := by
  intro ν hν
  by_cases h : ν = 0
  · rw [h]; exact h0
  · rw [Function.mem_support, Hilbert16.Retest.CoefficientArray.coeff_one, if_neg h] at hν
    exact absurd rfl hν

/-- Powers of an array supported in `T` are supported in `T`. -/
private theorem extSupp_pow_aux {m : ℕ} {R : Type*} [CommRing R]
    {T : Set (Hilbert16.Retest.FlagExponent m)}
    (h0 : (0 : Hilbert16.Retest.FlagExponent m) ∈ T)
    (hadd : ∀ a ∈ T, ∀ b ∈ T, a + b ∈ T) {x : Hilbert16.Retest.CoefficientArray m R}
    (hx : Function.support x.coeff ⊆ T) (k : ℕ) :
    Function.support (x ^ k).coeff ⊆ T := by
  induction k with
  | zero => rw [pow_zero]; exact extSupp_one_aux h0
  | succ k ih => rw [pow_succ]; exact extSupp_mul_aux hadd ih hx

/-- A constant array has support at the zero exponent only. -/
private theorem extSupp_flagConstant_aux {m n : ℕ} {b : Space n}
    {T : Set (Hilbert16.Retest.FlagExponent m)}
    (h0 : (0 : Hilbert16.Retest.FlagExponent m) ∈ T) (g : Space n → ℂ) :
    Function.support (flagConstant m (b := b) g).coeff ⊆ T := by
  intro ν hν
  have h1 : ν ∈ Function.support
      (Hilbert16.Retest.CoefficientArray.single (0 : Hilbert16.Retest.FlagExponent m)
        (ordinaryGermAt b g)).coeff := hν
  have h2 := Hilbert16.Retest.CoefficientArray.support_single_subset _ _ h1
  rw [Set.mem_singleton_iff] at h2
  rw [h2]
  exact h0

/-- A monomial times a constant array has support at the monomial exponent only. -/
private theorem extSupp_flagMonomial_mul {m n : ℕ} {b : Space n} (ν : Space m) (g : Space n → ℂ) :
    Function.support (flagMonomial m ν * flagConstant m (b := b) g).coeff ⊆
      {exponentOfCoordinates m ν} := by
  intro e he
  obtain ⟨μ, hμ, η, hη, rfl⟩ := Hilbert16.Retest.CoefficientArray.support_mul_subset _ _ he
  have hμ' : μ ∈ Function.support
      (Hilbert16.Retest.CoefficientArray.single (exponentOfCoordinates m ν)
        (1 : ComplexOrdinaryGerm b)).coeff := hμ
  have hη' : η ∈ Function.support
      (Hilbert16.Retest.CoefficientArray.single (0 : Hilbert16.Retest.FlagExponent m)
        (ordinaryGermAt b g)).coeff := hη
  have h1 := Hilbert16.Retest.CoefficientArray.support_single_subset _ _ hμ'
  have h2 := Hilbert16.Retest.CoefficientArray.support_single_subset _ _ hη'
  rw [Set.mem_singleton_iff] at h1 h2 ⊢
  simp only [h1, h2, add_zero]

/-- The constant array of the zero function is zero. -/
private theorem extSupp_flagConstant_zero {m n : ℕ} {b : Space n} :
    flagConstant m (b := b) (fun _ => (0 : ℂ)) = 0 := by
  have hz : ordinaryGermAt b (fun _ => (0 : ℂ)) = 0 := by
    unfold ordinaryGermAt
    rw [dif_pos analyticAt_const]
    rfl
  unfold flagConstant
  rw [hz, map_zero]

/-- If `x` is supported in `T`, `T` is closed under sums and cancellation, and `x * u = 1`,
then `u` is supported in `T`. Write `u = u_T + u'` with `u_T` the part inside `T`: then
`x * u' = 0` and `x * u_T = 1` by support counting, hence `u' = u' * x * u_T = 0`. -/
private theorem extSupp_mul_eq_one {m : ℕ} {R : Type*} [CommRing R]
    {T : Set (Hilbert16.Retest.FlagExponent m)}
    (h0 : (0 : Hilbert16.Retest.FlagExponent m) ∈ T)
    (hadd : ∀ a ∈ T, ∀ b ∈ T, a + b ∈ T)
    (hsub : ∀ a ∈ T, ∀ b, a + b ∈ T → b ∈ T)
    {x u : Hilbert16.Retest.CoefficientArray m R}
    (hx : Function.support x.coeff ⊆ T) (hxu : x * u = 1) :
    Function.support u.coeff ⊆ T := by
  classical
  obtain ⟨u1, hu1⟩ : ∃ u1 : Hilbert16.Retest.CoefficientArray m R,
      u1.coeff = fun ν => if ν ∈ T then u.coeff ν else 0 := by
    refine ⟨⟨fun ν => if ν ∈ T then u.coeff ν else 0,
      Hilbert16.Retest.PrefixLeftFinite.mono u.prefixLeftFinite ?_⟩, rfl⟩
    intro ν hν
    rw [Function.mem_support] at hν ⊢
    intro h
    apply hν
    simp [h]
  obtain ⟨u2, hu2⟩ : ∃ u2 : Hilbert16.Retest.CoefficientArray m R,
      u2.coeff = fun ν => if ν ∈ T then 0 else u.coeff ν := by
    refine ⟨⟨fun ν => if ν ∈ T then 0 else u.coeff ν,
      Hilbert16.Retest.PrefixLeftFinite.mono u.prefixLeftFinite ?_⟩, rfl⟩
    intro ν hν
    rw [Function.mem_support] at hν ⊢
    intro h
    apply hν
    simp [h]
  have hu1c : ∀ ν, u1.coeff ν = if ν ∈ T then u.coeff ν else 0 := fun ν => by rw [hu1]
  have hu2c : ∀ ν, u2.coeff ν = if ν ∈ T then 0 else u.coeff ν := fun ν => by rw [hu2]
  have hsplit : u = u1 + u2 := by
    apply Hilbert16.Retest.CoefficientArray.ext
    funext ν
    by_cases hν : ν ∈ T
    · simp [hu1c, hu2c, Hilbert16.Retest.CoefficientArray.coeff_add, hν]
    · simp [hu1c, hu2c, Hilbert16.Retest.CoefficientArray.coeff_add, hν]
  have hsu1 : Function.support u1.coeff ⊆ T := by
    intro ν hν
    by_contra hT
    exact (Function.mem_support.1 hν) (by rw [hu1c, if_neg hT])
  have hsu2 : ∀ ν, ν ∈ Function.support u2.coeff → ν ∉ T := by
    intro ν hν hT
    exact (Function.mem_support.1 hν) (by rw [hu2c, if_pos hT])
  have hxu1 : Function.support (x * u1).coeff ⊆ T := extSupp_mul_aux hadd hx hsu1
  have hxu2 : ∀ ν, ν ∈ Function.support (x * u2).coeff → ν ∉ T := by
    intro ν hν hT
    obtain ⟨μ, hμ, η, hη, rfl⟩ := Hilbert16.Retest.CoefficientArray.support_mul_subset x u2 hν
    exact hsu2 η hη (hsub μ (hx hμ) η hT)
  have hsum : x * u1 + x * u2 = 1 := by
    rw [← mul_add, ← hsplit, hxu]
  have hpt : ∀ ν, (x * u1).coeff ν + (x * u2).coeff ν =
      (1 : Hilbert16.Retest.CoefficientArray m R).coeff ν := by
    intro ν
    have h := congrArg (fun a : Hilbert16.Retest.CoefficientArray m R => a.coeff ν) hsum
    simpa [Hilbert16.Retest.CoefficientArray.coeff_add] using h
  have hxu1one : x * u1 = 1 := by
    apply Hilbert16.Retest.CoefficientArray.ext
    funext ν
    by_cases hν : ν ∈ T
    · have h2 : (x * u2).coeff ν = 0 := by
        by_contra h
        exact hxu2 ν (Function.mem_support.2 h) hν
      have h3 := hpt ν
      rw [h2, add_zero] at h3
      exact h3
    · have h1 : (x * u1).coeff ν = 0 := by
        by_contra h
        exact hν (hxu1 (Function.mem_support.2 h))
      have hne : ν ≠ 0 := fun h => hν (by rw [h]; exact h0)
      rw [h1, Hilbert16.Retest.CoefficientArray.coeff_one, if_neg hne]
  have hxu2zero : x * u2 = 0 := by
    have h := hsum
    rw [hxu1one] at h
    simpa using h
  have hu2zero : u2 = 0 := by
    calc u2 = u2 * (x * u1) := by rw [hxu1one, mul_one]
      _ = (x * u2) * u1 := by ring
      _ = 0 := by rw [hxu2zero, zero_mul]
  have hcoeffsplit : ∀ ν, u.coeff ν = u1.coeff ν + u2.coeff ν := by
    intro ν
    rw [hsplit]
    simp [Hilbert16.Retest.CoefficientArray.coeff_add]
  intro ν hν
  by_contra hT
  apply Function.mem_support.1 hν
  rw [hcoeffsplit ν, hu1c, if_neg hT, hu2zero]
  simp

/-- The inverse of a unit supported in `T` is supported in `T`. -/
private theorem extSupp_inverse_aux {m : ℕ} {R : Type*} [CommRing R]
    {T : Set (Hilbert16.Retest.FlagExponent m)}
    (h0 : (0 : Hilbert16.Retest.FlagExponent m) ∈ T)
    (hadd : ∀ a ∈ T, ∀ b ∈ T, a + b ∈ T)
    (hsub : ∀ a ∈ T, ∀ b, a + b ∈ T → b ∈ T)
    {x : Hilbert16.Retest.CoefficientArray m R}
    (hx : Function.support x.coeff ⊆ T) :
    Function.support (Ring.inverse x).coeff ⊆ T := by
  by_cases hu : IsUnit x
  · exact extSupp_mul_eq_one h0 hadd hsub hx (Ring.mul_inverse_cancel x hu)
  · rw [Ring.inverse_non_unit x hu]
    intro ν hν
    simp at hν

/-- The triple substitution is supported in `T` when its three arrays are. -/
private theorem extSupp_triple_aux {m : ℕ} {R : Type*} [CommRing R]
    {T : Set (Hilbert16.Retest.FlagExponent m)}
    (h0 : (0 : Hilbert16.Retest.FlagExponent m) ∈ T)
    (hadd : ∀ a ∈ T, ∀ b ∈ T, a + b ∈ T) (c : ℕ → ℕ → ℕ → R)
    {ζ Q y : Hilbert16.Retest.CoefficientArray m R}
    (hζ : Function.support ζ.coeff ⊆ T) (hQ : Function.support Q.coeff ⊆ T)
    (hy : Function.support y.coeff ⊆ T) :
    Function.support (tripleSubstitution c ζ Q y).coeff ⊆ T := by
  intro ν hν
  unfold tripleSubstitution at hν
  have hf : ∀ f : Hilbert16.Retest.FlagExponent m → R,
      (arrayOfCoeff f).coeff ν ≠ 0 → f ν ≠ 0 := by
    intro f hfν
    unfold arrayOfCoeff at hfν
    split_ifs at hfν with hp
    · exact fun h => hfν h
    · exact absurd (show (0 : Hilbert16.Retest.CoefficientArray m R).coeff ν = 0 from rfl) hfν
  have hfν := hf _ (Function.mem_support.1 hν)
  have hterm : ∃ p : ℕ × ℕ × ℕ,
      c p.1 p.2.1 p.2.2 * (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff ν ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hfν (finsum_eq_zero_of_forall_eq_zero hall)
  obtain ⟨p, hp⟩ := hterm
  have hcoef : (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff ν ≠ 0 := by
    intro h
    apply hp
    rw [h, mul_zero]
  have hmem := extSupp_mul_aux hadd
    (extSupp_mul_aux hadd (extSupp_pow_aux h0 hadd hζ p.1) (extSupp_pow_aux h0 hadd hQ p.2.1))
    (extSupp_pow_aux h0 hadd hy p.2.2)
  exact hmem (Function.mem_support.2 hcoef)

/- Proof sketch. `stableExtractedArray` is `tripleSubstitution c ζ Q y` with `ζ = formalDecay D (A.clockExpression 0)`,
`Q = formalClock … * ζ`, `y = Ring.inverse (formalClock …)` (ExtractedArray.lean). The clock expression is primary
(`stable_clock_primary`, `stablePrimary`) with coefficients vanishing before the leading node
(`(stablePrimary A).positive_leading`). Show the subring/submodule of flag arrays supported on exponents whose
coordinates vanish before `stableLeadNode A` contains `flagMonomial` of the clock coefficients, `flagConstant`,
`formalScale D l` for `l ≥ lead` (its exponent `-F.coefficient l` vanishes at nodes ≤ l), is closed under
products, sums, convergent substitutions and `Ring.inverse` of a unit of the form constant·scale·(1 + small)
(as in the proofs of the formal descent, ExtractedDescent.lean); every exponent of the support then has zero
coordinates before the leading node. -/
/-- Every exponent in the support of the extracted stable array vanishes at the nodes before the leading node of
the clock. Source: `07-regular.tex:436–457`. -/
theorem stableExtractedArray_support_before (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) (sign : Bool) (ν : Space m)
    (hν : exponentOfCoordinates m ν ∈ Function.support ((stableExtractedArray X C A word) sign).coeff)
    (l : Fin m) (hl : l < stableLeadNode A) : ν l = 0 := by
  obtain ⟨r0, hr, hcoef⟩ : ∃ r0 : Fin A.primaryCount, A.clockExpression 0 = .primary r0 ∧
      ∀ j : Fin m, j < stableLeadNode A → (A.primary r0).coefficient j = 0 :=
    ⟨(stable_clock_primary A).choose, (stable_clock_primary A).choose_spec,
      (stablePrimary A).positive_leading.choose_spec.2⟩
  obtain ⟨T, hTdef⟩ : ∃ T : Set (Hilbert16.Retest.FlagExponent m),
      T = {e | ∀ j : Fin m, j < stableLeadNode A → exponentCoordinates m e j = 0} := ⟨_, rfl⟩
  have hmem : ∀ e, e ∈ T ↔ ∀ j : Fin m, j < stableLeadNode A → exponentCoordinates m e j = 0 := by
    intro e
    rw [hTdef]
    rfl
  have h0 : (0 : Hilbert16.Retest.FlagExponent m) ∈ T :=
    (hmem _).2 fun j _ => by simp [extSupp_coords_zero]
  have hadd : ∀ a ∈ T, ∀ b ∈ T, a + b ∈ T := fun a ha b hb =>
    (hmem _).2 fun j hj => by
      rw [extSupp_coords_add, Pi.add_apply, ((hmem a).1 ha) j hj, ((hmem b).1 hb) j hj, add_zero]
  have hsub : ∀ a ∈ T, ∀ b, a + b ∈ T → b ∈ T := fun a ha b hab =>
    (hmem b).2 fun j hj => by
      have h1 := ((hmem _).1 hab) j hj
      rw [extSupp_coords_add, Pi.add_apply, ((hmem a).1 ha) j hj, zero_add] at h1
      exact h1
  have hζ : Function.support (formalDecay D (A.clockExpression 0)).coeff ⊆ T := by
    rw [hr]
    simp only [formalDecay]
    intro e he
    have hm := extSupp_flagMonomial_mul (b := b) _ _ he
    rw [Set.mem_singleton_iff] at hm
    rw [hm, hmem]
    intro j hj
    rw [exponentCoordinates_ofCoordinates]
    exact hcoef j hj
  have hcl : Function.support (formalClock D (A.clockExpression 0)).coeff ⊆ T := by
    rw [hr]
    simp only [formalClock]
    refine extSupp_add_aux (extSupp_sum_aux _ _ fun j _ => ?_) (extSupp_flagConstant_aux h0 _)
    by_cases hc : (A.primary r0).coefficient j = 0
    · simp only [hc, Complex.ofReal_zero, extSupp_flagConstant_zero, zero_mul]
      intro e he
      simp at he
    · have hj : stableLeadNode A ≤ j := not_lt.1 fun h => hc (hcoef j h)
      refine extSupp_mul_aux hadd (extSupp_flagConstant_aux h0 _) ?_
      simp only [formalScale]
      intro e he
      have hm := extSupp_flagMonomial_mul (b := b) _ _ he
      rw [Set.mem_singleton_iff] at hm
      rw [hm, hmem]
      intro l hl
      rw [exponentCoordinates_ofCoordinates, Pi.neg_apply,
        F.triangular j l (le_trans (le_of_lt hl) hj), neg_zero]
  have hQ : Function.support
      (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)).coeff ⊆ T :=
    extSupp_mul_aux hadd hcl hζ
  have hy : Function.support (Ring.inverse (formalClock D (A.clockExpression 0))).coeff ⊆ T :=
    extSupp_inverse_aux h0 hadd hsub hcl
  have hsupp : Function.support ((stableExtractedArray X C A word) sign).coeff ⊆ T := by
    unfold stableExtractedArray
    exact extSupp_triple_aux h0 hadd _ hζ hQ hy
  have hνT := hsupp hν
  rw [hmem] at hνT
  have hl' := hνT l hl
  rwa [exponentCoordinates_ofCoordinates] at hl'

end Hilbert16.OneRateLayers
