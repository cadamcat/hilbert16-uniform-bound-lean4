import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.CoefficientBasics
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.Pending.CoefficientProduct
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
import Hilbert16.OneRateLayers.Pending.LeadChildIdentity
import Hilbert16.OneRateLayers.Pending.PolynomialCoefficient
import Hilbert16.OneRateLayers.Pending.WeightedVanishing
import Hilbert16.OneRateLayers.ResidualSeries
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableClockPrimary
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableValueAnalytic
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The charge children of the leading band reassemble the charge series

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S} {E : FlagChartExtension D}

/-- The prefix of the charge-`κ` child of the zero label at the leading band: `A₀ κ` at the leading node,
zero before it. -/
def stableLeadPrefix (A : PrimitiveFlagMap (.stable S C) D) (κ : ℕ) : Space ((stableLeadNode A).val + 1) :=
  fun l => if l.val = (stableLeadNode A).val then stableLeadCoeff A * κ else 0

open scoped Topology

/-! ### Auxiliary lemmas (private) -/

private theorem flagScaleStep_iterate_stable (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) :
    ∀ d : ℕ, ∀ i : Fin m, m - d ≤ i.val →
      (flagScaleStep F B X)^[d + 1] 0 i = (flagScaleStep F B X)^[d] 0 i := by
  intro d
  induction d with
  | zero =>
      intro i hi
      omega
  | succ d ih =>
      intro i hi
      let T := flagScaleStep F B X
      have hleft : (T^[d + 1 + 1] 0) i = T (T^[d + 1] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T (d + 1) 0) i
      have hright : (T^[d + 1] 0) i = T (T^[d] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T d 0) i
      rw [hleft, hright]
      change flagScaleStep F B X (T^[d + 1] 0) i =
        flagScaleStep F B X (T^[d] 0) i
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagScaleStep, hfree]
      · simp only [flagScaleStep, dite_eq_right hfree]
        apply congrArg Complex.exp
        apply congrArg (fun z : ℂ => z + B i)
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j ≤ i
        · have hzero := F.triangular i j hji
          simp [hzero]
        · have hij : i < j := lt_of_not_ge hji
          have hdj : m - d ≤ j.val := by
            have hval : i.val < j.val := by
              simpa only [Fin.lt_def] using hij
            omega
          rw [ih j hdj]

private theorem flagScaleVector_dependent (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F B X i =
      Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScaleVector F B X j + B i) := by
  have hstable : ∀ j : Fin m,
      (flagScaleStep F B X)^[m + 1] 0 j = (flagScaleStep F B X)^[m] 0 j := by
    intro j
    exact flagScaleStep_iterate_stable F B X m j (by omega)
  have hfixed : flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
    funext j
    simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable j
  have hcoord := congrFun hfixed i
  simpa [flagScaleVector, flagScaleStep, dite_eq_right hi] using hcoord.symm


/-- Directions of a profile word, viewed in the product of small arguments and ordinary inputs. -/
private def sliceDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem sliceDirs_cons_zero {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    sliceDirs (n := n) (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [sliceDirs]

private theorem sliceDirs_cons_tail {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (sliceDirs (n := n) (i :: w)) = sliceDirs w := by
  funext r
  change sliceDirs (n := n) (i :: w) r.succ = sliceDirs (n := n) w r
  simp [sliceDirs]

/-- A profile jet in the small arguments is the iterated derivative in those directions. -/
private theorem profileJet_slice_eq_iterated {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (word : List (Fin p)) {X : ComplexSpace p}
    (hX : (X, c) ∈ room) :
    complexProfileJet word (fun Z => v (Z, c)) X =
      iteratedFDeriv ℂ word.length v (X, c) (sliceDirs word) := by
  induction word generalizing X with
  | nil =>
    simp [complexProfileJet, iteratedFDeriv_zero_apply]
  | cons i rest ih =>
    have hopen : IsOpen {Z : ComplexSpace p | (Z, c) ∈ room} :=
      hroom.preimage (Continuous.prodMk continuous_id continuous_const)
    have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : WithTop ℕ∞) v (X, c) :=
      (hv (X, c) hX).contDiffAt
    have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length v) (X, c) :=
      hAt.differentiableAt_iteratedFDeriv
        (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
    have hev : complexProfileJet rest (fun Z => v (Z, c)) =ᶠ[𝓝 X]
        fun Z => iteratedFDeriv ℂ rest.length v (Z, c) (sliceDirs rest) := by
      filter_upwards [hopen.mem_nhds hX] with Z hZ
      exact ih hZ
    rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons,
      Hilbert16.AdditivePrimitives.coordDeriv, hev.fderiv_eq]
    let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
      fun y => iteratedFDeriv ℂ rest.length v y (sliceDirs rest)
    have hg : DifferentiableAt ℂ g (X, c) :=
      hdiff.continuousMultilinear_apply_const (sliceDirs rest)
    have hincl : DifferentiableAt ℂ (fun Z : ComplexSpace p => (Z, c)) X := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq]
      exact ((ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).differentiableAt).add
        (differentiableAt_const _)
    have hmap : fderiv ℂ (fun Z : ComplexSpace p => (Z, c)) X =
        ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq, fderiv_add_const]
      exact (ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).hasFDerivAt.fderiv
    have hchain : fderiv ℂ (fun Z => g (Z, c)) X (Pi.single i (1 : ℂ)) =
        fderiv ℂ g (X, c) (Pi.single i (1 : ℂ), (0 : ComplexSpace n)) := by
      have hcomp := fderiv_comp (x := X) hg hincl
      rw [show (fun Z => g (Z, c)) = g ∘ fun Z => (Z, c) by rfl, hcomp]
      simp [ContinuousLinearMap.comp_apply, hmap, ContinuousLinearMap.inl_apply]
    have hsucc :=
      hdiff.iteratedFDeriv_succ_apply_left' (m := sliceDirs (n := n) (i :: rest))
    rw [sliceDirs_cons_zero, sliceDirs_cons_tail] at hsucc
    dsimp only [g] at hchain
    rw [hchain]
    exact hsucc.symm

/-- The small-argument Taylor coefficient is the profile jet of the frozen ordinary slice. -/
private theorem smallTaylorCoeff_eq_slice_jet {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  have hyeta : (y.1, y.2) = y := Prod.ext rfl rfl
  rw [smallTaylorCoeff, ← hyeta]
  have h := profileJet_slice_eq_iterated hroom hv y.2 (multiIndexList β) (hyeta.symm ▸ hy)
  unfold sliceDirs at h
  rw [← h]

/-- Profile jets commute with translation. -/
private theorem complexProfileJet_translate {p : ℕ} (word : List (Fin p))
    (f : ComplexSpace p → ℂ) (a : ComplexSpace p) :
    complexProfileJet word (fun z => f (a + z)) = fun x => complexProfileJet word f (a + x) := by
  induction word with
  | nil => rfl
  | cons i rest ih =>
    funext x
    rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons,
      Hilbert16.AdditivePrimitives.complexProfileJet_cons,
      Hilbert16.AdditivePrimitives.coordDeriv, Hilbert16.AdditivePrimitives.coordDeriv]
    apply congrArg (fun L : ComplexSpace p →L[ℂ] ℂ => L (Pi.single i (1 : ℂ)))
    have h := congrArg (fun g : ComplexSpace p → ℂ => fderiv ℂ g x) ih
    rw [h, fderiv_comp_add_left]

/-- Profile jets commute with translation, pointwise. -/
private theorem complexProfileJet_translate_apply {p : ℕ} (word : List (Fin p))
    (f : ComplexSpace p → ℂ) (a x : ComplexSpace p) :
    complexProfileJet word (fun z => f (a + z)) x = complexProfileJet word f (a + x) :=
  congrFun (complexProfileJet_translate word f a) x

/-- The small-argument Taylor coefficient is a multi-index coefficient of the translated slice. -/
private theorem smallTaylorCoeff_eq_multiTaylorCoefficient {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      multiTaylorCoefficient (fun X : ComplexSpace p => v (y.1 + X, y.2)) β := by
  rw [smallTaylorCoeff_eq_slice_jet hroom hv hy β]
  show complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
      (∏ t, ((β t).factorial : ℂ)) =
    complexProfileJet (multiIndexList β) (fun X => v (y.1 + X, y.2)) 0 /
      (∏ t, ((β t).factorial : ℂ))
  have key : complexProfileJet (multiIndexList β) (fun X : ComplexSpace p =>
        v (y.1 + X, y.2)) 0 =
      complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 := by
    simpa using complexProfileJet_translate_apply (multiIndexList β) (fun X => v (X, y.2)) y.1 0
  rw [key]

/-! ### Coefficients of a coordinate power times an analytic factor vanish below its degree -/


/-- Below the degree of a coordinate power factor, the Taylor coefficients of the product
with an analytic factor vanish. -/
private theorem multiTaylorCoefficient_pow_mul_eq_zero {p : ℕ} {t : Fin p} {d : ℕ}
    {G : ComplexSpace p → ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ < ρ')
    (hG : AnalyticOnNhd ℂ G (Metric.ball 0 ρ'))
    {β : Fin p → ℕ} (hβ : β t < d) :
    multiTaylorCoefficient (fun z => z t ^ d * G z) β = 0 := by
  classical
  set s : ℕ := ∑ i, β i with hs
  set w : Fin p → ℕ := fun i => if i = t then s + 1 else 1 with hw
  set K : ℕ := s + s * β t with hK
  have hd : 1 ≤ d := by omega
  -- the bound of the factor on the closed polydisc
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ComplexSpace p) ρ).exists_bound_of_continuousOn
    (hG.continuousOn.mono (fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt hx hρρ'))
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (Metric.mem_closedBall_self hρ.le))
  have hfun_an : AnalyticOnNhd ℂ (fun z : ComplexSpace p => z t ^ d * G z) (Metric.ball 0 ρ') := by
    intro z hz
    exact (((ContinuousLinearMap.proj t : ComplexSpace p →L[ℂ] ℂ).analyticAt z).pow d).mul
      (hG z hz)
  refine multiTaylorCoefficient_eq_zero_of_weighted (g := fun z : ComplexSpace p => z t ^ d * G z)
    (C := M * ρ ^ d) hfun_an w K hρ ?_ ?_
  · intro ε hε hε1 y hy
    have hyle : ∀ i, ‖y i‖ ≤ ρ := by
      intro i
      refine le_trans (hy i) ?_
      exact mul_le_of_le_one_left hρ.le (pow_le_one₀ hε.le hε1)
    have hyball : y ∈ Metric.ball 0 ρ' := by
      rw [Metric.mem_ball, dist_zero_right]
      refine lt_of_le_of_lt ?_ hρρ'
      exact (pi_norm_le_iff_of_nonneg hρ.le).mpr hyle
    refine ⟨hyball, ?_⟩
    have hGbound : ‖G y‖ ≤ M := hM y (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg hρ.le).mpr hyle)
    have hyt : ‖y t‖ ≤ ε ^ (s + 1) * ρ := by
      have := hy t
      simpa [hw] using this
    have hexp : K + 1 ≤ (s + 1) * d := by
      have hβle : β t + 1 ≤ d := hβ
      have hsum : β t ≤ s := by
        rw [hs]
        exact Finset.single_le_sum (f := fun i => β i) (fun i _ => Nat.zero_le _) (Finset.mem_univ t)
      have : (s + 1) * (β t + 1) ≤ (s + 1) * d := Nat.mul_le_mul_left _ hβle
      have : s + s * β t + 1 ≤ (s + 1) * (β t + 1) := by
        rw [Nat.mul_succ]
        nlinarith
      omega
    calc ‖(fun z : ComplexSpace p => z t ^ d * G z) y‖
        = ‖y t‖ ^ d * ‖G y‖ := by
          rw [norm_mul, norm_pow]
      _ ≤ (ε ^ (s + 1) * ρ) ^ d * M := by
          apply mul_le_mul _ hGbound (norm_nonneg _) (by positivity)
          exact pow_le_pow_left₀ (norm_nonneg _) hyt d
      _ = (M * ρ ^ d) * ε ^ ((s + 1) * d) := by
          rw [mul_pow, ← pow_mul]
          ring
      _ ≤ (M * ρ ^ d) * ε ^ (K + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_of_le_one hε.le hε1 hexp
  · -- the weighted degree of `β` is `K`
    have hwsum : ∑ i, w i * β i = K := by
      have hstep : ∀ i, w i * β i = β i + (if i = t then s * β t else 0) := by
        intro i
        have hw' : w i = if i = t then s + 1 else 1 := by simp only [hw]
        rw [hw']
        split_ifs with h
        · rw [h]; ring
        · ring
      calc ∑ i, w i * β i = ∑ i, (β i + (if i = t then s * β t else 0)) :=
            Finset.sum_congr rfl fun i _ => hstep i
        _ = (∑ i, β i) + ∑ i, (if i = t then s * β t else 0) := Finset.sum_add_distrib
        _ = s + s * β t := by
            rw [hs]
            simp
        _ = K := hK.symm
    rw [hwsum]

/-! ### Analyticity of the stable value on the wide room (private copy) -/

/-! ### Exact top-degree coefficient of a monomial times an analytic factor -/

private theorem leadChild_mTC_monomial_mul {p : ℕ} {G : ComplexSpace p → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hG : AnalyticOnNhd ℂ G (Metric.ball 0 ρ)) (s t : Fin p) (a b : ℕ) :
    multiTaylorCoefficient (fun X => X s ^ a * X t ^ b * G X) (Pi.single s a + Pi.single t b) =
      G 0 := by
  classical
  set N : ℕ := a + b with hN
  set M : MvPolynomial (Fin p) ℂ := MvPolynomial.X s ^ a * MvPolynomial.X t ^ b with hMdef
  set E0 : Fin p →₀ ℕ := Finsupp.single s a + Finsupp.single t b with hE0
  have hM : M = MvPolynomial.monomial E0 1 := by
    simp only [hMdef, hE0, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
  have hEα : (Finsupp.equivFunOnFinite.symm (Pi.single s a + Pi.single t b : Fin p → ℕ)) = E0 := by
    ext i
    simp only [Finsupp.coe_equivFunOnFinite_symm, hE0, Finsupp.add_apply, Finsupp.single_apply,
      Pi.add_apply, Pi.single_apply, eq_comm]
  have hsum : ∑ i, (Pi.single s a + Pi.single t b : Fin p → ℕ) i ≤ N := by
    simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib]
    simp [hN, Finset.sum_pi_single']
  have hsumE0 : ∑ i, E0 i ≤ N := by
    have hcoe : (⇑E0 : Fin p → ℕ) = Pi.single s a + Pi.single t b := by
      rw [← hEα, Finsupp.coe_equivFunOnFinite_symm]
    simp only [hcoe]
    exact hsum
  have hfa : AnalyticOnNhd ℂ (fun X : ComplexSpace p => X s ^ a * X t ^ b) (Metric.ball 0 ρ) := by
    intro X _
    exact ((((ContinuousLinearMap.proj s : ComplexSpace p →L[ℂ] ℂ).analyticAt X).pow a).mul
      (((ContinuousLinearMap.proj t : ComplexSpace p →L[ℂ] ℂ).analyticAt X).pow b))
  have hmain := multiTaylorCoefficient_mul hρ hfa hG N (Pi.single s a + Pi.single t b) hsum
  have hfun : (fun X : ComplexSpace p => X s ^ a * X t ^ b * G X) =
      fun X => (X s ^ a * X t ^ b) * G X := rfl
  rw [hfun, hmain, hEα]
  have hPcoeff : ∀ u : Fin p →₀ ℕ,
      (finiteFastPolynomial N (multiTaylorCoefficient (fun X : ComplexSpace p => X s ^ a * X t ^ b))).coeff u
        = if u = E0 then 1 else 0 := by
    intro u
    rw [finiteFastPolynomial_coeff]
    have hfunM : (fun X : ComplexSpace p => X s ^ a * X t ^ b) =
        fun X : ComplexSpace p => MvPolynomial.eval X M := by
      funext X
      simp [hMdef]
    have hcoeffM : multiTaylorCoefficient (fun X : ComplexSpace p => X s ^ a * X t ^ b)
        (fun i => u i) = M.coeff u := by
      rw [hfunM, multiTaylorCoefficient_eval]
      simp
    rw [hcoeffM, hM, MvPolynomial.coeff_monomial]
    by_cases hu : u = E0
    · subst hu
      rw [if_pos hsumE0, if_pos rfl]
    · rw [if_neg (Ne.symm hu)]
      split_ifs <;> simp_all
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (E0, 0)]
  · rw [hPcoeff E0, if_pos rfl, one_mul]
    rw [finiteFastPolynomial_coeff, if_pos (by simp)]
    exact multiTaylorCoefficient_zero_index G
  · rintro ⟨u, v⟩ hxy hne
    have hxy' := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
    by_cases hA : u = E0
    · exfalso
      apply hne
      have hv : v = 0 := by
        rw [hA] at hxy'
        exact (add_eq_left.mp hxy')
      simp [hA, hv]
    · simp [hPcoeff u, hA]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero E0)) h

/-! ### Taylor coefficients vanish along an invariant direction -/

private theorem leadChild_fderiv_single_eq_zero {p : ℕ} (u : Fin p) (g : ComplexSpace p → ℂ)
    (hg : ∀ (Y : ComplexSpace p) (c : ℂ), g (Y + Pi.single u c) = g Y) (X : ComplexSpace p) (c : ℂ) :
    fderiv ℂ g X (Pi.single u c) = 0 := by
  by_cases hd : DifferentiableAt ℂ g X
  · have hline : HasDerivAt (fun t : ℂ => X + t • (Pi.single u c : ComplexSpace p))
        (Pi.single u c) 0 := by
      have h1 := ((hasDerivAt_id' (0 : ℂ)).smul_const (Pi.single u c : ComplexSpace p)).const_add X
      simpa using h1
    have hcomp := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hline (by simp)
    have hconst : (fun t : ℂ => g (X + t • (Pi.single u c : ComplexSpace p))) = fun _ => g X := by
      funext t
      have hsm : t • (Pi.single u c : ComplexSpace p) = Pi.single u (t * c) := by
        funext j
        by_cases hj : j = u
        · subst hj; simp
        · simp [Pi.single_apply, hj]
      rw [hsm]
      exact hg X (t * c)
    have hzero : HasDerivAt (fun t : ℂ => g (X + t • (Pi.single u c : ComplexSpace p))) 0 0 := by
      rw [hconst]
      exact hasDerivAt_const _ _
    exact HasDerivAt.unique hcomp hzero
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simp

private theorem leadChild_cpj_invariant {p : ℕ} (u : Fin p) (f : ComplexSpace p → ℂ)
    (hf : ∀ (X : ComplexSpace p) (c : ℂ), f (X + Pi.single u c) = f X) :
    ∀ word : List (Fin p), ∀ (X : ComplexSpace p) (c : ℂ),
      complexProfileJet word f (X + Pi.single u c) = complexProfileJet word f X := by
  intro word
  induction word with
  | nil => intro X c; exact hf X c
  | cons i rest ih =>
    intro X c
    show fderiv ℂ (complexProfileJet rest f) (X + Pi.single u c) (Pi.single i 1) =
      fderiv ℂ (complexProfileJet rest f) X (Pi.single i 1)
    have h1 : (fun Y => complexProfileJet rest f (Y + Pi.single u c)) = complexProfileJet rest f :=
      funext fun Y => ih Y c
    have h2 : fderiv ℂ (fun Y => complexProfileJet rest f (Y + Pi.single u c)) X =
        fderiv ℂ (complexProfileJet rest f) (X + Pi.single u c) := by
      rw [fderiv_comp_add_right]
    rw [h1] at h2
    rw [h2]

private theorem leadChild_cpj_eq_zero {p : ℕ} (u : Fin p) (f : ComplexSpace p → ℂ)
    (hf : ∀ (X : ComplexSpace p) (c : ℂ), f (X + Pi.single u c) = f X) :
    ∀ word : List (Fin p), u ∈ word → ∀ X : ComplexSpace p, complexProfileJet word f X = 0 := by
  intro word
  induction word with
  | nil => intro h; simp at h
  | cons i rest ih =>
    intro hu X
    show fderiv ℂ (complexProfileJet rest f) X (Pi.single i 1) = 0
    by_cases hiu : i = u
    · subst hiu
      exact leadChild_fderiv_single_eq_zero i (complexProfileJet rest f)
        (leadChild_cpj_invariant i f hf rest) X 1
    · have hur : u ∈ rest := by
        rcases List.mem_cons.mp hu with h | h
        · exact absurd h.symm hiu
        · exact h
      have h0 : complexProfileJet rest f = fun _ => 0 := funext fun Y => ih hur Y
      rw [h0]
      simp

private theorem leadChild_mTC_eq_zero_of_invariant {p : ℕ} (u : Fin p) (f : ComplexSpace p → ℂ)
    (hf : ∀ (X : ComplexSpace p) (c : ℂ), f (X + Pi.single u c) = f X) {β : Fin p → ℕ}
    (hβ : 0 < β u) : multiTaylorCoefficient f β = 0 := by
  unfold multiTaylorCoefficient
  have hu : u ∈ (List.finRange p).flatMap (fun i => List.replicate (β i) i) := by
    rw [List.mem_flatMap]
    exact ⟨u, List.mem_finRange u, List.mem_replicate.mpr ⟨by omega, rfl⟩⟩
  have hz := leadChild_cpj_eq_zero u f hf _ hu 0
  rw [hz, zero_div]

/-! ### First indices of exponent vectors -/

private theorem leadChild_flagFirstIndex_eq {m : ℕ} (ν : Space m) (j : Fin m) (hj : ν j ≠ 0)
    (hbefore : ∀ l : Fin m, l.val < j.val → ν l = 0) : flagFirstIndex ν = j.val := by
  classical
  have h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := ⟨j.val, j.isLt, by simpa using hj⟩
  unfold flagFirstIndex
  rw [dif_pos h]
  apply le_antisymm
  · exact Nat.find_min' h ⟨j.isLt, by simpa using hj⟩
  · by_contra hlt
    push_neg at hlt
    obtain ⟨hl, hne⟩ := Nat.find_spec h
    exact hne (hbefore ⟨Nat.find h, hl⟩ hlt)

private theorem leadChild_le_flagFirstIndex {m : ℕ} (ν : Space m) (i : ℕ) (hi : i < m)
    (hzero : ∀ l : Fin m, l.val ≤ i → ν l = 0) : i + 1 ≤ flagFirstIndex ν := by
  classical
  unfold flagFirstIndex
  split_ifs with h
  · obtain ⟨hl, hne⟩ := Nat.find_spec h
    by_contra hlt
    push_neg at hlt
    exact hne (hzero ⟨Nat.find h, hl⟩ (Nat.lt_succ_iff.mp hlt))
  · omega

/-! ### Slot values of the stable presentation -/

private theorem leadChild_exp_zero (A : PrimitiveFlagMap (.stable S C) D) :
    stableExponent A (0 : Fin (m + 3)) = (stablePrimary A).coefficient := by
  simp [stableExponent]

private theorem leadChild_exp_one (A : PrimitiveFlagMap (.stable S C) D) :
    stableExponent A (1 : Fin (m + 3)) =
      (stablePrimary A).coefficient - F.coefficient (stableLeadNode A) := by
  simp [stableExponent]

private theorem leadChild_exp_two (A : PrimitiveFlagMap (.stable S C) D) :
    stableExponent A (2 : Fin (m + 3)) = F.coefficient (stableLeadNode A) := by
  simp [stableExponent, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]

private theorem leadChild_exp_ratio_used (A : PrimitiveFlagMap (.stable S C) D) (l : Fin m)
    (h : StableRatioUsed A l) :
    stableExponent A (stableRatioIndex l) = F.coefficient (stableLeadNode A) - F.coefficient l := by
  simp [stableExponent, stableRatioIndex, stableRatioNode, h]

private theorem leadChild_exp_ratio_unused (A : PrimitiveFlagMap (.stable S C) D) (l : Fin m)
    (h : ¬ StableRatioUsed A l) :
    stableExponent A (stableRatioIndex l) = (stablePrimary A).coefficient := by
  simp [stableExponent, stableRatioIndex, stableRatioNode, h]

private theorem leadChild_factor_zero {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E)
    (w : ComplexSpace n) :
    stableFactor Y (0 : Fin (m + 3)) w = Complex.exp (-Y.clock.value w) := by
  simp [stableFactor]

private theorem leadChild_factor_one {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E)
    (w : ComplexSpace n) :
    stableFactor Y (1 : Fin (m + 3)) w =
      Complex.exp (E.background w (stableLeadNode A) - Y.clock.value w) := by
  simp [stableFactor]

private theorem leadChild_factor_two {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E)
    (w : ComplexSpace n) :
    stableFactor Y (2 : Fin (m + 3)) w =
      Complex.exp (-E.background w (stableLeadNode A)) / (stableLeadCoeff A : ℂ) := by
  simp [stableFactor, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]

private theorem leadChild_factor_ratio_used {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) (w : ComplexSpace n) (l : Fin m) (h : StableRatioUsed A l) :
    stableFactor Y (stableRatioIndex l) w =
      Complex.exp (E.background w l - E.background w (stableLeadNode A)) := by
  simp [stableFactor, stableRatioIndex, stableRatioNode, h]

/-! ### The matching family at the leading band -/

/-- The multi-index of the charge-`κ` child at inverse degree of the leading band: the `ζ` slot
carries `κ - ℓ`, the `Z_i ζ` slot carries `ℓ`, all other slots are zero. -/
private def leadChildMult (κ ℓ : ℕ) : Fin (m + 3) → ℕ :=
  Pi.single 0 (κ - ℓ) + Pi.single 1 ℓ

private theorem leadChild_sum_family (e : Fin (m + 3) → ℝ) (κ ℓ : ℕ) :
    ∑ t, ((leadChildMult (m := m) κ ℓ t : ℕ) : ℝ) * e t =
      ((κ - ℓ : ℕ) : ℝ) * e 0 + (ℓ : ℝ) * e 1 := by
  have hsplit : ∀ t : Fin (m + 3), ((leadChildMult (m := m) κ ℓ t : ℕ) : ℝ) * e t =
      (if t = 0 then ((κ - ℓ : ℕ) : ℝ) * e t else 0) + (if t = 1 then (ℓ : ℝ) * e t else 0) := by
    intro t
    by_cases h0 : t = 0
    · subst h0
      have h1 : (0 : Fin (m + 3)) ≠ 1 := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [leadChildMult, Pi.single_apply, h1]
    · by_cases h1 : t = 1
      · subst h1
        simp [leadChildMult, Pi.single_apply, h0]
      · simp [leadChildMult, Pi.single_apply, h0, h1]
  rw [Finset.sum_congr rfl fun t _ => hsplit t, Finset.sum_add_distrib]
  simp

/-! ### First indices of the stable slots -/

private theorem leadChild_coeff_lt_zero (A : PrimitiveFlagMap (.stable S C) D) (l : Fin m)
    (hl : l.val < (stableLeadNode A).val) : (stablePrimary A).coefficient l = 0 :=
  (stablePrimary A).positive_leading.choose_spec.2 l (Fin.lt_def.mpr hl)

private theorem leadChild_ff_zero (A : PrimitiveFlagMap (.stable S C) D) :
    flagFirstIndex (stableExponent A 0) = (stableLeadNode A).val := by
  rw [leadChild_exp_zero]
  apply leadChild_flagFirstIndex_eq
  · exact (stableLeadCoeff_pos A).ne'
  · intro l hl
    exact leadChild_coeff_lt_zero A l hl

private theorem leadChild_ff_one (A : PrimitiveFlagMap (.stable S C) D) :
    flagFirstIndex (stableExponent A 1) = (stableLeadNode A).val := by
  rw [leadChild_exp_one]
  apply leadChild_flagFirstIndex_eq
  · simp only [Pi.sub_apply, F.triangular (stableLeadNode A) (stableLeadNode A) le_rfl, sub_zero]
    exact (stableLeadCoeff_pos A).ne'
  · intro l hl
    simp only [Pi.sub_apply, leadChild_coeff_lt_zero A l hl,
      F.triangular (stableLeadNode A) l (Fin.le_iff_val_le_val.mpr hl.le), zero_sub, sub_zero]

private theorem leadChild_not_early_two (A : PrimitiveFlagMap (.stable S C) D)
    (hi : (stableLeadNode A).val < m) :
    (stableLeadNode A).val + 1 ≤ flagFirstIndex (stableExponent A 2) := by
  rw [leadChild_exp_two]
  apply leadChild_le_flagFirstIndex _ _ hi
  intro l hl
  exact F.triangular (stableLeadNode A) l (Fin.le_iff_val_le_val.mpr hl)

private theorem leadChild_used_lt (A : PrimitiveFlagMap (.stable S C) D) {l : Fin m}
    (h : StableRatioUsed A l) : (stableLeadNode A).val < l.val := by
  rcases lt_trichotomy l.val (stableLeadNode A).val with hlt | heq | hgt
  · exact absurd (leadChild_coeff_lt_zero A l hlt) h.2
  · exact absurd (Fin.ext heq) h.1
  · exact hgt

private theorem leadChild_not_early_ratio_used (A : PrimitiveFlagMap (.stable S C) D) {l : Fin m}
    (h : StableRatioUsed A l) :
    (stableLeadNode A).val + 1 ≤ flagFirstIndex (stableExponent A (stableRatioIndex l)) := by
  rw [leadChild_exp_ratio_used A l h]
  have hlt := leadChild_used_lt A h
  apply leadChild_le_flagFirstIndex _ _ (lt_of_lt_of_le hlt (Nat.le_of_lt l.isLt))
  intro l' hl'
  have h1 : F.coefficient (stableLeadNode A) l' = 0 :=
    F.triangular (stableLeadNode A) l' (Fin.le_iff_val_le_val.mpr hl')
  have hl2 : (Fin.mk l'.val (by omega) : Fin m) ≤ l := by
    rw [Fin.le_iff_val_le_val]; simp; omega
  have h2 : F.coefficient l l' = 0 := F.triangular l l' (Fin.le_iff_val_le_val.mpr (by omega))
  simp [h1, h2]

/-! ### The family matches the leading prefix -/

private theorem leadChild_matches_family (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E)
    (κ d ℓ : ℕ) (hℓ : ℓ ≤ κ) (hlt : (stableLeadNode A).val + 1 ≤ m) :
    (stablePresentation X C word Y κ d).Matches ((stableLeadNode A).val + 1) hlt
      (stableLeadPrefix A κ) (leadChildMult κ ℓ) := by
  refine ⟨fun (t : Fin (m + 3)) ht => ?_, fun l => ?_⟩
  · by_cases h0 : t = 0
    · subst h0
      exact absurd (show flagFirstIndex (stableExponent A 0) < (stableLeadNode A).val + 1 by
        rw [leadChild_ff_zero]; omega) ht
    · by_cases h1 : t = 1
      · subst h1
        exact absurd (show flagFirstIndex (stableExponent A 1) < (stableLeadNode A).val + 1 by
          rw [leadChild_ff_one]; omega) ht
      · simp [leadChildMult, Pi.single_apply, h0, h1]
  · show ∑ t, ((leadChildMult κ ℓ t : ℕ) : ℝ) * stableExponent A t
        ⟨l.val, lt_of_lt_of_le l.isLt hlt⟩ = stableLeadPrefix A κ l
    rw [leadChild_sum_family (fun t => stableExponent A t ⟨l.val, lt_of_lt_of_le l.isLt hlt⟩)]
    rw [leadChild_exp_zero, leadChild_exp_one]
    unfold stableLeadPrefix
    by_cases hli : l.val = (stableLeadNode A).val
    · have hfin : (⟨l.val, lt_of_lt_of_le l.isLt hlt⟩ : Fin m) = stableLeadNode A := Fin.ext hli
      rw [if_pos hli, hfin]
      simp only [Pi.sub_apply, F.triangular (stableLeadNode A) (stableLeadNode A) le_rfl, sub_zero]
      rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hℓ]
      simp [stableLeadCoeff, mul_comm]
    · have hlt' : l.val < (stableLeadNode A).val := by omega
      have hz := leadChild_coeff_lt_zero A ⟨l.val, lt_of_lt_of_le l.isLt hlt⟩ hlt'
      have hF := F.triangular (stableLeadNode A) ⟨l.val, lt_of_lt_of_le l.isLt hlt⟩
        (Fin.le_iff_val_le_val.mpr hlt'.le)
      rw [if_neg hli]
      simp [hz, hF]

/-! ### Taylor coefficients of the stable value at the family -/

private theorem leadChild_ball_room {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E)
    (p : (Fin (m + 3) → ℂ) × ComplexSpace n) (hp : p ∈ stableRoom (B := B) Y) :
    ∃ r > 0, ∀ Xs : Fin (m + 3) → ℂ, ‖Xs‖ < r → (p.1 + Xs, p.2) ∈ stableRoom (B := B) Y := by
  have hopen := isOpen_stableRoom (B := B) Y
  have hφ : Continuous fun Xs : Fin (m + 3) → ℂ => (p.1 + Xs, p.2) := by fun_prop
  have hU : IsOpen ((fun Xs : Fin (m + 3) → ℂ => (p.1 + Xs, p.2)) ⁻¹' stableRoom (B := B) Y) :=
    hopen.preimage hφ
  have h0 : (0 : Fin (m + 3) → ℂ) ∈
      (fun Xs : Fin (m + 3) → ℂ => (p.1 + Xs, p.2)) ⁻¹' stableRoom (B := B) Y := by
    simpa using hp
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU 0 h0
  refine ⟨r, hr, fun Xs hXs => hsub ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact hXs

private theorem leadChild_analyticAt_theta {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) (z0 : Fin (m + 3) → ℂ) (w : ComplexSpace n) (Xs : Fin (m + 3) → ℂ) :
    AnalyticAt ℂ (fun Ys : Fin (m + 3) → ℂ => stableTheta Y (z0 + Ys, w)) Xs := by
  have hcoord : ∀ j : Fin (m + 3), AnalyticAt ℂ (fun Ys : Fin (m + 3) → ℂ => z0 j + Ys j) Xs :=
    fun j => analyticAt_const.add ((ContinuousLinearMap.proj j : (Fin (m + 3) → ℂ) →L[ℂ] ℂ).analyticAt Xs)
  unfold stableTheta
  simp only [Pi.add_apply]
  exact (Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.mul (hcoord _)).add
    (analyticAt_const.mul (hcoord 2))

private theorem leadChild_mTC_sum {q : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (s : Finset ℕ)
    (f : ℕ → ComplexSpace q → ℂ) (hf : ∀ j ∈ s, AnalyticOnNhd ℂ (f j) (Metric.ball 0 ρ))
    (β : Fin q → ℕ) :
    multiTaylorCoefficient (fun X => ∑ j ∈ s, f j X) β = ∑ j ∈ s, multiTaylorCoefficient (f j) β := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h := multiTaylorCoefficient_const_mul (f := fun _ : ComplexSpace q => (1 : ℂ)) hρ
        analyticOnNhd_const (0 : ℂ) β
      simpa using h
  | insert a s ha ih =>
      have hs : ∀ j ∈ s, AnalyticOnNhd ℂ (f j) (Metric.ball 0 ρ) :=
        fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hsum : AnalyticOnNhd ℂ (fun X => ∑ j ∈ s, f j X) (Metric.ball 0 ρ) :=
        fun X hX => Finset.analyticAt_fun_sum _ fun j hj => hs j hj X hX
      have hfun : (fun X => ∑ j ∈ insert a s, f j X) = fun X => f a X + ∑ j ∈ s, f j X :=
        funext fun X => Finset.sum_insert ha
      rw [hfun, multiTaylorCoefficient_add hρ (hf a (Finset.mem_insert_self a s)) hsum β, ih hs,
        Finset.sum_insert ha]

/-- The coefficient of the charge-`ℓ` term of the stable value, as a function of the small arguments
(its ordinary inputs and the frozen point `p` fixed). -/
private def leadChildGf (X : StableChargeDescription Φ) (C : StableCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (κ d ℓ : ℕ)
    (p : (Fin (m + 3) → ℂ) × ComplexSpace n) (Xs : Fin (m + 3) → ℂ) : ℂ :=
  stableTripleJetCoefficient C word X.coefficient κ ℓ d (stableBoundedPointAt Y p.2) *
    ((stableLeadCoeff A : ℂ) * (1 + stableTheta Y (p.1 + Xs, p.2))) ^ ℓ *
    ((p.1 + Xs) 2 * (1 + stableTheta Y (p.1 + Xs, p.2))⁻¹) ^ d

private theorem leadChild_analytic_Gf (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E)
    (κ d ℓ : ℕ) (p : (Fin (m + 3) → ℂ) × ComplexSpace n) {r : ℝ}
    (hball : ∀ Xs : Fin (m + 3) → ℂ, ‖Xs‖ < r → (p.1 + Xs, p.2) ∈ stableRoom (B := B) Y) :
    AnalyticOnNhd ℂ (leadChildGf X C word Y κ d ℓ p) (Metric.ball 0 r) := by
  intro Xs hXs
  have hmem := hball Xs (mem_ball_zero_iff.mp hXs)
  have hne : 1 + stableTheta Y (p.1 + Xs, p.2) ≠ 0 := by
    intro h
    have hΘ : stableTheta Y (p.1 + Xs, p.2) = -1 := by linear_combination h
    have hb := hmem.2.2
    rw [hΘ, norm_neg, norm_one] at hb
    norm_num at hb
  have hΘa : AnalyticAt ℂ (fun Ys : Fin (m + 3) → ℂ => stableTheta Y (p.1 + Ys, p.2)) Xs :=
    leadChild_analyticAt_theta Y p.1 p.2 Xs
  have hone : AnalyticAt ℂ (fun Ys : Fin (m + 3) → ℂ => 1 + stableTheta Y (p.1 + Ys, p.2)) Xs :=
    analyticAt_const.add hΘa
  have hinv : AnalyticAt ℂ (fun Ys : Fin (m + 3) → ℂ => (1 + stableTheta Y (p.1 + Ys, p.2))⁻¹) Xs :=
    hone.inv hne
  have hz2 : AnalyticAt ℂ (fun Ys : Fin (m + 3) → ℂ => (p.1 + Ys) 2) Xs :=
    analyticAt_const.add ((ContinuousLinearMap.proj 2 : (Fin (m + 3) → ℂ) →L[ℂ] ℂ).analyticAt Xs)
  unfold leadChildGf
  exact (analyticAt_const.mul ((analyticAt_const.mul hone).pow ℓ)).mul
    (((hz2).mul hinv).pow d)

private theorem leadChild_taylor_family (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E)
    (κ d ℓ : ℕ) (hℓ : ℓ ≤ κ) {p : (Fin (m + 3) → ℂ) × ComplexSpace n}
    (hp : p ∈ stableRoom (B := B) Y) (h0 : p.1 0 = 0) (h1 : p.1 1 = 0) :
    smallTaylorCoeff (stableValue X C word Y κ d) p (leadChildMult κ ℓ) =
      stableTripleJetCoefficient C word X.coefficient κ ℓ d (stableBoundedPointAt Y p.2) *
        ((stableLeadCoeff A : ℂ) * (1 + stableTheta Y p)) ^ ℓ *
        (p.1 2 * (1 + stableTheta Y p)⁻¹) ^ d := by
  have hana : AnalyticOnNhd ℂ (stableValue X C word Y κ d) (stableRoom (B := B) Y) :=
    analyticOnNhd_stableValue X C word Y κ d
  rw [smallTaylorCoeff_eq_multiTaylorCoefficient (isOpen_stableRoom (B := B) Y) hana hp]
  obtain ⟨r, hr, hball⟩ := leadChild_ball_room Y p hp
  have hr2 : (0 : ℝ) < r / 2 := by linarith
  have hr2' : r / 2 < r := by linarith
  -- the slice is the sum of the charge terms
  have hslice : ∀ Xs : Fin (m + 3) → ℂ,
      stableValue X C word Y κ d (p.1 + Xs, p.2) =
        ∑ ℓ' ∈ Finset.range (κ + 1), Xs 0 ^ (κ - ℓ') * Xs 1 ^ ℓ' * leadChildGf X C word Y κ d ℓ' p Xs := by
    intro Xs
    have e0 : (p.1 + Xs) 0 = Xs 0 := by simp [h0]
    have e1 : (p.1 + Xs) 1 = Xs 1 := by simp [h1]
    unfold stableValue leadChildGf
    dsimp only
    simp only [e0, e1, mul_pow]
    refine Finset.sum_congr rfl fun ℓ' _ => ?_
    ring
  have hfg : ∀ Xs : Fin (m + 3) → ℂ, ‖Xs‖ < r →
      (fun Ys => stableValue X C word Y κ d (p.1 + Ys, p.2)) Xs =
        (fun Ys => ∑ ℓ' ∈ Finset.range (κ + 1),
          Ys 0 ^ (κ - ℓ') * Ys 1 ^ ℓ' * leadChildGf X C word Y κ d ℓ' p Ys) Xs := by
    intro Xs _
    exact hslice Xs
  rw [multiTaylorCoefficient_congr hr (fun Xs hXs => hfg Xs hXs) (leadChildMult κ ℓ)]
  rw [leadChild_mTC_sum hr (Finset.range (κ + 1))
    (fun ℓ' Ys => Ys 0 ^ (κ - ℓ') * Ys 1 ^ ℓ' * leadChildGf X C word Y κ d ℓ' p Ys)]
  · rw [Finset.sum_eq_single ℓ]
    · have hGℓ := leadChild_analytic_Gf X C word Y κ d ℓ p hball
      have hmono := leadChild_mTC_monomial_mul hr hGℓ (0 : Fin (m + 3)) 1 (κ - ℓ) ℓ
      show multiTaylorCoefficient (fun Ys => Ys 0 ^ (κ - ℓ) * Ys 1 ^ ℓ *
        leadChildGf X C word Y κ d ℓ p Ys) (leadChildMult κ ℓ) = _
      rw [show leadChildMult κ ℓ = Pi.single (0 : Fin (m + 3)) (κ - ℓ) + Pi.single 1 ℓ from rfl, hmono]
      simp [leadChildGf]
    · intro b hb hbne
      have hGb := leadChild_analytic_Gf X C word Y κ d b p hball
      have hbκ : b ≤ κ := by
        simp only [Finset.mem_range] at hb
        omega
      rcases lt_or_gt_of_ne hbne with hlt | hgt
      · have hcongr : multiTaylorCoefficient (fun Ys => Ys 0 ^ (κ - b) * Ys 1 ^ b *
            leadChildGf X C word Y κ d b p Ys) (leadChildMult κ ℓ) =
            multiTaylorCoefficient (fun z => z 0 ^ (κ - b) *
              (z 1 ^ b * leadChildGf X C word Y κ d b p z)) (leadChildMult κ ℓ) :=
          multiTaylorCoefficient_congr hr (fun Ys _ => by ring) _
        rw [hcongr]
        have hG' : AnalyticOnNhd ℂ (fun z : Fin (m + 3) → ℂ => z 1 ^ b *
            leadChildGf X C word Y κ d b p z) (Metric.ball 0 r) := fun z hz =>
          ((ContinuousLinearMap.proj (1 : Fin (m + 3)) : (Fin (m + 3) → ℂ) →L[ℂ] ℂ).analyticAt z).pow b
            |>.mul (hGb z hz)
        exact multiTaylorCoefficient_pow_mul_eq_zero (t := 0) (d := κ - b) hr2 hr2' hG'
          (by simp [leadChildMult]; omega)
      · have hcongr : multiTaylorCoefficient (fun Ys => Ys 0 ^ (κ - b) * Ys 1 ^ b *
            leadChildGf X C word Y κ d b p Ys) (leadChildMult κ ℓ) =
            multiTaylorCoefficient (fun z => z 1 ^ b *
              (z 0 ^ (κ - b) * leadChildGf X C word Y κ d b p z)) (leadChildMult κ ℓ) :=
          multiTaylorCoefficient_congr hr (fun Ys _ => by ring) _
        rw [hcongr]
        have hG' : AnalyticOnNhd ℂ (fun z : Fin (m + 3) → ℂ => z 0 ^ (κ - b) *
            leadChildGf X C word Y κ d b p z) (Metric.ball 0 r) := fun z hz =>
          ((ContinuousLinearMap.proj (0 : Fin (m + 3)) : (Fin (m + 3) → ℂ) →L[ℂ] ℂ).analyticAt z).pow
            (κ - b) |>.mul (hGb z hz)
        exact multiTaylorCoefficient_pow_mul_eq_zero (t := 1) (d := b) hr2 hr2' hG'
          (by simp [leadChildMult]; omega)
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (by omega))
  · intro ℓ' _ Ys hYs
    exact ((((ContinuousLinearMap.proj (0 : Fin (m + 3)) : (Fin (m + 3) → ℂ) →L[ℂ] ℂ).analyticAt Ys).pow
      (κ - ℓ')).mul (((ContinuousLinearMap.proj (1 : Fin (m + 3)) : (Fin (m + 3) → ℂ) →L[ℂ] ℂ).analyticAt
      Ys).pow ℓ')).mul (leadChild_analytic_Gf X C word Y κ d ℓ' p hball Ys hYs)

/-! ### Scale, shift and clock identities -/

private theorem leadChild_scale_dep (x : ComplexSpace (n + k)) {i : Fin m}
    (hi : i ∉ Set.range F.freeNode) :
    flagScales E x i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScales E x j +
      E.background (complexOrdinaryPart x) i) := by
  unfold flagScales
  exact flagScaleVector_dependent F _ _ hi

private theorem leadChild_flagShift_zero (E' : FlagChartExtension D) (ν : Space m)
    (x : ComplexSpace (n + k)) :
    flagShiftFrom E' 0 ν x = Complex.exp (-∑ l : Fin m, (ν l : ℂ) * flagScales E' x l) := by
  simp [flagShiftFrom]

/-- The clock coefficients split off the leading node. -/
private theorem leadChild_clock_split (A : PrimitiveFlagMap (.stable S C) D)
    (x : ComplexSpace (n + k)) :
    ∑ l : Fin m, ((stablePrimary A).coefficient l : ℂ) * flagScales E x l =
      (stableLeadCoeff A : ℂ) * flagScales E x (stableLeadNode A) +
        ∑ l : Fin m, if (stableLeadNode A).val + 1 ≤ l.val then
          ((stablePrimary A).coefficient l : ℂ) * flagScales E x l else 0 := by
  have hpt : ∀ l : Fin m, ((stablePrimary A).coefficient l : ℂ) * flagScales E x l =
      (if l = stableLeadNode A then (stableLeadCoeff A : ℂ) * flagScales E x (stableLeadNode A) else 0) +
        (if (stableLeadNode A).val + 1 ≤ l.val then ((stablePrimary A).coefficient l : ℂ) * flagScales E x l
          else 0) := by
    intro l
    rcases lt_trichotomy l.val (stableLeadNode A).val with hlt | heq | hgt
    · have hz : (stablePrimary A).coefficient l = 0 := leadChild_coeff_lt_zero A l hlt
      have hne : l ≠ stableLeadNode A := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      have hnle : ¬ ((stableLeadNode A).val + 1 ≤ l.val) := by omega
      simp [hz, hne, hnle]
    · have hl : l = stableLeadNode A := Fin.ext heq
      have hnle : ¬ ((stableLeadNode A).val + 1 ≤ l.val) := by omega
      simp [hl, hnle, stableLeadCoeff]
    · have hne : l ≠ stableLeadNode A := fun h => by rw [h] at hgt; exact lt_irrefl _ hgt
      have hle : (stableLeadNode A).val + 1 ≤ l.val := by omega
      simp [hne, hle]
  have h1 : ∑ l : Fin m, (if l = stableLeadNode A then (stableLeadCoeff A : ℂ) *
      flagScales E x (stableLeadNode A) else 0) =
      (stableLeadCoeff A : ℂ) * flagScales E x (stableLeadNode A) := by
    simp
  rw [Finset.sum_congr rfl (fun l _ => hpt l), Finset.sum_add_distrib, h1]

private theorem leadChild_shift_one {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E)
    (x : ComplexSpace (n + k)) :
    flagShiftFrom E ((stableLeadNode A).val + 1) (stableExponent A 1) x *
        stableFactor Y (1 : Fin (m + 3)) (complexOrdinaryPart x) =
      (flagShiftFrom E ((stableLeadNode A).val + 1) (stableExponent A 0) x *
        stableFactor Y (0 : Fin (m + 3)) (complexOrdinaryPart x)) * flagScales E x (stableLeadNode A) := by
  have hi : stableLeadNode A ∉ Set.range F.freeNode :=
    (stablePrimary A).primary_logs (stableLeadNode A) (stableLeadCoeff_pos A).ne'
  rw [leadChild_exp_one, leadChild_exp_zero, leadChild_factor_zero, leadChild_factor_one,
    leadChild_scale_dep x hi]
  have hsplit : ∀ l : Fin m,
      (if (stableLeadNode A).val + 1 ≤ l.val then
        (((((stablePrimary A).coefficient - F.coefficient (stableLeadNode A)) l : ℝ)) : ℂ) *
          flagScales E x l else 0) =
        (if (stableLeadNode A).val + 1 ≤ l.val then ((stablePrimary A).coefficient l : ℂ) *
          flagScales E x l else 0) -
        (if (stableLeadNode A).val + 1 ≤ l.val then (F.coefficient (stableLeadNode A) l : ℂ) *
          flagScales E x l else 0) := by
    intro l
    by_cases h : (stableLeadNode A).val + 1 ≤ l.val
    · simp only [h, if_true, Pi.sub_apply]
      push_cast
      ring
    · simp [h]
  have hFsum : ∑ l : Fin m, (if (stableLeadNode A).val + 1 ≤ l.val then
      (F.coefficient (stableLeadNode A) l : ℂ) * flagScales E x l else 0) =
      ∑ l : Fin m, (F.coefficient (stableLeadNode A) l : ℂ) * flagScales E x l := by
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : (stableLeadNode A).val + 1 ≤ l.val
    · simp [h]
    · have hz : F.coefficient (stableLeadNode A) l = 0 :=
        F.triangular (stableLeadNode A) l (Fin.le_iff_val_le_val.mpr (by omega))
      simp [h, hz]
  unfold flagShiftFrom
  rw [Finset.sum_congr rfl (fun l _ => hsplit l), Finset.sum_sub_distrib, hFsum]
  simp only [← Complex.exp_add]
  congr 1
  ring

private theorem leadChild_shift_zero_clock {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E)
    (x : ComplexSpace (n + k)) :
    Complex.exp (-((stableLeadCoeff A : ℂ)) * flagScales E x (stableLeadNode A)) *
        (flagShiftFrom E ((stableLeadNode A).val + 1) (stableExponent A 0) x *
          stableFactor Y (0 : Fin (m + 3)) (complexOrdinaryPart x)) =
      Complex.exp (-(∑ l : Fin m, ((stablePrimary A).coefficient l : ℂ) * flagScales E x l +
        Y.clock.value (complexOrdinaryPart x))) := by
  rw [leadChild_exp_zero, leadChild_factor_zero]
  unfold flagShiftFrom
  rw [leadChild_clock_split A x]
  simp only [← Complex.exp_add]
  congr 1
  ring

private theorem leadChild_pointAt_two (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (κ d : ℕ)
    (x : ComplexSpace (n + k)) :
    ((stablePresentation X C word Y κ d).pointAt ((stableLeadNode A).val + 1) x).1 (2 : Fin (m + 3)) =
      1 / ((stableLeadCoeff A : ℂ) * flagScales E x (stableLeadNode A)) := by
  have hi : stableLeadNode A ∉ Set.range F.freeNode :=
    (stablePrimary A).primary_logs (stableLeadNode A) (stableLeadCoeff_pos A).ne'
  have hnot : ¬ (stablePresentation X C word Y κ d).Early ((stableLeadNode A).val + 1)
      (2 : Fin (m + 3)) := by
    show ¬ flagFirstIndex (stableExponent A 2) < (stableLeadNode A).val + 1
    have := leadChild_not_early_two A (stableLeadNode A).isLt
    omega
  unfold FlagPresentation.pointAt
  simp only [hnot, ite_false]
  unfold FlagPresentation.argument
  change flagShiftFrom E 0 (stableExponent A 2) x * stableFactor Y (2 : Fin (m + 3)) (complexOrdinaryPart x) = _
  rw [leadChild_exp_two, leadChild_factor_two, leadChild_flagShift_zero, leadChild_scale_dep x hi]
  have hA : (stableLeadCoeff A : ℂ) ≠ 0 := by exact_mod_cast (stableLeadCoeff_pos A).ne'
  simp only [Complex.exp_add, Complex.exp_neg]
  field_simp

private theorem leadChild_pointAt_ratio (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (κ d : ℕ)
    (x : ComplexSpace (n + k)) {l : Fin m} (h : StableRatioUsed A l) :
    ((stablePresentation X C word Y κ d).pointAt ((stableLeadNode A).val + 1) x).1
        (stableRatioIndex l) = flagScales E x l / flagScales E x (stableLeadNode A) := by
  have hi : stableLeadNode A ∉ Set.range F.freeNode :=
    (stablePrimary A).primary_logs (stableLeadNode A) (stableLeadCoeff_pos A).ne'
  have hl : l ∉ Set.range F.freeNode :=
    (stablePrimary A).primary_logs l h.2
  have hnot : ¬ (stablePresentation X C word Y κ d).Early ((stableLeadNode A).val + 1)
      (stableRatioIndex l) := by
    show ¬ flagFirstIndex (stableExponent A (stableRatioIndex l)) < (stableLeadNode A).val + 1
    have := leadChild_not_early_ratio_used A h
    omega
  unfold FlagPresentation.pointAt
  simp only [hnot, ite_false]
  unfold FlagPresentation.argument
  change flagShiftFrom E 0 (stableExponent A (stableRatioIndex l)) x *
    stableFactor Y (stableRatioIndex l) (complexOrdinaryPart x) = _
  rw [leadChild_exp_ratio_used A l h, leadChild_factor_ratio_used Y _ l h, leadChild_flagShift_zero,
    leadChild_scale_dep x hi, leadChild_scale_dep x hl]
  simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  rw [← Complex.exp_add, ← Complex.exp_sub]
  congr 1
  ring

private theorem leadChild_ratio_term (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (κ d : ℕ)
    (x : ComplexSpace (n + k)) (l : Fin m) :
    (stableRatioCoeff A l : ℂ) *
        ((stablePresentation X C word Y κ d).pointAt ((stableLeadNode A).val + 1) x).1
          (stableRatioIndex l) =
      ((stablePrimary A).coefficient l : ℂ) * flagScales E x l /
          ((stableLeadCoeff A : ℂ) * flagScales E x (stableLeadNode A)) -
        (if l = stableLeadNode A then 1 else 0) := by
  have hZi : flagScales E x (stableLeadNode A) ≠ 0 := by
    have hi : stableLeadNode A ∉ Set.range F.freeNode :=
      (stablePrimary A).primary_logs (stableLeadNode A) (stableLeadCoeff_pos A).ne'
    rw [leadChild_scale_dep x hi]
    exact Complex.exp_ne_zero _
  have hA : (stableLeadCoeff A : ℂ) ≠ 0 := by exact_mod_cast (stableLeadCoeff_pos A).ne'
  by_cases hli : l = stableLeadNode A
  · have hc : ((stablePrimary A).coefficient (stableLeadNode A) : ℂ) ≠ 0 := by
      exact_mod_cast (stableLeadCoeff_pos A).ne'
    have hr : stableRatioCoeff A l = 0 := by
      unfold stableRatioCoeff; simp [hli]
    rw [hr, hli, if_pos rfl]
    unfold stableLeadCoeff
    rw [div_self (mul_ne_zero hc hZi)]
    simp
  · by_cases hc : (stablePrimary A).coefficient l = 0
    · have hr : stableRatioCoeff A l = 0 := by
        unfold stableRatioCoeff; simp [hli, hc]
      rw [hr, if_neg hli]
      simp [hc]
    · have hused : StableRatioUsed A l := ⟨hli, hc⟩
      rw [leadChild_pointAt_ratio X C word Y κ d x hused, if_neg hli]
      have hr : (stableRatioCoeff A l : ℂ) =
          ((stablePrimary A).coefficient l : ℂ) / (stableLeadCoeff A : ℂ) := by
        unfold stableRatioCoeff; simp [hli]
      rw [hr]
      field_simp
      simp

private theorem leadChild_theta_mul (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (κ d : ℕ)
    (x : ComplexSpace (n + k)) :
    ((stableLeadCoeff A : ℂ) * flagScales E x (stableLeadNode A)) *
        (1 + stableTheta Y ((stablePresentation X C word Y κ d).pointAt ((stableLeadNode A).val + 1) x)) =
      ∑ l : Fin m, ((stablePrimary A).coefficient l : ℂ) * flagScales E x l +
        Y.clock.value (complexOrdinaryPart x) := by
  have hZi : flagScales E x (stableLeadNode A) ≠ 0 := by
    have hi : stableLeadNode A ∉ Set.range F.freeNode :=
      (stablePrimary A).primary_logs (stableLeadNode A) (stableLeadCoeff_pos A).ne'
    rw [leadChild_scale_dep x hi]
    exact Complex.exp_ne_zero _
  have hA : (stableLeadCoeff A : ℂ) ≠ 0 := by exact_mod_cast (stableLeadCoeff_pos A).ne'
  set P := (stablePresentation X C word Y κ d).pointAt ((stableLeadNode A).val + 1) x with hP
  have hθ : stableTheta Y P = ∑ l : Fin m, (stableRatioCoeff A l : ℂ) * P.1 (stableRatioIndex l) +
      Y.clock.value (complexOrdinaryPart x) * P.1 (2 : Fin (m + 3)) := rfl
  rw [hθ, Finset.sum_congr rfl (fun l _ => leadChild_ratio_term X C word Y κ d x l),
    leadChild_pointAt_two X C word Y κ d x]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  field_simp
  ring

private theorem leadChild_ratioCoeff_unused {A : PrimitiveFlagMap (.stable S C) D} {l : Fin m}
    (hl : ¬ StableRatioUsed A l) : (stableRatioCoeff A l : ℂ) = 0 := by
  unfold stableRatioCoeff
  by_cases hli : l = stableLeadNode A
  · simp [hli]
  · have hc : (stablePrimary A).coefficient l = 0 := by
      by_contra hc
      exact hl ⟨hli, hc⟩
    simp [hli, hc]

private theorem leadChild_value_inv (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (κ d : ℕ)
    (z : Fin (m + 3) → ℂ) (w : ComplexSpace n) (l : Fin m) (hl : ¬ StableRatioUsed A l) (c : ℂ) :
    stableValue X C word Y κ d (z + Pi.single (stableRatioIndex l) c, w) =
      stableValue X C word Y κ d (z, w) := by
  have hne0 : (0 : Fin (m + 3)) ≠ stableRatioIndex l := by
    intro h; have := congrArg Fin.val h; simp [stableRatioIndex] at this
  have hne1 : (1 : Fin (m + 3)) ≠ stableRatioIndex l := by
    intro h; have := congrArg Fin.val h; simp [stableRatioIndex] at this
  have hne2 : (2 : Fin (m + 3)) ≠ stableRatioIndex l := by
    intro h
    have := congrArg Fin.val h
    simp [stableRatioIndex, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)] at this <;> omega
  have hθ : stableTheta Y (z + Pi.single (stableRatioIndex l) c, w) = stableTheta Y (z, w) := by
    unfold stableTheta
    congr 1
    · refine Finset.sum_congr rfl fun l' _ => ?_
      by_cases hll : l' = l
      · subst hll
        rw [leadChild_ratioCoeff_unused hl]
        simp
      · have hidx : stableRatioIndex l' ≠ stableRatioIndex l := by
          intro h; apply hll
          have := congrArg Fin.val h
          exact Fin.ext (by simpa [stableRatioIndex] using this)
        simp [Pi.add_apply, Pi.single_apply, hidx]
    · simp [Pi.add_apply, Pi.single_apply, hne2.symm]
  unfold stableValue
  rw [hθ]
  simp only [Pi.add_apply, Pi.single_apply, hne0, hne1, hne2, if_false, ite_false, add_zero]

private theorem leadChild_sum_of_support (β : Fin (m + 3) → ℕ) (e : Fin (m + 3) → ℝ)
    (h : ∀ t : Fin (m + 3), t ≠ 0 → t ≠ 1 → β t = 0) :
    ∑ t, (β t : ℝ) * e t = (β 0 : ℝ) * e 0 + (β 1 : ℝ) * e 1 := by
  have h01 : (0 : Fin (m + 3)) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp at this
  rw [← Finset.sum_subset (Finset.subset_univ ({0, 1} : Finset (Fin (m + 3))))]
  · rw [Finset.sum_pair h01]
  · intro t _ ht
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    simp [h t ht.1 ht.2]

private theorem leadChild_prod_of_support (β : Fin (m + 3) → ℕ) (f : Fin (m + 3) → ℂ)
    (h : ∀ t : Fin (m + 3), t ≠ 0 → t ≠ 1 → β t = 0) :
    ∏ t, f t ^ β t = f 0 ^ β 0 * f 1 ^ β 1 := by
  have h01 : (0 : Fin (m + 3)) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp at this
  rw [← Finset.prod_subset (Finset.subset_univ ({0, 1} : Finset (Fin (m + 3))))]
  · rw [Finset.prod_pair h01]
  · intro t _ ht
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    simp [h t ht.1 ht.2]

private theorem leadChildMult_zero (κ ℓ : ℕ) : leadChildMult (m := m) κ ℓ 0 = κ - ℓ := by
  simp [leadChildMult]

private theorem leadChildMult_one (κ ℓ : ℕ) : leadChildMult (m := m) κ ℓ 1 = ℓ := by
  have h01 : (1 : Fin (m + 3)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this
  simp [leadChildMult, Pi.single_apply, h01]

private theorem leadChildMult_out (κ ℓ : ℕ) (t : Fin (m + 3)) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    leadChildMult (m := m) κ ℓ t = 0 := by
  simp [leadChildMult, Pi.single_apply, h0, h1]

private theorem leadChild_clock_eq {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E)
    (x : ComplexSpace (n + k)) :
    flagComplexClock E (A.clockExpression 0) Y.clock x =
      ∑ l : Fin m, ((stablePrimary A).coefficient l : ℂ) * flagScales E x l +
        Y.clock.value (complexOrdinaryPart x) := by
  have hprim : clockCoefficients (A.clockExpression 0) = (stablePrimary A).coefficient := by
    have h := (stable_clock_primary A).choose_spec
    conv_lhs => rw [h]
    rfl
  unfold flagComplexClock
  rw [hprim]

/-- Algebra of one charge term of the leading band. -/
private theorem leadChild_term_identity (κ ℓ d : ℕ) (hℓ : ℓ ≤ κ) (T a Z Θ p2 S0 q : ℂ)
    (hq : a * Z * (1 + Θ) = q) (hp2 : p2 = 1 / (a * Z))
    (hS0 : Complex.exp (-a * Z) * S0 = Complex.exp (-q)) :
    Complex.exp (-((a * (κ : ℂ))) * Z) *
        (T * (a * (1 + Θ)) ^ ℓ * (p2 * (1 + Θ)⁻¹) ^ d * (S0 ^ (κ - ℓ) * (S0 * Z) ^ ℓ)) =
      Complex.exp (-(κ : ℂ) * q) * (q ^ ℓ * (T * (q⁻¹) ^ d)) := by
  have hinv : p2 * (1 + Θ)⁻¹ = q⁻¹ := by
    rw [hp2, ← hq]
    simp only [one_div, mul_inv]
  have hκ1 : Complex.exp (-((a * (κ : ℂ))) * Z) = Complex.exp (-a * Z) ^ κ := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hκ2 : Complex.exp (-(κ : ℂ) * q) = Complex.exp (-q) ^ κ := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hS : S0 ^ (κ - ℓ) * (S0 * Z) ^ ℓ = S0 ^ κ * Z ^ ℓ := by
    rw [mul_pow, show S0 ^ (κ - ℓ) * (S0 ^ ℓ * Z ^ ℓ) = S0 ^ (κ - ℓ) * S0 ^ ℓ * Z ^ ℓ by ring,
      ← pow_add, Nat.sub_add_cancel hℓ]
  have hmulpow : (a * Z * (1 + Θ)) ^ ℓ = Z ^ ℓ * (a * (1 + Θ)) ^ ℓ := by
    rw [show a * Z * (1 + Θ) = Z * (a * (1 + Θ)) by ring, mul_pow]
  rw [hκ1, hS]
  calc Complex.exp (-a * Z) ^ κ * (T * (a * (1 + Θ)) ^ ℓ * (p2 * (1 + Θ)⁻¹) ^ d * (S0 ^ κ * Z ^ ℓ))
      = (Complex.exp (-a * Z) * S0) ^ κ * (T * (a * Z * (1 + Θ)) ^ ℓ * (p2 * (1 + Θ)⁻¹) ^ d) := by
        rw [mul_pow (Complex.exp (-a * Z)) S0, hmulpow]
        ring
    _ = Complex.exp (-q) ^ κ * (T * q ^ ℓ * (q⁻¹) ^ d) := by
        rw [hS0, hq, hinv]
    _ = Complex.exp (-(κ : ℂ) * q) * (q ^ ℓ * (T * (q⁻¹) ^ d)) := by
        rw [hκ2]
        ring

private theorem leadChild_support (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (κ d : ℕ)
    (hlt : (stableLeadNode A).val + 1 ≤ m) {p : (Fin (m + 3) → ℂ) × ComplexSpace n}
    (hp : p ∈ stableRoom (B := B) Y) (β : Fin (m + 3) → ℕ)
    (hM : (stablePresentation X C word Y κ d).Matches ((stableLeadNode A).val + 1) hlt
      (stableLeadPrefix A κ) β)
    (hβ : ∀ ℓ ∈ Finset.range (κ + 1), leadChildMult κ ℓ ≠ β) :
    smallTaylorCoeff (stableValue X C word Y κ d) p β = 0 := by
  have hana : AnalyticOnNhd ℂ (stableValue X C word Y κ d) (stableRoom (B := B) Y) :=
    analyticOnNhd_stableValue X C word Y κ d
  by_cases hU : ∃ u : Fin m, ¬ StableRatioUsed A u ∧ 0 < β (stableRatioIndex u)
  · obtain ⟨u, hu, hpos⟩ := hU
    rw [smallTaylorCoeff_eq_multiTaylorCoefficient (isOpen_stableRoom (B := B) Y) hana hp]
    refine leadChild_mTC_eq_zero_of_invariant (stableRatioIndex u)
      (fun Ys => stableValue X C word Y κ d (p.1 + Ys, p.2)) ?_ hpos
    intro Ys c
    rw [← add_assoc]
    exact leadChild_value_inv X C word Y κ d (p.1 + Ys) p.2 u hu c
  · push_neg at hU
    have hU' : ∀ u : Fin m, ¬ StableRatioUsed A u → β (stableRatioIndex u) = 0 := fun u hu => by
      have := hU u hu
      omega
    have hout : ∀ t : Fin (m + 3), t ≠ 0 → t ≠ 1 → β t = 0 := by
      intro t h0 h1
      by_cases ht2 : t = 2
      · subst ht2
        apply hM.1
        intro hE
        have h2 := leadChild_not_early_two A (stableLeadNode A).isLt
        have hE' : flagFirstIndex (stableExponent A 2) < (stableLeadNode A).val + 1 := hE
        omega
      · have hv0 : t.val ≠ 0 := fun h => h0 (Fin.ext h)
        have hv1 : t.val ≠ 1 := fun h => h1 (Fin.ext h)
        have hv2 : t.val ≠ 2 := fun h => ht2 (Fin.ext h)
        have hv3 : 3 ≤ t.val := by omega
        have ht : t = stableRatioIndex (⟨t.val - 3, by omega⟩ : Fin m) :=
          Fin.ext (by simp [stableRatioIndex]; omega)
        by_cases hus : StableRatioUsed A (⟨t.val - 3, by omega⟩ : Fin m)
        · rw [ht]
          apply hM.1
          intro hE
          have hE' : flagFirstIndex (stableExponent A (stableRatioIndex (⟨t.val - 3, by omega⟩ : Fin m)))
              < (stableLeadNode A).val + 1 := hE
          have := leadChild_not_early_ratio_used A hus
          omega
        · rw [ht]
          exact hU' _ hus
    have hnode := hM.2 ⟨(stableLeadNode A).val, Nat.lt_succ_self _⟩
    have hsum := leadChild_sum_of_support β
      (fun t => stableExponent A t ⟨(stableLeadNode A).val, lt_of_lt_of_le (Nat.lt_succ_self _) hlt⟩) hout
    change ∑ t, (β t : ℝ) * stableExponent A t ⟨(stableLeadNode A).val, lt_of_lt_of_le (Nat.lt_succ_self _) hlt⟩ =
      stableLeadPrefix A κ ⟨(stableLeadNode A).val, Nat.lt_succ_self _⟩ at hnode
    rw [hsum, leadChild_exp_zero, leadChild_exp_one] at hnode
    unfold stableLeadPrefix at hnode
    simp only [if_true, Pi.sub_apply, F.triangular (stableLeadNode A) (stableLeadNode A) le_rfl,
      sub_zero] at hnode
    have hA : (stableLeadCoeff A : ℝ) ≠ 0 := (stableLeadCoeff_pos A).ne'
    have h2 : ((β 0 : ℝ) + β 1 - κ) * stableLeadCoeff A = 0 := by
      have hc : (stablePrimary A).coefficient (stableLeadNode A) = stableLeadCoeff A := rfl
      rw [hc] at hnode
      linear_combination hnode
    have h3 : (β 0 : ℝ) + β 1 = κ := by
      have := (mul_eq_zero.mp h2).resolve_right hA
      linarith
    have hsumℕ : β 0 + β 1 = κ := by exact_mod_cast h3
    have hβeq : β = leadChildMult κ (β 1) := by
      funext t
      by_cases h0 : t = 0
      · subst h0
        rw [leadChildMult_zero]
        omega
      · by_cases h1 : t = 1
        · subst h1
          rw [leadChildMult_one]
        · rw [leadChildMult_out κ _ t h0 h1]
          exact hout t h0 h1
    exact absurd hβeq.symm (hβ (β 1) (Finset.mem_range.mpr (by omega)))

private theorem leadChild_extract_eq (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (κ d : ℕ)
    (hlt : (stableLeadNode A).val + 1 ≤ m) (x : ComplexSpace (n + k))
    (hx : x ∈ (stablePresentation X C word Y κ d).extractDomain ((stableLeadNode A).val + 1)) :
    (stablePresentation X C word Y κ d).extract ((stableLeadNode A).val + 1) hlt
        (stableLeadPrefix A κ) x =
      ∑ ℓ ∈ Finset.range (κ + 1),
        smallTaylorCoeff (stableValue X C word Y κ d)
            ((stablePresentation X C word Y κ d).pointAt ((stableLeadNode A).val + 1) x)
            (leadChildMult κ ℓ) *
          ∏ t, (stablePresentation X C word Y κ d).shifted ((stableLeadNode A).val + 1) t x ^
            leadChildMult κ ℓ t := by
  classical
  have hp : (stablePresentation X C word Y κ d).pointAt ((stableLeadNode A).val + 1) x ∈
      stableRoom (B := B) Y := hx.2
  rw [FlagPresentation.extract]
  refine (finsum_eq_sum_of_support_subset _ (s := (Finset.range (κ + 1)).image (leadChildMult κ)) ?_).trans ?_
  · intro β hβ
    have hβne := Function.mem_support.mp hβ
    rw [Finset.mem_coe, Finset.mem_image]
    by_contra hcon
    push_neg at hcon
    apply hβne
    by_cases hM : (stablePresentation X C word Y κ d).Matches ((stableLeadNode A).val + 1) hlt
        (stableLeadPrefix A κ) β
    · have hzero : smallTaylorCoeff (stablePresentation X C word Y κ d).value
          ((stablePresentation X C word Y κ d).pointAt ((stableLeadNode A).val + 1) x) β = 0 :=
        leadChild_support X C word Y κ d hlt hp β hM hcon
      rw [if_pos hM, hzero, zero_mul]
    · rw [if_neg hM]
  · rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro ℓ hℓ
      have hℓκ : ℓ ≤ κ := by
        simp only [Finset.mem_range] at hℓ
        omega
      rw [if_pos (leadChild_matches_family X C word Y κ d ℓ hℓκ hlt)]
      rfl
    · intro ℓ _ ℓ' _ h
      have h1 := congrFun h 1
      rw [leadChildMult_one, leadChildMult_one] at h1
      exact h1

/- Proof sketch. Write `i := stableLeadNode A`, `q := flagComplexClock E (A.clockExpression 0) Y.clock x`, `P :=
stablePresentation X C word Y κ d`. Early arguments at band `i + 1` are those of first index `i`: `ζ` (index 0,
exponent `c`, `c_l = 0` for `l < i`, `c_i = A₀`), `Z_i ζ` (index 1, exponent `c - F_i`, `F_i` vanishes at nodes `≤ i`),
and the unused ratio slots (exponent `c`); `h₀` and the used ratios have first index `> i` (`F_i`, `F_i - F_l` with
`l > i` vanish at nodes `≤ i`; `stableInverseIndex A > i`). All clock nodes are dependent
(`PrimaryCombination.primary_logs`). Matching multi-indices at prefix `stableLeadPrefix A κ` are those with
`β₀ + β₁ + ∑_unused β_u = κ`; `stableValue κ d` does not depend on unused slots and is, in `(y₀, y₁)`, the homogeneous
polynomial `∑_ℓ c(κ,ℓ,d)(w) y₀^{κ-ℓ} (A₀ y₁ (1+Θ))^ℓ (y₂ (1+Θ)⁻¹)^d` (`Θ` reads only ratio slots and `y₂`), so its
small Taylor coefficient at `(κ-ℓ, ℓ, 0…)` is `c(κ,ℓ,d)(w) A₀^ℓ (1+Θ)^ℓ (y₂/(1+Θ))^d` and vanishes for the other
matching indices (`smallTaylorCoeff` of a polynomial: `multiTaylorCoefficient_eval`-type computation, or direct
`iteratedFDeriv` of monomials). With `FlagPresentation.extract_eq_sum` and the shifted powers:
`exp (-A₀ Z_i) shifted(ζ) = argument ζ = exp (-q)` (exponent `c` vanishes before `i`: `flagShiftFrom E 0 = flagShiftFrom E i`,
then split off node `i`), `exp (-A₀ Z_i) shifted(Z_i ζ) = Z_i exp (-q)` (`Z_i = exp (F_i · Z + B_i)`, `flagScaleVector`
fixed point at a dependent node), and the late arguments at their actual values give `A₀ Z_i (1 + Θ) = q` and
`y₂ = 1/(A₀ Z_i)` (`stableArgument_two_eq`), hence `(y₂ (1+Θ)⁻¹) = q⁻¹`. Collect. -/
/-- At the leading band the extracted exponential of a charge child times its extraction is the charge-`κ`,
inverse-degree-`d` part of the derived charge description at the actual clock. Source: `07-regular.tex:449–476`. -/
theorem stable_lead_child_identity (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (κ d : ℕ)
    (hlt : (stableLeadNode A).val + 1 ≤ m) {x : ComplexSpace (n + k)}
    (hx : x ∈ (stablePresentation X C word Y κ d).extractDomain ((stableLeadNode A).val + 1)) :
    Complex.exp (-((stableLeadCoeff A * κ : ℝ) : ℂ) * flagScales E x (stableLeadNode A)) *
        (stablePresentation X C word Y κ d).extract ((stableLeadNode A).val + 1) hlt (stableLeadPrefix A κ) x =
      Complex.exp (-(κ : ℂ) * flagComplexClock E (A.clockExpression 0) Y.clock x) *
        ∑ ℓ ∈ Finset.range (κ + 1), flagComplexClock E (A.clockExpression 0) Y.clock x ^ ℓ *
          (stableTripleJetCoefficient C word X.coefficient κ ℓ d (stableBoundedPointAt Y (complexOrdinaryPart x)) *
            (flagComplexClock E (A.clockExpression 0) Y.clock x)⁻¹ ^ d) := by
  have hp : (stablePresentation X C word Y κ d).pointAt ((stableLeadNode A).val + 1) x ∈
      stableRoom (B := B) Y := hx.2
  have hE0 : (stablePresentation X C word Y κ d).Early ((stableLeadNode A).val + 1) (0 : Fin (m + 3)) := by
    show flagFirstIndex (stableExponent A 0) < (stableLeadNode A).val + 1
    rw [leadChild_ff_zero]
    omega
  have hE1 : (stablePresentation X C word Y κ d).Early ((stableLeadNode A).val + 1) (1 : Fin (m + 3)) := by
    show flagFirstIndex (stableExponent A 1) < (stableLeadNode A).val + 1
    rw [leadChild_ff_one]
    omega
  have hp0 : ((stablePresentation X C word Y κ d).pointAt ((stableLeadNode A).val + 1) x).1
      (0 : Fin (m + 3)) = 0 := by
    unfold FlagPresentation.pointAt
    simp [hE0]
  have hp1 : ((stablePresentation X C word Y κ d).pointAt ((stableLeadNode A).val + 1) x).1
      (1 : Fin (m + 3)) = 0 := by
    unfold FlagPresentation.pointAt
    simp [hE1]
  rw [leadChild_extract_eq X C word Y κ d hlt x hx, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hℓκ : ℓ ≤ κ := by
    simp only [Finset.mem_range] at hℓ
    omega
  rw [leadChild_taylor_family X C word Y κ d ℓ hℓκ hp hp0 hp1]
  have hprod : ∏ t, (stablePresentation X C word Y κ d).shifted ((stableLeadNode A).val + 1) t x ^
      leadChildMult κ ℓ t = (stablePresentation X C word Y κ d).shifted ((stableLeadNode A).val + 1) (0 : Fin (m + 3)) x ^
        (κ - ℓ) * (stablePresentation X C word Y κ d).shifted ((stableLeadNode A).val + 1) (1 : Fin (m + 3)) x ^ ℓ := by
    have h := leadChild_prod_of_support (leadChildMult κ ℓ)
      (fun t => (stablePresentation X C word Y κ d).shifted ((stableLeadNode A).val + 1) t x)
      (fun t h0 h1 => leadChildMult_out κ ℓ t h0 h1)
    rw [leadChildMult_zero, leadChildMult_one] at h
    exact h
  rw [hprod]
  have hS1 : (stablePresentation X C word Y κ d).shifted ((stableLeadNode A).val + 1) (1 : Fin (m + 3)) x =
      (stablePresentation X C word Y κ d).shifted ((stableLeadNode A).val + 1) (0 : Fin (m + 3)) x *
        flagScales E x (stableLeadNode A) :=
    leadChild_shift_one Y x
  have hS0 : Complex.exp (-(stableLeadCoeff A : ℂ) * flagScales E x (stableLeadNode A)) *
      (stablePresentation X C word Y κ d).shifted ((stableLeadNode A).val + 1) (0 : Fin (m + 3)) x =
      Complex.exp (-(∑ l : Fin m, ((stablePrimary A).coefficient l : ℂ) * flagScales E x l +
        Y.clock.value (complexOrdinaryPart x))) :=
    leadChild_shift_zero_clock Y x
  have hp2 := leadChild_pointAt_two X C word Y κ d x
  have hq := leadChild_theta_mul X C word Y κ d x
  have hcast : ((stableLeadCoeff A * κ : ℝ) : ℂ) = (stableLeadCoeff A : ℂ) * (κ : ℂ) := by
    push_cast
    ring
  rw [leadChild_clock_eq Y x, hS1, hcast]
  exact leadChild_term_identity κ ℓ d hℓκ _ _ _ _ _ _ _ hq hp2 hS0

end Hilbert16.OneRateLayers
