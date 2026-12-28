import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastInverseSlopeNormal
import Hilbert16.MixedLayers.FastRecipe
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-! ## Coefficient and derivative algebra -/

/-- The coefficient of a finite fast polynomial at a multi-index below its degree cutoff. -/
private theorem coeff_finiteFastPolynomial {n N : ℕ} (c : (Fin n → ℕ) → ℂ) {m : Fin n →₀ ℕ}
    (hm : ∑ i, m i ≤ N) :
    (finiteFastPolynomial N c).coeff m = c (fun i => m i) := by
  classical
  let S : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  let e (μ : Fin n → Fin (N + 1)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)
  change (∑ μ ∈ S, MvPolynomial.monomial (e μ) (c (fun i => (μ i).val))).coeff m = _
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  have hcoord (i : Fin n) : m i ≤ N := by
    calc
      m i ≤ ∑ j : Fin n, m j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
      _ ≤ N := hm
  let μm : Fin n → Fin (N + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hcoord i)⟩
  have hmem : μm ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [μm] using hm
  have hexp : e μm = m := by
    ext i
    simp [e, μm, Finsupp.equivFunOnFinite]
  have huniq {μ : Fin n → Fin (N + 1)} (he : e μ = m) : μ = μm := by
    funext i
    apply Fin.ext
    have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
    simpa [e, Finsupp.equivFunOnFinite, μm] using hi
  rw [Finset.sum_eq_single μm]
  · simp [hexp, μm]
  · intro μ hμ hne
    have hnot : e μ ≠ m := fun he => hne (huniq he)
    simp [hnot]
  · intro hnot
    exact (hnot hmem).elim

/-- The symmetric difference of a multi-index with itself is even, termwise. -/
private theorem finsupp_symm_diff_apply {n : ℕ} (μ : Fin n → ℕ) (i : Fin n) :
    ((Finsupp.equivFunOnFinite.symm μ) i : ℕ) = μ i := by
  have h := Equiv.apply_symm_apply Finsupp.equivFunOnFinite μ
  have h' := congrFun h i
  simpa [Finsupp.equivFunOnFinite] using h'

/-- The product of two coefficient arrays at an index is the finite convolution over the
antidiagonal of the index. -/
private theorem mixedCoefficientProduct_eq_sum {n : ℕ} (a b : (Fin n → ℕ) → ℂ)
    (μ : Fin n → ℕ) :
    mixedCoefficientProduct a b μ =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
        a (fun i => q.1 i) * b (fun i => q.2 i) := by
  classical
  set μf : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ with hμf
  have hμi (i : Fin n) : μf i = μ i := finsupp_symm_diff_apply μ i
  have hdeg : (∑ i, μf i) = additiveFastDegree μ := by
    simp [hμi, additiveFastDegree]
  rw [mixedCoefficientProduct, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl ?_
  intro q hq
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have hq1 : ∑ i, q.1 i ≤ additiveFastDegree μ := by
    have hle : ∑ i, q.1 i ≤ ∑ i, μf i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : q.1 i + q.2 i = μf i := by
        rw [← Finsupp.add_apply, hq]
      omega
    simpa [hdeg] using hle
  have hq2 : ∑ i, q.2 i ≤ additiveFastDegree μ := by
    have hle : ∑ i, q.2 i ≤ ∑ i, μf i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : q.1 i + q.2 i = μf i := by
        rw [← Finsupp.add_apply, hq]
      omega
    simpa [hdeg] using hle
  rw [coeff_finiteFastPolynomial a hq1, coeff_finiteFastPolynomial b hq2]

/-- Iterated derivatives of an analytic function are analytic. -/
private theorem analyticAt_iteratedDeriv {f : ℂ → ℂ} {x : ℂ} (h : AnalyticAt ℂ f x) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) x := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using h
  | succ n ih =>
      rw [iteratedDeriv_succ]
      exact AnalyticAt.deriv ih

/-- Iterated derivatives at a point only depend on the germ. -/
private theorem iteratedDeriv_congr_of_eventuallyEq {f g : ℂ → ℂ} {x : ℂ}
    (h : f =ᶠ[𝓝 x] g) (n : ℕ) : iteratedDeriv n f x = iteratedDeriv n g x := by
  induction n generalizing x with
  | zero => simpa [iteratedDeriv_zero] using h.eq_of_nhds
  | succ n ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have h2 : ∀ᶠ z in 𝓝 x, f =ᶠ[𝓝 z] g := eventually_eventually_nhds.mpr h
      exact EventuallyEq.deriv_eq (h2.mono fun z hz => ih hz)

/-- Finitely many analytic functions stay analytic on a common neighbourhood. -/
private theorem eventually_analyticAt_finset {ι : Type} (s : Finset ι) (A : ι → ℂ → ℂ) {x : ℂ}
    (h : ∀ i ∈ s, AnalyticAt ℂ (A i) x) :
    ∀ᶠ z in 𝓝 x, ∀ i ∈ s, AnalyticAt ℂ (A i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      filter_upwards [(h a (Finset.mem_insert_self a s)).eventually_analyticAt,
        ih (fun i hi => h i (Finset.mem_insert_of_mem hi))] with z hz1 hz2 i hi
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · exact hz1
      · exact hz2 i hi'

/-- Iterated derivatives commute with finite sums of analytic functions. -/
private theorem iteratedDeriv_finset_sum {ι : Type} (s : Finset ι) (A : ι → ℂ → ℂ) (x : ℂ)
    (p : ℕ) (hA : ∀ i ∈ s, AnalyticAt ℂ (A i) x) :
    iteratedDeriv p (fun z => ∑ i ∈ s, A i z) x = ∑ i ∈ s, iteratedDeriv p (A i) x := by
  induction p generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ p ih =>
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv p (fun z => ∑ i ∈ s, A i z) =ᶠ[𝓝 x]
          fun z => ∑ i ∈ s, iteratedDeriv p (A i) z := by
        filter_upwards [eventually_analyticAt_finset s A hA] with z hz
        exact ih z hz
      have hsumfun : (fun z => ∑ i ∈ s, iteratedDeriv p (A i) z)
          = ∑ i ∈ s, (fun z => iteratedDeriv p (A i) z) := by
        funext z
        exact (Finset.sum_apply z s (fun i => iteratedDeriv p (A i))).symm
      rw [EventuallyEq.deriv_eq hev, hsumfun, deriv_sum]
      · refine Finset.sum_congr rfl fun i hi => ?_
        simpa using congrFun (iteratedDeriv_succ (n := p) (f := A i)).symm x
      · intro i hi
        exact (analyticAt_iteratedDeriv (hA i hi) p).differentiableAt

/-- Pascal's rule summed over the antidiagonal of the derivative index. -/
private theorem sum_choose_split (p : ℕ) (a b : ℕ → ℂ) :
    (∑ i ∈ Finset.range (p + 1), (p.choose i : ℂ) * (a (i + 1) * b (p - i)))
        + (∑ i ∈ Finset.range (p + 1), (p.choose i : ℂ) * (a i * b (p + 1 - i)))
      = ∑ i ∈ Finset.range (p + 2), ((p + 1).choose i : ℂ) * a i * b (p + 1 - i) := by
  have h1 : (∑ i ∈ Finset.range (p + 1), (p.choose i : ℂ) * (a (i + 1) * b (p - i)))
      = ∑ j ∈ Finset.range (p + 2),
          (if j = 0 then 0 else (p.choose (j - 1) : ℂ)) * (a j * b (p + 1 - j)) := by
    rw [Finset.sum_range_succ'
      (fun j => (if j = 0 then 0 else (p.choose (j - 1) : ℂ)) * (a j * b (p + 1 - j))) (p + 1)]
    simp
  have h2 : (∑ i ∈ Finset.range (p + 1), (p.choose i : ℂ) * (a i * b (p + 1 - i)))
      = ∑ j ∈ Finset.range (p + 2), (p.choose j : ℂ) * (a j * b (p + 1 - j)) := by
    rw [Finset.sum_range_succ (fun j => (p.choose j : ℂ) * (a j * b (p + 1 - j))) (p + 1)]
    simp
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases j with _ | j
  · simp
  · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [Nat.choose_succ_succ]
    push_cast
    ring

/-- Leibniz rule for the iterated derivatives of a product of analytic functions. -/
private theorem differentiableAt_choose_mul {F G : ℂ → ℂ} {x : ℂ} (c : ℂ)
    (hF : DifferentiableAt ℂ F x) (hG : DifferentiableAt ℂ G x) :
    DifferentiableAt ℂ (fun z => c * F z * G z) x :=
  (hF.const_mul c).mul hG

/-- Leibniz rule for the iterated derivatives of a product of analytic functions. -/
private theorem iteratedDeriv_mul_analytic {f g : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x)
    (hg : AnalyticAt ℂ g x) (p : ℕ) :
    iteratedDeriv p (fun z => f z * g z) x =
      ∑ i ∈ Finset.range (p + 1),
        (p.choose i : ℂ) * iteratedDeriv i f x * iteratedDeriv (p - i) g x := by
  classical
  induction p generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ p ih =>
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv p (fun z => f z * g z) =ᶠ[𝓝 x]
          fun z => ∑ i ∈ Finset.range (p + 1),
            (p.choose i : ℂ) * iteratedDeriv i f z * iteratedDeriv (p - i) g z := by
        filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hfz hgz
        exact ih hfz hgz
      rw [EventuallyEq.deriv_eq hev]
      have hsumfun : (fun z => ∑ i ∈ Finset.range (p + 1),
            (p.choose i : ℂ) * iteratedDeriv i f z * iteratedDeriv (p - i) g z)
          = ∑ i ∈ Finset.range (p + 1),
              (fun z => (p.choose i : ℂ) * iteratedDeriv i f z * iteratedDeriv (p - i) g z) := by
        funext z
        exact (Finset.sum_apply z (Finset.range (p + 1))
          (fun i w => (p.choose i : ℂ) * iteratedDeriv i f w *
            iteratedDeriv (p - i) g w)).symm
      rw [hsumfun, deriv_sum]
      · have hterm : ∀ i ∈ Finset.range (p + 1),
            deriv (fun z => (p.choose i : ℂ) * iteratedDeriv i f z *
              iteratedDeriv (p - i) g z) x
              = (p.choose i : ℂ) * (iteratedDeriv (i + 1) f x * iteratedDeriv (p - i) g x)
                + (p.choose i : ℂ) * (iteratedDeriv i f x * iteratedDeriv (p + 1 - i) g x) := by
          intro i hi
          have hi' : i ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          have hsub : p - i + 1 = p + 1 - i := by omega
          have hdf : DifferentiableAt ℂ (iteratedDeriv i f) x :=
            (analyticAt_iteratedDeriv hf i).differentiableAt
          have hdg : DifferentiableAt ℂ (iteratedDeriv (p - i) g) x :=
            (analyticAt_iteratedDeriv hg (p - i)).differentiableAt
          rw [show (fun z => (p.choose i : ℂ) * iteratedDeriv i f z * iteratedDeriv (p - i) g z)
              = (fun z => (p.choose i : ℂ) *
                  ((iteratedDeriv i f * iteratedDeriv (p - i) g) z)) from by
            funext z; simp only [Pi.mul_apply]; ring]
          rw [deriv_const_mul _ (hdf.mul hdg)]
          rw [deriv_mul hdf hdg]
          rw [← iteratedDeriv_succ, ← iteratedDeriv_succ, hsub]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        exact sum_choose_split p (fun n => iteratedDeriv n f x) (fun n => iteratedDeriv n g x)
      · intro i hi
        exact differentiableAt_choose_mul _ ((analyticAt_iteratedDeriv hf i).differentiableAt)
          ((analyticAt_iteratedDeriv hg (p - i)).differentiableAt)

/-- The Pascal factor turns into the factorial normalization of the Taylor coefficients. -/
private theorem choose_mul_div_factorial (p i : ℕ) (hi : i ≤ p) (A B : ℂ) :
    (p.choose i : ℂ) * A * B / (p.factorial : ℂ)
      = (A / (i.factorial : ℂ)) * (B / ((p - i).factorial : ℂ)) := by
  have hfac : (p.choose i : ℂ) * (i.factorial : ℂ) * ((p - i).factorial : ℂ)
      = (p.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hc0 : (p.choose i : ℂ) ≠ 0 := by
    have hpos : p.choose i ≠ 0 := (Nat.choose_pos hi).ne'
    exact_mod_cast hpos
  have hgoal : (A / (i.factorial : ℂ)) * (B / ((p - i).factorial : ℂ))
      = A * B / ((i.factorial : ℂ) * ((p - i).factorial : ℂ)) := by
    rw [div_mul_div_comm]
  rw [hgoal,
    show (p.choose i : ℂ) * A * B = (p.choose i : ℂ) * (A * B) from by ring,
    show (p.factorial : ℂ) = (p.choose i : ℂ) * ((i.factorial : ℂ) * ((p - i).factorial : ℂ))
      from by rw [← hfac]; ring]
  exact mul_div_mul_left _ _ hc0

/-- Normalized Leibniz rule: the `p`-th inverse-slope Taylor coefficient of a product is the
convolution of the Taylor coefficients of the factors. -/
private theorem coeff_iteratedDeriv_mul {f g : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x)
    (hg : AnalyticAt ℂ g x) (p : ℕ) :
    iteratedDeriv p (fun z => f z * g z) x / (p.factorial : ℂ)
      = ∑ i ∈ Finset.range (p + 1),
          (iteratedDeriv i f x / (i.factorial : ℂ)) *
            (iteratedDeriv (p - i) g x / ((p - i).factorial : ℂ)) := by
  rw [iteratedDeriv_mul_analytic hf hg p, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact choose_mul_div_factorial p i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) _ _

/-! ## Summability of convolutions -/

/-- A finite sum of summable families is summable. -/
private theorem summable_finset_sum {ι β M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → β → M} (h : ∀ i ∈ s, Summable (f i)) :
    Summable (fun b => ∑ i ∈ s, f i b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (summable_zero : Summable (fun _ : β => (0 : M)))
  | insert a s ha ih =>
      have h1 : Summable (f a) := h a (Finset.mem_insert_self a s)
      have h2 : Summable (fun b => ∑ i ∈ s, f i b) :=
        ih fun i hi => h i (Finset.mem_insert_of_mem hi)
      have h3 : Summable (fun b => f a b + ∑ i ∈ s, f i b) := by
        simpa only [Pi.add_apply] using h1.add h2
      simpa only [Finset.sum_insert ha] using h3

/-- A finite sum over a set contained in a subtype is bounded by the sum over the subtype. -/
private theorem finset_sum_le_subtype_tsum {β : Type*} {F : β → ℝ} (hF : Summable F)
    (hFnn : ∀ p, 0 ≤ F p) {s : Set β} (t : Finset β) (ht : ∀ p ∈ t, p ∈ s) :
    ∑ p ∈ t, F p ≤ ∑' p : s, F p := by
  classical
  let e : {x // x ∈ t} → s := fun p => ⟨p.1, ht p.1 p.2⟩
  have hinj : Function.Injective e := by
    intro p q hpq
    have hval : (p.1 : β) = q.1 := congrArg (fun z : s => (z : β)) hpq
    exact Subtype.ext hval
  let u : Finset s := t.attach.map ⟨e, hinj⟩
  have h1 : ∑ p ∈ u, F p = ∑ p ∈ t, F p := by
    rw [Finset.sum_map, ← Finset.sum_attach t F]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
  have h2 : ∑ p ∈ u, F p ≤ ∑' p : s, F p :=
    Summable.sum_le_tsum u (fun p _ => hFnn p) (hF.subtype s)
  linarith

/-- The convolution of two nonnegative summable families over a finite product of copies of `ℕ`
is summable against the additive degree. -/
private theorem summable_convolution {n : ℕ} {a b : (Fin n → ℕ) → ℝ}
    (ha : ∀ ν, 0 ≤ a ν) (hb : ∀ ν, 0 ≤ b ν) (hsa : Summable a) (hsb : Summable b) :
    Summable (fun μ : Fin n → ℕ =>
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
        a (fun i => q.1 i) * b (fun i => q.2 i)) := by
  classical
  let F : (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun q => a q.1 * b q.2
  have hF : Summable F := hsa.mul_of_nonneg hsb ha hb
  have hFnn : ∀ q, 0 ≤ F q := fun q => mul_nonneg (ha q.1) (hb q.2)
  have hfiber : Summable (fun μ : Fin n → ℕ =>
      ∑' q : (fun q : (Fin n → ℕ) × (Fin n → ℕ) => q.1 + q.2) ⁻¹' {μ}, F q.val) :=
    hF.hasSum.tsum_fiberwise (fun q : (Fin n → ℕ) × (Fin n → ℕ) => q.1 + q.2) |>.summable
  let e : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → (Fin n → ℕ) × (Fin n → ℕ) :=
    fun q => (fun i => q.1 i, fun i => q.2 i)
  have heinj : Function.Injective e := by
    intro q r hqr
    exact Prod.ext (Finsupp.ext fun i => congrFun (congrArg Prod.fst hqr) i)
      (Finsupp.ext fun i => congrFun (congrArg Prod.snd hqr) i)
  have hnonneg : ∀ μ, 0 ≤ ∑ q ∈ Finset.HasAntidiagonal.antidiagonal
      (Finsupp.equivFunOnFinite.symm μ), F (e q) := by
    intro μ
    exact Finset.sum_nonneg fun q _ => hFnn _
  have hle : ∀ μ, (∑ q ∈ Finset.HasAntidiagonal.antidiagonal
      (Finsupp.equivFunOnFinite.symm μ), F (e q))
      ≤ ∑' q : (fun q : (Fin n → ℕ) × (Fin n → ℕ) => q.1 + q.2) ⁻¹' {μ}, F q.val := by
    intro μ
    have hmem : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
        e q ∈ (fun q : (Fin n → ℕ) × (Fin n → ℕ) => q.1 + q.2) ⁻¹' {μ} := by
      intro q hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      simp only [Set.mem_preimage, Set.mem_singleton_iff, e]
      funext i
      have hi : q.1 i + q.2 i = (Finsupp.equivFunOnFinite.symm μ) i := by
        rw [← Finsupp.add_apply, hq]
      rw [Pi.add_apply, hi, finsupp_symm_diff_apply]
    have himg : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal
          (Finsupp.equivFunOnFinite.symm μ)).image e, F p
        = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm μ), F (e q) := by
      rw [Finset.sum_image]
      intro x _ y _ hxy
      exact heinj hxy
    rw [← himg]
    exact finset_sum_le_subtype_tsum hF hFnn _ (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact hmem q hq)
  exact Summable.of_nonneg_of_le hnonneg hle hfiber

/-- The inverse-slope extension of a family member agrees with its germ on a full neighbourhood
of zero, including at zero itself. -/
private theorem fastInfinityExtension_eventuallyEq_germ {S : MixedSpec} {rv reta : ℝ}
    {φ : ℂ → FastEndpointOrdinaryPoint S → ℂ} {ψ : ℂ × FastEndpointOrdinaryPoint S → ℂ}
    {rho : ℝ} (hpos : 0 < rho)
    (han : AnalyticOnNhd ℂ ψ (Metric.ball (0 : ℂ) rho ×ˢ fastEndpointOrdinaryRoom S rv reta))
    (heq : ∀ h y, h ∈ Metric.ball (0 : ℂ) rho → h ≠ 0 →
      y ∈ fastEndpointOrdinaryRoom S rv reta → ψ (h, y) = φ h⁻¹ y)
    {y : FastEndpointOrdinaryPoint S} (hy : y ∈ fastEndpointOrdinaryRoom S rv reta) :
    fastInfinityExtension (fun c => φ c y) =ᶠ[𝓝 (0 : ℂ)] fun c => ψ (c, y) := by
  have hcont : Tendsto (fun z : ℂ => ψ (z, y)) (𝓝[≠] (0 : ℂ)) (𝓝 (ψ (0, y))) := by
    have han0 : AnalyticAt ℂ ψ ((0 : ℂ), y) := han (0, y) ⟨Metric.mem_ball_self hpos, hy⟩
    have hcomp : AnalyticAt ℂ (fun z : ℂ => ψ (z, y)) 0 := by
      have h := han0.comp (g := ψ) (f := fun z : ℂ => (z, y))
        (analyticAt_id.prod analyticAt_const)
      simpa only [Function.comp_def] using h
    exact hcomp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpunct : (fun z : ℂ => φ z⁻¹ y) =ᶠ[𝓝[≠] (0 : ℂ)] fun z => ψ (z, y) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hpos)] with z hz hzball
    exact (heq z y hzball (by simpa using hz) hy).symm
  have hmain : Tendsto (fun z : ℂ => φ z⁻¹ y) (𝓝[≠] (0 : ℂ)) (𝓝 (ψ (0, y))) :=
    hcont.congr' hpunct.symm
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hpos] with c hc
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [fastInfinityExtension, if_pos rfl]
    exact hmain.limUnder_eq
  · rw [fastInfinityExtension, if_neg hc0]
    exact (heq c y hc hc0 hy).symm

/-! ## Preservation under the fast coefficient product

`mixedCoefficientProduct a b μ` is the coefficient of the product of the two finite fast polynomials
at `μ`, hence the finite convolution `∑_{ν + ν' = μ} a ν * b ν'`. The germ at a fixed index is the
corresponding finite sum of products of the factor germs, taken on the smallest of finitely many
disks. For the coefficients, the normalized Taylor coefficient of a product of two analytic
functions is the convolution of the normalized coefficients (Leibniz together with Pascal's rule),
and majorizing each factor by its own bound gives the convolution of the majorants over the
antidiagonal of the derivative order. That family is summable against the fast radius because
`additiveFastDegree` is additive on the index sum and the convolution of two nonnegative summable
families over `Fin n → ℕ` is summable (Cauchy product, grouped by the addition map).
-/

/-- Inverse-slope normality is preserved by the fast-coefficient product.
Source: `08-mixed.tex:1094–1118,1130–1135`. -/
theorem InverseSlopeNormal.coefficientProduct {S : MixedSpec} {rE rv reta : ℝ} (hE : 0 ≤ rE)
    {f g : MixedFastIndex S → ℂ → FastEndpointOrdinaryPoint S → ℂ}
    (hf : InverseSlopeNormal S additiveFastDegree rE rv reta f)
    (hg : InverseSlopeNormal S additiveFastDegree rE rv reta g) :
    InverseSlopeNormal S additiveFastDegree rE rv reta
      (fun μ c y => mixedCoefficientProduct (fun ν => f ν c y) (fun ν => g ν c y) μ) := by
  classical
  choose rhoF hrhoFpos gF hgFanal hgFeq using hf.1
  choose Bf hBfnn hBfsum hBfbound using hf.2
  choose rhoG hrhoGpos gG hgGanal hgGeq using hg.1
  choose Bg hBgnn hBgsum hBgbound using hg.2
  -- the finite index set of the convolution at each index.
  let A : MixedFastIndex S →
      Finset ((Fin (S.left.count + S.right.count) →₀ ℕ) ×
        (Fin (S.left.count + S.right.count) →₀ ℕ)) :=
    fun μ => Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm μ)
  have hAne : ∀ μ : MixedFastIndex S, (A μ).Nonempty := by
    intro μ
    refine ⟨(0, Finsupp.equivFunOnFinite.symm μ), ?_⟩
    show (0, Finsupp.equivFunOnFinite.symm μ) ∈
      Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm μ)
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    simp
  -- a common radius at each index
  let rad : MixedFastIndex S → ℝ := fun μ => (A μ).inf' (hAne μ)
    (fun q => min (rhoF (fun i => q.1 i)) (rhoG (fun i => q.2 i)))
  have hradpos : ∀ μ : MixedFastIndex S, 0 < rad μ := by
    intro μ
    show 0 < (A μ).inf' (hAne μ) (fun q => min (rhoF (fun i => q.1 i)) (rhoG (fun i => q.2 i)))
    rw [Finset.lt_inf'_iff]
    exact fun q _ => lt_min (hrhoFpos _) (hrhoGpos _)
  have hradleF : ∀ (μ : MixedFastIndex S) (q : (Fin (S.left.count + S.right.count) →₀ ℕ) ×
      (Fin (S.left.count + S.right.count) →₀ ℕ)), q ∈ A μ → rad μ ≤ rhoF (fun i => q.1 i) := by
    intro μ q hq
    exact (Finset.inf'_le _ hq).trans (min_le_left _ _)
  have hradleG : ∀ (μ : MixedFastIndex S) (q : (Fin (S.left.count + S.right.count) →₀ ℕ) ×
      (Fin (S.left.count + S.right.count) →₀ ℕ)), q ∈ A μ → rad μ ≤ rhoG (fun i => q.2 i) := by
    intro μ q hq
    exact (Finset.inf'_le _ hq).trans (min_le_right _ _)
  -- the germ of the product family at each index
  have germ : ∀ μ : MixedFastIndex S, ∃ rho : ℝ, 0 < rho ∧
      ∃ G : ℂ × FastEndpointOrdinaryPoint S → ℂ,
        AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) rho ×ˢ fastEndpointOrdinaryRoom S rv reta) ∧
        ∀ h y, h ∈ Metric.ball (0 : ℂ) rho → h ≠ 0 →
          y ∈ fastEndpointOrdinaryRoom S rv reta →
          G (h, y) = mixedCoefficientProduct (fun ν => f ν h⁻¹ y) (fun ν => g ν h⁻¹ y) μ := by
    intro μ
    refine ⟨rad μ, hradpos μ,
      (fun p => ∑ q ∈ A μ, gF (fun i => q.1 i) p * gG (fun i => q.2 i) p), ?_, ?_⟩
    · -- joint analyticity of the finite sum of products of germs
      have hsum : (fun p : ℂ × FastEndpointOrdinaryPoint S =>
            ∑ q ∈ A μ, gF (fun i => q.1 i) p * gG (fun i => q.2 i) p)
          = ∑ q ∈ A μ,
              (fun p => gF (fun i => q.1 i) p * gG (fun i => q.2 i) p) := by
        funext p
        exact (Finset.sum_apply p (A μ)
          (fun q w => gF (fun i => q.1 i) w * gG (fun i => q.2 i) w)).symm
      rw [hsum]
      refine Finset.analyticOnNhd_sum (A μ) fun q hq => ?_
      exact ((hgFanal _).mono (Set.prod_mono (Metric.ball_subset_ball (hradleF μ q hq))
          subset_rfl)).mul
        ((hgGanal _).mono (Set.prod_mono (Metric.ball_subset_ball (hradleG μ q hq)) subset_rfl))
    · -- the germ identity, read off from the two factor germs
      intro h y hh hh0 hy
      rw [mixedCoefficientProduct_eq_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [hgFeq _ h y (Metric.ball_subset_ball (hradleF μ q hq) hh) hh0 hy,
        hgGeq _ h y (Metric.ball_subset_ball (hradleG μ q hq) hh) hh0 hy]
  constructor
  · exact germ
  · intro p
    -- the convolution of the majorants
    refine ⟨fun μ => ∑ i ∈ Finset.range (p + 1),
      ∑ q ∈ A μ, Bf i (fun j => q.1 j) * Bg (p - i) (fun j => q.2 j), ?_, ?_, ?_⟩
    · -- nonnegative
      intro μ
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun q _ =>
        mul_nonneg (hBfnn i _) (hBgnn (p - i) _)
    · -- summable against the fast radius
      let Af : ℕ → MixedFastIndex S → ℝ := fun i ν => Bf i ν * rE ^ additiveFastDegree ν
      let Ag : ℕ → MixedFastIndex S → ℝ := fun i ν => Bg i ν * rE ^ additiveFastDegree ν
      have hAfnn : ∀ i ν, 0 ≤ Af i ν := fun i ν =>
        mul_nonneg (hBfnn i ν) (pow_nonneg hE _)
      have hAgnn : ∀ i ν, 0 ≤ Ag i ν := fun i ν =>
        mul_nonneg (hBgnn i ν) (pow_nonneg hE _)
      have hinner : ∀ i : ℕ, Summable (fun μ : MixedFastIndex S =>
          ∑ q ∈ A μ, Af i (fun j => q.1 j) * Ag (p - i) (fun j => q.2 j)) := fun i =>
        summable_convolution (hAfnn i) (hAgnn (p - i)) (hBfsum i) (hBgsum (p - i))
      have hdecomp : ∀ μ : MixedFastIndex S,
          (∑ i ∈ Finset.range (p + 1),
            ∑ q ∈ A μ, Bf i (fun j => q.1 j) * Bg (p - i) (fun j => q.2 j))
            * rE ^ additiveFastDegree μ
          = ∑ i ∈ Finset.range (p + 1),
              ∑ q ∈ A μ, Af i (fun j => q.1 j) * Ag (p - i) (fun j => q.2 j) := by
        intro μ
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq' : q.1 + q.2 = Finsupp.equivFunOnFinite.symm μ := by
          simpa only [A, Finset.HasAntidiagonal.mem_antidiagonal] using hq
        have hqj : ∀ j, q.1 j + q.2 j = μ j := by
          intro j
          rw [← Finsupp.add_apply, hq', finsupp_symm_diff_apply]
        have hdeg : additiveFastDegree μ
            = additiveFastDegree (fun j => q.1 j) + additiveFastDegree (fun j => q.2 j) := by
          rw [additiveFastDegree, additiveFastDegree, additiveFastDegree,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => (hqj j).symm
        show Bf i (fun j => q.1 j) * Bg (p - i) (fun j => q.2 j) * rE ^ additiveFastDegree μ
          = Af i (fun j => q.1 j) * Ag (p - i) (fun j => q.2 j)
        rw [hdeg, pow_add]
        show Bf i (fun j => q.1 j) * Bg (p - i) (fun j => q.2 j) *
            (rE ^ additiveFastDegree (fun j => q.1 j) *
              rE ^ additiveFastDegree (fun j => q.2 j))
          = Bf i (fun j => q.1 j) * rE ^ additiveFastDegree (fun j => q.1 j) *
              (Bg (p - i) (fun j => q.2 j) * rE ^ additiveFastDegree (fun j => q.2 j))
        ring
      have hsum : Summable (fun μ : MixedFastIndex S =>
          ∑ i ∈ Finset.range (p + 1),
            ∑ q ∈ A μ, Af i (fun j => q.1 j) * Ag (p - i) (fun j => q.2 j)) :=
        summable_finset_sum _ fun i _ => hinner i
      exact hsum.congr fun μ => (hdecomp μ).symm
    · -- the coefficient bound
      intro μ y hy
      -- analyticity at zero of each summand
      have hanF : ∀ q ∈ A μ, AnalyticAt ℂ (fun c : ℂ => gF (fun j => q.1 j) (c, y)) 0 := by
        intro q _
        have h := AnalyticAt.comp (g := gF (fun j => q.1 j)) (f := fun c : ℂ => (c, y))
          (hgFanal _ (0, y) ⟨Metric.mem_ball_self (hrhoFpos _), hy⟩)
          (analyticAt_id.prod analyticAt_const)
        simpa only [Function.comp_def] using h
      have hanG : ∀ q ∈ A μ, AnalyticAt ℂ (fun c : ℂ => gG (fun j => q.2 j) (c, y)) 0 := by
        intro q _
        have h := AnalyticAt.comp (g := gG (fun j => q.2 j)) (f := fun c : ℂ => (c, y))
          (hgGanal _ (0, y) ⟨Metric.mem_ball_self (hrhoGpos _), hy⟩)
          (analyticAt_id.prod analyticAt_const)
        simpa only [Function.comp_def] using h
      -- the extension of the product is the product germ on the common disk
      have hEv : fastInfinityExtension
            (fun c => mixedCoefficientProduct (fun ν => f ν c y) (fun ν => g ν c y) μ)
          =ᶠ[𝓝 (0 : ℂ)]
            fun c => ∑ q ∈ A μ, gF (fun j => q.1 j) (c, y) * gG (fun j => q.2 j) (c, y) := by
        have hpunct : (fun z : ℂ => mixedCoefficientProduct (fun ν => f ν z⁻¹ y)
              (fun ν => g ν z⁻¹ y) μ)
            =ᶠ[𝓝[≠] (0 : ℂ)]
              fun z => ∑ q ∈ A μ, gF (fun j => q.1 j) (z, y) * gG (fun j => q.2 j) (z, y) := by
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (hradpos μ))] with z hz hzball
          rw [mixedCoefficientProduct_eq_sum]
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [← hgFeq _ z y (Metric.ball_subset_ball (hradleF μ q hq) hzball)
              (by simpa using hz) hy,
            ← hgGeq _ z y (Metric.ball_subset_ball (hradleG μ q hq) hzball)
              (by simpa using hz) hy]
        have hGan : AnalyticAt ℂ
            (fun z => ∑ q ∈ A μ, gF (fun j => q.1 j) (z, y) * gG (fun j => q.2 j) (z, y)) 0 := by
          have hsum := Finset.analyticAt_sum (A μ)
            (f := fun q z => gF (fun j => q.1 j) (z, y) * gG (fun j => q.2 j) (z, y))
            (fun q hq => (hanF q hq).mul (hanG q hq))
          have hfun : (∑ q ∈ A μ,
                (fun z => gF (fun j => q.1 j) (z, y) * gG (fun j => q.2 j) (z, y)))
              = (fun z => ∑ q ∈ A μ,
                  gF (fun j => q.1 j) (z, y) * gG (fun j => q.2 j) (z, y)) := by
            funext z
            exact Finset.sum_apply z (A μ)
              (fun q w => gF (fun j => q.1 j) (w, y) * gG (fun j => q.2 j) (w, y))
          rw [hfun] at hsum
          exact hsum
        have hcont : Tendsto (fun z => ∑ q ∈ A μ, gF (fun j => q.1 j) (z, y) *
              gG (fun j => q.2 j) (z, y)) (𝓝[≠] (0 : ℂ))
            (𝓝 (∑ q ∈ A μ, gF (fun j => q.1 j) (0, y) * gG (fun j => q.2 j) (0, y))) :=
          hGan.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hmain : Tendsto (fun z : ℂ => mixedCoefficientProduct (fun ν => f ν z⁻¹ y)
              (fun ν => g ν z⁻¹ y) μ) (𝓝[≠] (0 : ℂ))
            (𝓝 (∑ q ∈ A μ, gF (fun j => q.1 j) (0, y) * gG (fun j => q.2 j) (0, y))) :=
          hcont.congr' hpunct.symm
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (hradpos μ)] with c hc
        rcases eq_or_ne c 0 with rfl | hc0
        · rw [fastInfinityExtension, if_pos rfl]
          exact hmain.limUnder_eq
        · rw [fastInfinityExtension, if_neg hc0, mixedCoefficientProduct_eq_sum]
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [← hgFeq _ c y (Metric.ball_subset_ball (hradleF μ q hq) hc) hc0 hy,
            ← hgGeq _ c y (Metric.ball_subset_ball (hradleG μ q hq) hc) hc0 hy]
      -- the coefficient of the product germ is the convolution of the coefficients
      have hcoeff : iteratedDeriv p (fastInfinityExtension
            (fun c => mixedCoefficientProduct (fun ν => f ν c y) (fun ν => g ν c y) μ)) 0
          = ∑ q ∈ A μ, iteratedDeriv p
              (fun c => gF (fun j => q.1 j) (c, y) * gG (fun j => q.2 j) (c, y)) 0 := by
        rw [iteratedDeriv_congr_of_eventuallyEq hEv p]
        exact iteratedDeriv_finset_sum (A μ)
          (fun q c => gF (fun j => q.1 j) (c, y) * gG (fun j => q.2 j) (c, y)) 0 p
          fun q hq => (hanF q hq).mul (hanG q hq)
      -- the factor bounds at the individual indices
      have hFb : ∀ (i : ℕ) (q : (Fin (S.left.count + S.right.count) →₀ ℕ) ×
          (Fin (S.left.count + S.right.count) →₀ ℕ)),
          ‖iteratedDeriv i (fun c : ℂ => gF (fun j => q.1 j) (c, y)) 0 /
            (i.factorial : ℂ)‖ ≤ Bf i (fun j => q.1 j) := by
        intro i q
        have hev := fastInfinityExtension_eventuallyEq_germ (rv := rv) (reta := reta)
          (φ := fun c => f (fun j => q.1 j) c) (ψ := gF (fun j => q.1 j))
          (hrhoFpos _) (hgFanal _) (hgFeq _) hy
        rw [← iteratedDeriv_congr_of_eventuallyEq hev i]
        exact hBfbound i _ y hy
      have hGb : ∀ (i : ℕ) (q : (Fin (S.left.count + S.right.count) →₀ ℕ) ×
          (Fin (S.left.count + S.right.count) →₀ ℕ)),
          ‖iteratedDeriv (p - i) (fun c : ℂ => gG (fun j => q.2 j) (c, y)) 0 /
            ((p - i).factorial : ℂ)‖ ≤ Bg (p - i) (fun j => q.2 j) := by
        intro i q
        have hev := fastInfinityExtension_eventuallyEq_germ (rv := rv) (reta := reta)
          (φ := fun c => g (fun j => q.2 j) c) (ψ := gG (fun j => q.2 j))
          (hrhoGpos _) (hgGanal _) (hgGeq _) hy
        rw [← iteratedDeriv_congr_of_eventuallyEq hev (p - i)]
        exact hBgbound (p - i) _ y hy
      rw [hcoeff, Finset.sum_div]
      calc ‖∑ q ∈ A μ, iteratedDeriv p
              (fun c => gF (fun j => q.1 j) (c, y) * gG (fun j => q.2 j) (c, y)) 0 /
              (p.factorial : ℂ)‖
          ≤ ∑ q ∈ A μ, ‖iteratedDeriv p
              (fun c => gF (fun j => q.1 j) (c, y) * gG (fun j => q.2 j) (c, y)) 0 /
              (p.factorial : ℂ)‖ := norm_sum_le _ _
        _ = ∑ q ∈ A μ, ‖∑ i ∈ Finset.range (p + 1),
              (iteratedDeriv i (fun c : ℂ => gF (fun j => q.1 j) (c, y)) 0 /
                (i.factorial : ℂ)) *
              (iteratedDeriv (p - i) (fun c : ℂ => gG (fun j => q.2 j) (c, y)) 0 /
                ((p - i).factorial : ℂ))‖ := by
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [coeff_iteratedDeriv_mul (hanF q hq) (hanG q hq) p]
        _ ≤ ∑ q ∈ A μ, ∑ i ∈ Finset.range (p + 1),
              Bf i (fun j => q.1 j) * Bg (p - i) (fun j => q.2 j) := by
          refine Finset.sum_le_sum fun q _ => ?_
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_mul]
          exact mul_le_mul (hFb i q) (hGb i q) (norm_nonneg _) (hBfnn i _)
        _ = ∑ i ∈ Finset.range (p + 1),
              ∑ q ∈ A μ, Bf i (fun j => q.1 j) * Bg (p - i) (fun j => q.2 j) :=
          Finset.sum_comm

end Hilbert16.MixedLayers
