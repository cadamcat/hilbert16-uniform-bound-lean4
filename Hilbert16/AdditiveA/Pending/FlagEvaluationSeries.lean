import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.Pending.CoefficientProduct
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
import Hilbert16.OneRateLayers.Pending.FlagEvaluationMul
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.SeriesCoefficient
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.SupportAlgebra
/-! # The flag evaluation of a power series in a small function -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

section Auxiliary

open Hilbert16.Blueprint.Elimination
open scoped Topology

private def csAntidiagonal {p : ℕ} (β : Fin p → ℕ) : Finset ((Fin p → ℕ) × (Fin p → ℕ)) :=
  (Fintype.piFinset fun t => Finset.range (β t + 1)).image fun x => (x, fun t => β t - x t)

private theorem mem_csAntidiagonal {p : ℕ} {β : Fin p → ℕ}
    {x : (Fin p → ℕ) × (Fin p → ℕ)} : x ∈ csAntidiagonal β ↔ x.1 + x.2 = β := by
  unfold csAntidiagonal
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
    rw [Fintype.mem_piFinset] at hy
    rw [← hyx]
    funext t
    have h := Finset.mem_range.mp (hy t)
    show y t + (β t - y t) = β t
    omega
  · intro h
    refine Finset.mem_image.mpr ⟨x.1, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro t
      rw [Finset.mem_range]
      have h' : x.1 t + x.2 t = β t := congrFun h t
      omega
    · refine Prod.ext rfl (funext fun t => ?_)
      have h' : x.1 t + x.2 t = β t := congrFun h t
      show β t - x.1 t = x.2 t
      omega

private def csSliceDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem csSliceDirs_cons_zero {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    csSliceDirs (n := n) (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [csSliceDirs]

private theorem csSliceDirs_cons_tail {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (csSliceDirs (n := n) (i :: w)) = csSliceDirs w := by
  funext r
  change csSliceDirs (n := n) (i :: w) r.succ = csSliceDirs (n := n) w r
  simp [csSliceDirs]

private theorem csProfileJet_slice_eq {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (word : List (Fin p)) {X : ComplexSpace p}
    (hX : (X, c) ∈ room) :
    complexProfileJet word (fun Z => v (Z, c)) X =
      iteratedFDeriv ℂ word.length v (X, c) (csSliceDirs word) := by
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
        fun Z => iteratedFDeriv ℂ rest.length v (Z, c) (csSliceDirs rest) := by
      filter_upwards [hopen.mem_nhds hX] with Z hZ
      exact ih hZ
    change fderiv ℂ (complexProfileJet rest (fun Z => v (Z, c))) X (Pi.single i 1) = _
    rw [hev.fderiv_eq]
    let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
      fun y => iteratedFDeriv ℂ rest.length v y (csSliceDirs rest)
    have hg : DifferentiableAt ℂ g (X, c) :=
      hdiff.continuousMultilinear_apply_const (csSliceDirs rest)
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
      hdiff.iteratedFDeriv_succ_apply_left' (m := csSliceDirs (n := n) (i :: rest))
    rw [csSliceDirs_cons_zero, csSliceDirs_cons_tail] at hsucc
    dsimp only [g] at hchain
    rw [hchain]
    exact hsucc.symm

private theorem csTaylor_slice_eq {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {w : ComplexSpace n} (hw : ((0 : Fin p → ℂ), w) ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v (0, w) β =
      multiTaylorCoefficient (fun X : ComplexSpace p => v (X, w)) β := by
  have h := csProfileJet_slice_eq hroom hv w (multiIndexList β) hw
  unfold csSliceDirs at h
  rw [smallTaylorCoeff, multiTaylorCoefficient, ← h]
  rfl

private theorem csTaylor_mul_slice {p n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {V : Set (ComplexSpace n)}
    (hV : IsOpen V) {f g : (Fin p → ℂ) × ComplexSpace n → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ ×ˢ V)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 ρ ×ˢ V))
    {w : ComplexSpace n} (hw : w ∈ V) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun y => f y * g y) (0, w) β =
      ∑ x ∈ csAntidiagonal β,
        smallTaylorCoeff f (0, w) x.1 * smallTaylorCoeff g (0, w) x.2 := by
  classical
  have hroom : IsOpen (Metric.ball (0 : Fin p → ℂ) ρ ×ˢ V) := Metric.isOpen_ball.prod hV
  have hmem : ((0 : Fin p → ℂ), w) ∈ Metric.ball (0 : Fin p → ℂ) ρ ×ˢ V :=
    ⟨Metric.mem_ball_self hρ, hw⟩
  have hfg : AnalyticOnNhd ℂ (fun y => f y * g y) (Metric.ball 0 ρ ×ˢ V) :=
    fun y hy => (hf y hy).mul (hg y hy)
  have hemb : ∀ X : ComplexSpace p,
      AnalyticAt ℂ (fun X' : ComplexSpace p => ((X', w) : (Fin p → ℂ) × ComplexSpace n)) X :=
    fun X => AnalyticAt.prod analyticAt_id analyticAt_const
  have hfs : AnalyticOnNhd ℂ (fun X : ComplexSpace p => f (X, w)) (Metric.ball 0 ρ) := by
    intro X hX
    exact (hf (X, w) ⟨hX, hw⟩).comp (f := fun X' : ComplexSpace p => ((X', w) : (Fin p → ℂ) × ComplexSpace n)) (hemb X)
  have hgs : AnalyticOnNhd ℂ (fun X : ComplexSpace p => g (X, w)) (Metric.ball 0 ρ) := by
    intro X hX
    exact (hg (X, w) ⟨hX, hw⟩).comp (f := fun X' : ComplexSpace p => ((X', w) : (Fin p → ℂ) × ComplexSpace n)) (hemb X)
  have hbf : ∀ x, smallTaylorCoeff f (0, w) x =
      multiTaylorCoefficient (fun X : ComplexSpace p => f (X, w)) x :=
    fun x => csTaylor_slice_eq hroom hf hmem x
  have hbg : ∀ x, smallTaylorCoeff g (0, w) x =
      multiTaylorCoefficient (fun X : ComplexSpace p => g (X, w)) x :=
    fun x => csTaylor_slice_eq hroom hg hmem x
  have hLHS : smallTaylorCoeff (fun y => f y * g y) (0, w) β =
      multiTaylorCoefficient (fun X : ComplexSpace p => f (X, w) * g (X, w)) β :=
    csTaylor_slice_eq hroom hfg hmem β
  have hprod : multiTaylorCoefficient (fun X : ComplexSpace p => f (X, w) * g (X, w)) β =
      (finiteFastPolynomial (∑ i, β i) (multiTaylorCoefficient (fun X : ComplexSpace p => f (X, w))) *
        finiteFastPolynomial (∑ i, β i)
          (multiTaylorCoefficient (fun X : ComplexSpace p => g (X, w)))).coeff
        (Finsupp.equivFunOnFinite.symm β) :=
    multiTaylorCoefficient_mul hρ hfs hgs (∑ i, β i) β le_rfl
  rw [hLHS, hprod, MvPolynomial.coeff_mul]
  simp only [hbf, hbg]
  refine Finset.sum_nbij'
    (fun x : (Fin p →₀ ℕ) × (Fin p →₀ ℕ) => ((⇑x.1 : Fin p → ℕ), (⇑x.2 : Fin p → ℕ)))
    (fun y : (Fin p → ℕ) × (Fin p → ℕ) =>
      (Finsupp.equivFunOnFinite.symm y.1, Finsupp.equivFunOnFinite.symm y.2))
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_csAntidiagonal]; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h := congrArg (fun z : Fin p →₀ ℕ => (z : Fin p → ℕ)) hx
    simpa [Finsupp.coe_add] using h
  · intro y hy
    rw [mem_csAntidiagonal] at hy; rw [Finset.HasAntidiagonal.mem_antidiagonal]
    ext i
    have hi : y.1 i + y.2 i = β i := congrFun hy i
    simp [hi]
  · intro x _
    simp
  · intro y _
    simp
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hle : ∀ i, x.1 i ≤ β i := by
      intro i
      have h := congrArg (fun z : Fin p →₀ ℕ => z i) hx
      simp at h
      omega
    have hle' : ∀ i, x.2 i ≤ β i := by
      intro i
      have h := congrArg (fun z : Fin p →₀ ℕ => z i) hx
      simp at h
      omega
    have hsum1 : ∑ i, x.1 i ≤ ∑ i, β i := Finset.sum_le_sum fun i _ => hle i
    have hsum2 : ∑ i, x.2 i ≤ ∑ i, β i := Finset.sum_le_sum fun i _ => hle' i
    rw [finiteFastPolynomial_coeff, finiteFastPolynomial_coeff, if_pos hsum1, if_pos hsum2]

private theorem csExpCoord_add {m : ℕ} (x y : Space m) :
    exponentOfCoordinates m (x + y) = exponentOfCoordinates m x + exponentOfCoordinates m y := by
  induction m with
  | zero =>
    change (PUnit.unit : PUnit) = PUnit.unit + PUnit.unit
    exact Subsingleton.elim _ _
  | succ m ih =>
    have htail : Fin.tail (x + y) = Fin.tail x + Fin.tail y := by
      funext i
      rfl
    change toLex (x 0 + y 0, exponentOfCoordinates m (Fin.tail (x + y))) =
      toLex (x 0, exponentOfCoordinates m (Fin.tail x)) +
        toLex (y 0, exponentOfCoordinates m (Fin.tail y))
    rw [← toLex_add]
    apply toLex.injective
    simp [htail, ih]

private theorem csExpCoord_sum {m : ℕ} {ι : Type*} (s : Finset ι) (x : ι → Space m) :
    exponentOfCoordinates m (∑ i ∈ s, x i) = ∑ i ∈ s, exponentOfCoordinates m (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exponentOfCoordinates_zero m
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, csExpCoord_add, ih]

private theorem csExpCoord_nsmul {m : ℕ} (k : ℕ) (x : Space m) :
    exponentOfCoordinates m (k • x) = k • exponentOfCoordinates m x := by
  induction k with
  | zero => simpa using exponentOfCoordinates_zero m
  | succ k ih => rw [succ_nsmul, succ_nsmul, csExpCoord_add, ih]

private theorem csFlagFirstIndex_lt_of_pos {m : ℕ} {v : Space m}
    (hpos : 0 < exponentOfCoordinates m v) : flagFirstIndex v < m := by
  classical
  unfold flagFirstIndex
  split_ifs with h
  · obtain ⟨hl, _⟩ := Nat.find_spec h
    exact hl
  · exfalso
    have hv : v = 0 := by
      funext i
      by_contra hne
      exact h ⟨i.val, i.isLt, hne⟩
    rw [hv, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos

private theorem csProductExponent_mem_closure (P : FlagPresentation E) (β : Fin P.count → ℕ) :
    P.productExponent β ∈
      AddSubmonoid.closure (Set.range fun t => exponentOfCoordinates m (P.exponent t)) := by
  unfold FlagPresentation.productExponent
  have h : ∑ t, (β t : ℝ) • P.exponent t = ∑ t, β t • P.exponent t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.cast_smul_eq_nsmul]
  rw [h, csExpCoord_sum]
  refine AddSubmonoid.sum_mem _ fun t _ => ?_
  rw [csExpCoord_nsmul]
  exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self t)) _

private theorem csProductExponent_fiber_finite (P : FlagPresentation E)
    (ν : Hilbert16.Retest.FlagExponent m) :
    {β : Fin P.count → ℕ | P.productExponent β = ν}.Finite := by
  refine (P.matches_finite m le_rfl (exponentCoordinates m ν)).subset ?_
  intro β hβ
  have hβ' : P.productExponent β = ν := hβ
  have hsum : ∑ t, (β t : ℝ) • P.exponent t = exponentCoordinates m ν := by
    have h := congrArg (exponentCoordinates m) hβ'
    unfold FlagPresentation.productExponent at h
    rw [exponentCoordinates_ofCoordinates] at h
    exact h
  show P.Matches m le_rfl (exponentCoordinates m ν) β
  refine ⟨fun t ht => absurd (csFlagFirstIndex_lt_of_pos (P.exponent_positive t)) ht, fun l => ?_⟩
  have hl := congrFun hsum l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hl
  simpa using hl

private theorem csArrayOfCoeff_coeff_of {R : Type*} [Ring R] (g : Hilbert16.Retest.FlagExponent m → R)
    (hg : PrefixLeftFinite (Function.support g)) :
    (arrayOfCoeff g).coeff = g := by
  unfold arrayOfCoeff
  rw [dif_pos hg]

private theorem csFlagEvaluation_plf (P : FlagPresentation E)
    (h : (Fin P.count → ℂ) × ComplexSpace n → ℂ) :
    PrefixLeftFinite (Function.support fun ν : Hilbert16.Retest.FlagExponent m =>
      ∑ᶠ β : Fin P.count → ℕ, if P.productExponent β = ν then
        P.smallCoeffGerm h β * ∏ t, P.factorGerm t ^ β t else 0) := by
  have hfin : PrefixLeftFinite (Set.range fun t => exponentOfCoordinates m (P.exponent t)) :=
    PrefixLeftFinite.of_finite (Set.finite_range _)
  have hpos : ∀ a ∈ Set.range (fun t => exponentOfCoordinates m (P.exponent t)), 0 < a := by
    rintro a ⟨t, rfl⟩
    exact P.exponent_positive t
  refine (hfin.addSubmonoid_closure hpos).mono ?_
  intro ν hν
  by_contra hnot
  apply hν
  apply finsum_eq_zero_of_forall_eq_zero
  intro β
  split_ifs with hβ
  · have hmem := csProductExponent_mem_closure P β
    rw [hβ] at hmem
    exact absurd hmem hnot
  · rfl

private theorem csOrdinary_congr {n : ℕ} {b : Space n} {g₁ g₂ : Space n → ℂ}
    (h : g₁ =ᶠ[𝓝 b] g₂) : ordinaryGermAt b g₁ = ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  by_cases h₁ : AnalyticAt ℝ g₁ b
  · have h₂ : AnalyticAt ℝ g₂ b := h₁.congr h
    rw [dif_pos h₁, dif_pos h₂]
    exact (ComplexOrdinaryGerm.ofFun_eq_iff h₁ h₂).2 h
  · have h₂ : ¬AnalyticAt ℝ g₂ b := fun h₂ => h₁ (h₂.congr h.symm)
    rw [dif_neg h₁, dif_neg h₂]

private theorem csOrdinary_add {n : ℕ} {b : Space n} {g₁ g₂ : Space n → ℂ}
    (h₁ : AnalyticAt ℝ g₁ b) (h₂ : AnalyticAt ℝ g₂ b) :
    ordinaryGermAt b (fun t => g₁ t + g₂ t) = ordinaryGermAt b g₁ + ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  have h₃ : AnalyticAt ℝ (fun t => g₁ t + g₂ t) b := h₁.add h₂
  rw [dif_pos h₁, dif_pos h₂, dif_pos h₃]
  rfl

private theorem csOrdinary_mul {n : ℕ} {b : Space n} {g₁ g₂ : Space n → ℂ}
    (h₁ : AnalyticAt ℝ g₁ b) (h₂ : AnalyticAt ℝ g₂ b) :
    ordinaryGermAt b (fun t => g₁ t * g₂ t) = ordinaryGermAt b g₁ * ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  have h₃ : AnalyticAt ℝ (fun t => g₁ t * g₂ t) b := h₁.mul h₂
  rw [dif_pos h₁, dif_pos h₂, dif_pos h₃]
  rfl

private theorem csOrdinary_zero {n : ℕ} (b : Space n) :
    ordinaryGermAt b (fun _ => (0 : ℂ)) = 0 := by
  classical
  unfold ordinaryGermAt
  rw [dif_pos analyticAt_const]
  rfl

private theorem csTaylor_order_zero {p : ℕ} (f : (Fin p → ℂ) × ComplexSpace n → ℂ)
    (y : (Fin p → ℂ) × ComplexSpace n) : smallTaylorCoeff f y 0 = f y := by
  have hlen : (multiIndexList (0 : Fin p → ℕ)).length = 0 := by
    simp [multiIndexList]
  have key : ∀ (k : ℕ), k = 0 → ∀ v : Fin k → (Fin p → ℂ) × ComplexSpace n,
      iteratedFDeriv ℂ k f y v = f y := by
    intro k hk v
    subst hk
    exact iteratedFDeriv_zero_apply v
  unfold smallTaylorCoeff
  rw [key _ hlen]
  simp

private theorem csOrdinary_eq_zero_of_eventually {g : Space n → ℂ}
    (hg : g =ᶠ[nhds b] fun _ => 0) : ordinaryGermAt b g = 0 := by
  unfold ordinaryGermAt
  split_ifs with hA
  · rw [(ComplexOrdinaryGerm.ofFun_eq_iff hA analyticAt_const).mpr hg]
    rfl
  · rfl

private theorem csTaylor_add_pt {p : ℕ} (f g : (Fin p → ℂ) × ComplexSpace n → ℂ)
    (y : (Fin p → ℂ) × ComplexSpace n) (β : Fin p → ℕ)
    (hf : AnalyticAt ℂ f y) (hg : AnalyticAt ℂ g y) :
    smallTaylorCoeff (fun z => f z + g z) y β = smallTaylorCoeff f y β + smallTaylorCoeff g y β := by
  unfold smallTaylorCoeff
  rw [show (fun z => f z + g z) = f + g from rfl,
    iteratedFDeriv_add_apply (i := (multiIndexList β).length) hf.contDiffAt hg.contDiffAt,
    ← add_div]
  rfl

/-! ### Taylor coefficients of constants and of products with constants -/

private theorem csTaylor_const {p : ℕ} (c : ℂ) (y : (Fin p → ℂ) × ComplexSpace n)
    (β : Fin p → ℕ) :
    smallTaylorCoeff (fun _ => c) y β = if β = 0 then c else 0 := by
  by_cases hβ : β = 0
  · subst hβ
    rw [if_pos rfl]
    exact csTaylor_order_zero (fun _ : (Fin p → ℂ) × ComplexSpace n => c) y
  · rw [if_neg hβ]
    have hk : (multiIndexList β).length ≠ 0 := by
      obtain ⟨t, ht⟩ : ∃ t, β t ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        exact hβ (funext hcon)
      have hmem : t ∈ multiIndexList β :=
        List.mem_flatMap.2 ⟨t, List.mem_finRange t, List.mem_replicate.2 ⟨ht, rfl⟩⟩
      exact (List.length_pos_of_mem hmem).ne'
    unfold smallTaylorCoeff
    rw [iteratedFDeriv_const_of_ne hk c]
    simp

private theorem csTaylor_const_mul {p : ℕ} (c : ℂ) {f : (Fin p → ℂ) × ComplexSpace n → ℂ}
    {y : (Fin p → ℂ) × ComplexSpace n} (hf : AnalyticAt ℂ f y) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun z => c * f z) y β = c * smallTaylorCoeff f y β := by
  have hfun : (fun z => c * f z) = c • f := by
    funext z
    simp [smul_eq_mul]
  unfold smallTaylorCoeff
  rw [hfun, iteratedFDeriv_const_smul_apply (i := (multiIndexList β).length) hf.contDiffAt]
  simp [mul_div_assoc]

/-! ### Real analyticity of a Taylor coefficient in the ordinary variables -/

private theorem csTaylor_analytic {p : ℕ} {s : ℝ} {W : Set (ComplexSpace n)}
    {f : (Fin p → ℂ) × ComplexSpace n → ℂ} (hs : 0 < s)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 s ×ˢ W)) (hbW : complexify b ∈ W)
    (β : Fin p → ℕ) :
    AnalyticAt ℝ (fun t : Space n => smallTaylorCoeff f (0, complexify t) β) b := by
  have hD : AnalyticAt ℂ (iteratedFDeriv ℂ (multiIndexList β).length f) (0, complexify b) :=
    (hf.iteratedFDeriv (multiIndexList β).length) (0, complexify b)
      ⟨Metric.mem_ball_self hs, hbW⟩
  have hL : AnalyticAt ℂ (fun z => smallTaylorCoeff f z β) (0, complexify b) :=
    (((ContinuousMultilinearMap.apply ℂ (fun _ : Fin (multiIndexList β).length =>
        (Fin p → ℂ) × ComplexSpace n) ℂ
        (fun r => ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ),
          (0 : ComplexSpace n)))).analyticAt _).comp hD).div_const
  let cx : Space n →L[ℝ] ComplexSpace n :=
    ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  let Φ : Space n →L[ℝ] (Fin p → ℂ) × ComplexSpace n :=
    (ContinuousLinearMap.inr ℝ (Fin p → ℂ) (ComplexSpace n)).comp cx
  have hΦ : ∀ t : Space n, Φ t = (0, complexify t) := by
    intro t
    refine Prod.ext rfl (funext fun j => ?_)
    simp [Φ, cx, complexify]
  have hΦb : AnalyticAt ℝ (fun z => smallTaylorCoeff f z β) (Φ b) := by
    rw [hΦ b]
    exact hL.restrictScalars
  have key : (fun t : Space n => smallTaylorCoeff f (0, complexify t) β) =
      (fun z => smallTaylorCoeff f z β) ∘ Φ := by
    funext t
    rw [Function.comp_apply, hΦ t]
  rw [key]
  exact hΦb.comp (Φ.analyticAt b)

/-! ### Germs at the base point: locality, additivity, constants, vanishing -/

private theorem csComplexify_continuous : Continuous fun t : Space n => complexify t := by
  unfold complexify
  exact continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)

private theorem csComplexify_eventually {W : Set (ComplexSpace n)} (hW : IsOpen W)
    (hbW : complexify b ∈ W) : ∀ᶠ t in 𝓝 b, complexify t ∈ W :=
  (hW.preimage csComplexify_continuous).mem_nhds hbW

private theorem csOrdinary_one {n : ℕ} (b : Space n) : ordinaryGermAt b (fun _ => (1 : ℂ)) = 1 := by
  classical
  unfold ordinaryGermAt
  rw [dif_pos analyticAt_const]
  rfl

private theorem csSmallCoeffGerm_zero (P : FlagPresentation E) (β : Fin P.count → ℕ) :
    P.smallCoeffGerm (fun _ => (0 : ℂ)) β = 0 := by
  unfold FlagPresentation.smallCoeffGerm
  have hfun : (fun t : Space n => smallTaylorCoeff
      (fun _ : (Fin P.count → ℂ) × ComplexSpace n => (0 : ℂ)) (0, complexify t) β) =
      fun _ => (0 : ℂ) := by
    funext t
    simp [csTaylor_const]
  rw [hfun]
  exact csOrdinary_zero b

private theorem csSmallCoeffGerm_one (P : FlagPresentation E) (β : Fin P.count → ℕ) :
    P.smallCoeffGerm (fun _ => (1 : ℂ)) β = if β = 0 then 1 else 0 := by
  unfold FlagPresentation.smallCoeffGerm
  have hfun : (fun t : Space n => smallTaylorCoeff
      (fun _ : (Fin P.count → ℂ) × ComplexSpace n => (1 : ℂ)) (0, complexify t) β) =
      fun _ => if β = 0 then (1 : ℂ) else 0 := by
    funext t
    exact csTaylor_const 1 (0, complexify t) β
  rw [hfun]
  by_cases hβ : β = 0
  · simp [hβ, csOrdinary_one]
  · simp [hβ, csOrdinary_zero]

/-- Germs of Taylor coefficients depend only on the function near the zero small arguments. -/
private theorem csSmallCoeffGerm_congr (P : FlagPresentation E) {s : ℝ}
    {W : Set (ComplexSpace n)} (hs : 0 < s) (hW : IsOpen W) (hbW : complexify b ∈ W)
    {f f' : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (h : ∀ y ∈ Metric.ball (0 : Fin P.count → ℂ) s ×ˢ W, f y = f' y) (β : Fin P.count → ℕ) :
    P.smallCoeffGerm f β = P.smallCoeffGerm f' β := by
  have hU : IsOpen (Metric.ball (0 : Fin P.count → ℂ) s ×ˢ W) := Metric.isOpen_ball.prod hW
  unfold FlagPresentation.smallCoeffGerm
  apply csOrdinary_congr
  filter_upwards [csComplexify_eventually hW hbW] with t ht
  have hmem : ((0 : Fin P.count → ℂ), complexify t) ∈
      Metric.ball (0 : Fin P.count → ℂ) s ×ˢ W :=
    ⟨Metric.mem_ball_self hs, ht⟩
  have hloc : f =ᶠ[𝓝 ((0 : Fin P.count → ℂ), complexify t)] f' :=
    Filter.eventually_of_mem (hU.mem_nhds hmem) h
  have hit := (Filter.EventuallyEq.iteratedFDeriv ℂ hloc (multiIndexList β).length).eq_of_nhds
  unfold smallTaylorCoeff
  rw [hit]

/-- Taylor germs are additive on functions analytic on a product neighbourhood. -/
private theorem csSmallCoeffGerm_add (P : FlagPresentation E) {s : ℝ}
    {W : Set (ComplexSpace n)} (hs : 0 < s) (hW : IsOpen W) (hbW : complexify b ∈ W)
    {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 s ×ˢ W)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 s ×ˢ W))
    (β : Fin P.count → ℕ) :
    P.smallCoeffGerm (fun y => f y + g y) β = P.smallCoeffGerm f β + P.smallCoeffGerm g β := by
  have hA := csTaylor_analytic hs hf hbW β
  have hB := csTaylor_analytic hs hg hbW β
  have hEq : (fun t : Space n => smallTaylorCoeff (fun y => f y + g y) (0, complexify t) β) =ᶠ[𝓝 b]
      (fun t : Space n => smallTaylorCoeff f (0, complexify t) β +
        smallTaylorCoeff g (0, complexify t) β) := by
    filter_upwards [csComplexify_eventually hW hbW] with t ht
    have hmem : ((0 : Fin P.count → ℂ), complexify t) ∈
        Metric.ball (0 : Fin P.count → ℂ) s ×ˢ W :=
      ⟨Metric.mem_ball_self hs, ht⟩
    exact csTaylor_add_pt f g (0, complexify t) β (hf _ hmem) (hg _ hmem)
  unfold FlagPresentation.smallCoeffGerm
  rw [csOrdinary_congr hEq, csOrdinary_add hA hB]

/-- Taylor germs of a finite sum are the sums of the Taylor germs. -/
private theorem csSmallCoeffGerm_sum (P : FlagPresentation E) {s : ℝ}
    {W : Set (ComplexSpace n)} (hs : 0 < s) (hW : IsOpen W) (hbW : complexify b ∈ W)
    {T : ℕ → (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hT : ∀ j, AnalyticOnNhd ℂ (T j) (Metric.ball 0 s ×ˢ W)) (J : ℕ) (β : Fin P.count → ℕ) :
    P.smallCoeffGerm (fun y => ∑ j ∈ Finset.range J, T j y) β =
      ∑ j ∈ Finset.range J, P.smallCoeffGerm (T j) β := by
  induction J with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact csSmallCoeffGerm_zero P β
  | succ J ih =>
    have hsum : AnalyticOnNhd ℂ (fun y => ∑ j ∈ Finset.range J, T j y)
        (Metric.ball 0 s ×ˢ W) :=
      Finset.analyticOnNhd_fun_sum (Finset.range J) (fun j _ => hT j)
    have hfun : (fun y => ∑ j ∈ Finset.range (J + 1), T j y) =
        fun y => (∑ j ∈ Finset.range J, T j y) + T J y := by
      funext y
      rw [Finset.sum_range_succ]
    rw [hfun, csSmallCoeffGerm_add P hs hW hbW hsum (hT J) β, ih, Finset.sum_range_succ]

/-- Taylor germs of a constant multiple. -/
private theorem csSmallCoeffGerm_const_mul (P : FlagPresentation E) {s : ℝ}
    {W : Set (ComplexSpace n)} (hs : 0 < s) (hW : IsOpen W) (hbW : complexify b ∈ W) (c : ℂ)
    {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 s ×ˢ W)) (β : Fin P.count → ℕ) :
    P.smallCoeffGerm (fun y => c * f y) β =
      ordinaryGermAt b (fun _ => c) * P.smallCoeffGerm f β := by
  have hA := csTaylor_analytic hs hf hbW β
  have hEq : (fun t : Space n => smallTaylorCoeff (fun y => c * f y) (0, complexify t) β) =ᶠ[𝓝 b]
      (fun t : Space n => c * smallTaylorCoeff f (0, complexify t) β) := by
    filter_upwards [csComplexify_eventually hW hbW] with t ht
    have hmem : ((0 : Fin P.count → ℂ), complexify t) ∈
        Metric.ball (0 : Fin P.count → ℂ) s ×ˢ W :=
      ⟨Metric.mem_ball_self hs, ht⟩
    exact csTaylor_const_mul c (hf _ hmem) β
  unfold FlagPresentation.smallCoeffGerm
  rw [csOrdinary_congr hEq, csOrdinary_mul (analyticAt_const (v := c)) hA]

/-! ### Vanishing of Taylor coefficients of low order -/

/-- A power of a function vanishing on the zero slice has vanishing Taylor coefficients of order
below the power. -/
private theorem csTaylor_pow_vanish {p : ℕ} {s : ℝ} {W : Set (ComplexSpace n)} (hs : 0 < s)
    (hW : IsOpen W) {θ : (Fin p → ℂ) × ComplexSpace n → ℂ}
    (hθ : AnalyticOnNhd ℂ θ (Metric.ball 0 s ×ˢ W))
    (hθ0 : ∀ w : ComplexSpace n, θ (0, w) = 0) (j : ℕ) :
    ∀ α : Fin p → ℕ, ∑ t, α t < j → ∀ w ∈ W,
      smallTaylorCoeff (fun y => θ y ^ j) (0, w) α = 0 := by
  induction j with
  | zero =>
    intro α hα
    exact absurd hα (Nat.not_lt_zero _)
  | succ j ih =>
    intro α hα w hw
    have hfj : AnalyticOnNhd ℂ (fun y => θ y ^ j) (Metric.ball 0 s ×ˢ W) :=
      fun y hy => (hθ y hy).pow j
    have hpow : (fun y => θ y ^ (j + 1)) = fun y => θ y ^ j * θ y :=
      funext fun y => pow_succ _ _
    rw [hpow, csTaylor_mul_slice hs hW hfj hθ hw α]
    apply Finset.sum_eq_zero
    intro x hx
    have hxα : x.1 + x.2 = α := mem_csAntidiagonal.mp hx
    have hsplit : ∑ t, α t = ∑ t, x.1 t + ∑ t, x.2 t := by
      rw [← Finset.sum_add_distrib, ← hxα]
      rfl
    by_cases h1 : ∑ t, x.1 t < j
    · rw [ih x.1 h1 w hw, zero_mul]
    · have h2 : ∑ t, x.2 t = 0 := by omega
      have hx2 : x.2 = 0 := funext fun t => (Finset.sum_eq_zero_iff.mp h2) t (Finset.mem_univ t)
      rw [hx2, csTaylor_order_zero, hθ0, mul_zero]

/-- The germ of a high power of a function vanishing on the zero slice vanishes at low orders. -/
private theorem csSmallCoeffGerm_pow_vanish (P : FlagPresentation E) {s : ℝ}
    {W : Set (ComplexSpace n)} (hs : 0 < s) (hW : IsOpen W) (hbW : complexify b ∈ W)
    {θ : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hθ : AnalyticOnNhd ℂ θ (Metric.ball 0 s ×ˢ W))
    (hθ0 : ∀ w : ComplexSpace n, θ (0, w) = 0) (j : ℕ) (α : Fin P.count → ℕ)
    (hα : ∑ t, α t < j) :
    P.smallCoeffGerm (fun y => θ y ^ j) α = 0 := by
  unfold FlagPresentation.smallCoeffGerm
  apply csOrdinary_eq_zero_of_eventually
  filter_upwards [csComplexify_eventually hW hbW] with t ht
  exact csTaylor_pow_vanish hs hW hθ hθ0 j α hα (complexify t) ht

/-- The germ of `θ^j · H` vanishes at orders below `j` when `H` is analytic. -/
private theorem csSmallCoeffGerm_mul_vanish (P : FlagPresentation E) {s : ℝ}
    {W : Set (ComplexSpace n)} (hs : 0 < s) (hW : IsOpen W) (hbW : complexify b ∈ W)
    {θ : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hθ : AnalyticOnNhd ℂ θ (Metric.ball 0 s ×ˢ W))
    (hθ0 : ∀ w : ComplexSpace n, θ (0, w) = 0) (j : ℕ)
    {H : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hH : AnalyticOnNhd ℂ H (Metric.ball 0 s ×ˢ W)) (α : Fin P.count → ℕ) (hα : ∑ t, α t < j) :
    P.smallCoeffGerm (fun y => θ y ^ j * H y) α = 0 := by
  unfold FlagPresentation.smallCoeffGerm
  apply csOrdinary_eq_zero_of_eventually
  filter_upwards [csComplexify_eventually hW hbW] with t ht
  have hmem : ((0 : Fin P.count → ℂ), complexify t) ∈
      Metric.ball (0 : Fin P.count → ℂ) s ×ˢ W :=
    ⟨Metric.mem_ball_self hs, ht⟩
  have hfj : AnalyticOnNhd ℂ (fun y => θ y ^ j) (Metric.ball 0 s ×ˢ W) :=
    fun y hy => (hθ y hy).pow j
  rw [csTaylor_mul_slice hs hW hfj hH ht α]
  apply Finset.sum_eq_zero
  intro x hx
  have hxα : x.1 + x.2 = α := mem_csAntidiagonal.mp hx
  have hsplit : ∑ t, α t = ∑ t, x.1 t + ∑ t, x.2 t := by
    rw [← Finset.sum_add_distrib, ← hxα]
    rfl
  have hle : ∑ t, x.1 t < j := by omega
  rw [csTaylor_pow_vanish hs hW hθ hθ0 j x.1 hle (complexify t) ht, zero_mul]

/-! ### Exponent fibres and coefficients of flag evaluations -/

private theorem csProductExponent_zero (P : FlagPresentation E) :
    P.productExponent 0 = 0 := by
  unfold FlagPresentation.productExponent
  simp [exponentOfCoordinates_zero]

/-- The coefficient of an exponent of a finitely supported sum over the multi-indices of
that exponent is the finite sum over the fibre. -/
private theorem csFiber_sum {R : Type*} [AddCommMonoid R] (P : FlagPresentation E)
    (ν : FlagExponent m) (Φ : (Fin P.count → ℕ) → R) :
    (∑ᶠ β : Fin P.count → ℕ, if P.productExponent β = ν then Φ β else 0) =
      ∑ β ∈ (csProductExponent_fiber_finite P ν).toFinset, Φ β := by
  have hsupp : Function.support (fun β : Fin P.count → ℕ =>
      if P.productExponent β = ν then Φ β else 0) ⊆
      ↑((csProductExponent_fiber_finite P ν).toFinset) := by
    intro β hβ
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra hne
    exact hβ (if_neg hne)
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  apply Finset.sum_congr rfl
  intro β hβ
  have hβ' : P.productExponent β = ν :=
    (Set.Finite.mem_toFinset (csProductExponent_fiber_finite P ν)).mp hβ
  rw [if_pos hβ']

/-- The coefficient of a flag evaluation at an exponent, as a finite sum over the fibre. -/
private theorem csFlagEvaluation_coeff (P : FlagPresentation E)
    (h : (Fin P.count → ℂ) × ComplexSpace n → ℂ) (ν : FlagExponent m) :
    (P.flagEvaluation h).coeff ν = ∑ᶠ β : Fin P.count → ℕ,
      if P.productExponent β = ν then P.smallCoeffGerm h β * ∏ t, P.factorGerm t ^ β t else 0 := by
  unfold FlagPresentation.flagEvaluation
  exact congrFun (csArrayOfCoeff_coeff_of _ (csFlagEvaluation_plf P h)) ν

/-- The flag evaluation is the array whose coefficient function is the displayed finite sum. -/
private theorem csFlagEvaluation_arrayOfCoeff (P : FlagPresentation E)
    (h : (Fin P.count → ℂ) × ComplexSpace n → ℂ) :
    P.flagEvaluation h = arrayOfCoeff (fun ν : FlagExponent m =>
      ∑ᶠ β : Fin P.count → ℕ,
        if P.productExponent β = ν then P.smallCoeffGerm h β * ∏ t, P.factorGerm t ^ β t else 0) := by
  unfold FlagPresentation.flagEvaluation
  rfl

/-- The flag evaluation of the constant function `1` is the unit array. -/
private theorem csFlagEvaluation_one (P : FlagPresentation E) :
    P.flagEvaluation (fun _ => (1 : ℂ)) = 1 := by
  apply Hilbert16.Retest.CoefficientArray.ext
  funext ν
  rw [csFlagEvaluation_coeff, CoefficientArray.coeff_one,
    finsum_eq_single _ (0 : Fin P.count → ℕ)]
  · by_cases hν : ν = 0
    · subst hν
      simp [csProductExponent_zero, csSmallCoeffGerm_one]
    · simp [csProductExponent_zero, hν, Ne.symm hν]
  · intro β hβ
    simp [csSmallCoeffGerm_one, hβ]

/-! ### The remainder of a power series after `J` terms -/

/-- For a power series converging on a disc of radius `s`, the function `g` splits, on the
disc of radius `s / 2`, as its first `J` terms plus `z ^ J` times an analytic function. -/
private theorem csRemainder {c : ℕ → ℂ} {g : ℂ → ℂ} {s : ℝ} (hs : 0 < s)
    (hg : ∀ z ∈ Metric.ball (0 : ℂ) s, HasSum (fun j => c j * z ^ j) (g z)) (J : ℕ) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball (0 : ℂ) (s / 2)) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) (s / 2),
        g z = ∑ j ∈ Finset.range J, c j * z ^ j + z ^ J * h z := by
  obtain ⟨r1, hr1pos, hr01, hr1s⟩ : ∃ r1 : ℝ, 0 < r1 ∧ s / 2 < r1 ∧ r1 < s :=
    ⟨3 * s / 4, by linarith, by linarith, by linarith⟩
  have hr0 : 0 < s / 2 := half_pos hs
  have hsum1 : HasSum (fun j => c j * (r1 : ℂ) ^ j) (g (r1 : ℂ)) := by
    apply hg
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr1pos.le]
    exact hr1s
  have hcof : Filter.Tendsto (fun j => ‖c j * (r1 : ℂ) ^ j‖) Filter.cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    have h1 := hsum1.summable.tendsto_atTop_zero
    simpa using h1.norm
  obtain ⟨C1, hC1⟩ := hcof.bddAbove_range_of_cofinite
  have hC1' : ∀ j : ℕ, ‖c j * (r1 : ℂ) ^ j‖ ≤ C1 := fun j => hC1 ⟨j, rfl⟩
  have hbound : ∀ i : ℕ, ‖c (J + i)‖ * (s / 2) ^ i ≤ C1 / (s / 2) ^ J := by
    intro i
    have hnorm : ‖c (J + i) * (r1 : ℂ) ^ (J + i)‖ = ‖c (J + i)‖ * r1 ^ (J + i) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr1pos.le]
    have h2 : (s / 2) ^ (J + i) ≤ r1 ^ (J + i) := pow_le_pow_left₀ hr0.le hr01.le _
    have h3 : ‖c (J + i)‖ * (s / 2) ^ (J + i) ≤ C1 := by
      calc ‖c (J + i)‖ * (s / 2) ^ (J + i) ≤ ‖c (J + i)‖ * r1 ^ (J + i) :=
            mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = ‖c (J + i) * (r1 : ℂ) ^ (J + i)‖ := hnorm.symm
        _ ≤ C1 := hC1' (J + i)
    rw [le_div_iff₀ (pow_pos hr0 J)]
    calc ‖c (J + i)‖ * (s / 2) ^ i * (s / 2) ^ J = ‖c (J + i)‖ * (s / 2) ^ (J + i) := by
          rw [pow_add]; ring
      _ ≤ C1 := h3
  obtain ⟨r0n, hr0n⟩ : ∃ r0n : NNReal, (r0n : ℝ) = s / 2 := ⟨⟨s / 2, hr0.le⟩, rfl⟩
  have hr0nz : 0 < r0n := NNReal.coe_pos.mp (by rw [hr0n]; exact hr0)
  obtain ⟨p, hp⟩ : ∃ p : FormalMultilinearSeries ℂ ℂ ℂ,
      p = FormalMultilinearSeries.ofScalars ℂ (fun i => c (J + i)) := ⟨_, rfl⟩
  have hradius : ((r0n : NNReal) : ENNReal) ≤ p.radius := by
    apply FormalMultilinearSeries.le_radius_of_bound p (C1 / (s / 2) ^ J)
    intro i
    rw [hp, FormalMultilinearSeries.ofScalars_norm, hr0n]
    exact hbound i
  have hpos : 0 < p.radius := lt_of_lt_of_le (ENNReal.coe_pos.mpr hr0nz) hradius
  have hF := p.hasFPowerSeriesOnBall hpos
  have hmem : ∀ z ∈ Metric.ball (0 : ℂ) (s / 2), z ∈ Metric.eball (0 : ℂ) p.radius := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_eball]
    calc edist z 0 = ENNReal.ofReal (dist z 0) := edist_dist _ _
      _ < ENNReal.ofReal (s / 2) := by
          rw [ENNReal.ofReal_lt_ofReal_iff hr0, dist_zero_right]
          exact hz
      _ = ((r0n : NNReal) : ENNReal) := by rw [← hr0n, ENNReal.ofReal_coe_nnreal]
      _ ≤ p.radius := hradius
  refine ⟨p.sum, fun z hz => hF.analyticAt_of_mem (hmem z hz), ?_⟩
  intro z hz
  have hzs : z ∈ Metric.ball (0 : ℂ) s := by
    rw [Metric.mem_ball] at hz ⊢
    linarith [dist_nonneg (x := z) (y := 0)]
  have hgz : HasSum (fun n => c (n + J) * z ^ (n + J))
      (g z - ∑ i ∈ Finset.range J, c i * z ^ i) :=
    (hasSum_nat_add_iff' J).mpr (hg z hzs)
  have hSz : HasSum (fun n => c (J + n) * z ^ n) (p.sum z) := by
    have h := hF.hasSum (hmem z hz)
    rw [zero_add] at h
    have hfun : (fun n => p n (fun _ => z)) = fun n => c (J + n) * z ^ n := by
      funext n
      rw [hp, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    rw [hfun] at h
    exact h
  have hSz' : HasSum (fun n => z ^ J * (c (J + n) * z ^ n)) (z ^ J * p.sum z) :=
    hSz.mul_left (z ^ J)
  have hfun2 : (fun n => c (n + J) * z ^ (n + J)) =
      fun n => z ^ J * (c (J + n) * z ^ n) := by
    funext n
    rw [add_comm n J, pow_add]
    ring
  rw [hfun2] at hgz
  have heq := hgz.unique hSz'
  linear_combination heq

/-! ### A neighbourhood on which the composite stays in a disc -/

/-- Shrinking a product neighbourhood of the base point, the function `θ` maps it into a disc. -/
private theorem csNhdData {p : ℕ} {θ : (Fin p → ℂ) × ComplexSpace n → ℂ} {s r : ℝ}
    {W : Set (ComplexSpace n)} (hs : 0 < s) (hW : IsOpen W) (hbW : complexify b ∈ W)
    (hθ : AnalyticOnNhd ℂ θ (Metric.ball 0 s ×ˢ W)) (hθ0 : ∀ w : ComplexSpace n, θ (0, w) = 0)
    (hr : 0 < r) :
    ∃ s' : ℝ, ∃ W' : Set (ComplexSpace n), 0 < s' ∧ IsOpen W' ∧ complexify b ∈ W' ∧
      Metric.ball (0 : Fin p → ℂ) s' ×ˢ W' ⊆ Metric.ball (0 : Fin p → ℂ) s ×ˢ W ∧
      Set.MapsTo θ (Metric.ball (0 : Fin p → ℂ) s' ×ˢ W') (Metric.ball (0 : ℂ) r) := by
  have hU : IsOpen (Metric.ball (0 : Fin p → ℂ) s ×ˢ W) := Metric.isOpen_ball.prod hW
  have hp0 : ((0 : Fin p → ℂ), complexify b) ∈ Metric.ball (0 : Fin p → ℂ) s ×ˢ W :=
    ⟨Metric.mem_ball_self hs, hbW⟩
  have hcont : ContinuousAt θ ((0 : Fin p → ℂ), complexify b) := (hθ _ hp0).continuousAt
  have hT : θ ⁻¹' Metric.ball (0 : ℂ) r ∈ 𝓝 ((0 : Fin p → ℂ), complexify b) := by
    apply hcont.preimage_mem_nhds
    rw [hθ0 (complexify b)]
    exact Metric.ball_mem_nhds _ hr
  have hU0 := Filter.inter_mem (hU.mem_nhds hp0) hT
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hU0
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨t, htv, htopen, hbt⟩ := mem_nhds_iff.mp hv
  refine ⟨min ε s, t ∩ W, lt_min hε hs, htopen.inter hW, ⟨hbt, hbW⟩, ?_, ?_⟩
  · exact Set.prod_mono (Metric.ball_subset_ball (min_le_right _ _)) Set.inter_subset_right
  · intro y hy
    have h1 : y.1 ∈ u := hεu (Metric.ball_subset_ball (min_le_left _ _) hy.1)
    have h2 : y.2 ∈ v := htv hy.2.1
    exact (huv (Set.mk_mem_prod h1 h2)).2
end Auxiliary

/-- The flag evaluation of a power series `g = ∑ cⱼ zʲ` (radius `ρ > 0`) of a small-analytic function `θ`
vanishing at zero small arguments is the formal series `∑ cⱼ xʲ` of the flag evaluation `x` of `θ`. With the
binomial series of `(1 + z)^α` (`one_add_cpow_hasFPowerSeriesOnBall_zero`) and the logarithmic series
(`Complex.hasSum_taylorSeries_log`) it identifies the formal unit powers and logarithms of the terminal array
(`formalClockPower`, `formalClockLog`) with the flag evaluations of `unitPower α θ` and `log (1 + θ)`.
Source: `06-additive.tex:1185–1196,1211–1218`. -/
theorem constantSeries_flagEvaluation (P : FlagPresentation E)
    {θ : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hθ : P.SmallAnalytic θ)
    (hθ0 : ∀ w : ComplexSpace n, θ (0, w) = 0) {c : ℕ → ℂ} {g : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : ∀ z ∈ Metric.ball (0 : ℂ) ρ, HasSum (fun j => c j * z ^ j) (g z)) :
    constantSeries c (P.flagEvaluation θ) = P.flagEvaluation (fun y => g (θ y)) := by
  obtain ⟨sθ, Wθ, hsθ, hWθ, hbWθ, hθan⟩ := hθ
  obtain ⟨s, W, hs, hW, hbW, hsub, hmaps⟩ :=
    csNhdData hsθ hWθ hbWθ hθan hθ0 (half_pos hρ)
  have hθU : AnalyticOnNhd ℂ θ (Metric.ball 0 s ×ˢ W) := hθan.mono hsub
  have hθSA : P.SmallAnalytic θ := ⟨s, W, hs, hW, hbW, hθU⟩
  have hpowAn : ∀ j : ℕ, AnalyticOnNhd ℂ (fun y => θ y ^ j) (Metric.ball 0 s ×ˢ W) :=
    fun j y hy => (hθU y hy).pow j
  have hpowSA : ∀ j : ℕ, P.SmallAnalytic (fun y => θ y ^ j) := fun j =>
    ⟨s, W, hs, hW, hbW, hpowAn j⟩
  -- The powers of the flag evaluation are the flag evaluations of the powers.
  have hpow : ∀ j : ℕ, (P.flagEvaluation θ) ^ j = P.flagEvaluation (fun y => θ y ^ j) := by
    intro j
    induction j with
    | zero =>
      have hf : (fun y => θ y ^ 0) = fun _ => (1 : ℂ) := funext fun y => pow_zero _
      rw [hf, csFlagEvaluation_one, pow_zero]
    | succ j ih =>
      have hf : (fun y => θ y ^ (j + 1)) = fun y => θ y ^ j * θ y :=
        funext fun y => pow_succ _ _
      rw [hf, P.flagEvaluation_mul (hpowSA j) hθSA, ← ih, pow_succ]
  have hcoefPow : ∀ (j : ℕ) (ν : FlagExponent m), ((P.flagEvaluation θ) ^ j).coeff ν =
      ∑ β ∈ (csProductExponent_fiber_finite P ν).toFinset,
        P.smallCoeffGerm (fun y => θ y ^ j) β * ∏ t, P.factorGerm t ^ β t := by
    intro j ν
    rw [hpow j, csFlagEvaluation_coeff]
    exact csFiber_sum P ν _
  have key : ∀ ν : FlagExponent m,
      (∑ᶠ j : ℕ, ordinaryGermAt b (fun _ => c j) * ((P.flagEvaluation θ) ^ j).coeff ν) =
        ∑ᶠ β : Fin P.count → ℕ,
          if P.productExponent β = ν then
            P.smallCoeffGerm (fun y => g (θ y)) β * ∏ t, P.factorGerm t ^ β t else 0 := by
    intro ν
    refine Eq.trans ?_ (csFiber_sum P ν _).symm
    -- Choose `J` above every total degree of the (finite) fibre of `ν`.
    obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ β ∈ (csProductExponent_fiber_finite P ν).toFinset,
        ∑ t, β t < J := by
      refine ⟨(∑ β ∈ (csProductExponent_fiber_finite P ν).toFinset, ∑ t, β t) + 1, ?_⟩
      intro β hβ
      have hle : ∑ t, β t ≤ ∑ β' ∈ (csProductExponent_fiber_finite P ν).toFinset, ∑ t, β' t :=
        Finset.single_le_sum (f := fun β' => ∑ t, β' t) (fun _ _ => Nat.zero_le _) hβ
      omega
    obtain ⟨Rem, hRemAn, hRemid⟩ := csRemainder hρ hg J
    have hRemθ : AnalyticOnNhd ℂ (fun y => Rem (θ y)) (Metric.ball 0 s ×ˢ W) :=
      hRemAn.comp hθU hmaps
    have hEqF : ∀ y ∈ Metric.ball (0 : Fin P.count → ℂ) s ×ˢ W,
        g (θ y) = (∑ j ∈ Finset.range J, c j * θ y ^ j) + θ y ^ J * Rem (θ y) := by
      intro y hy
      exact hRemid (θ y) (hmaps hy)
    have hTAn : ∀ j : ℕ, AnalyticOnNhd ℂ (fun y => c j * θ y ^ j) (Metric.ball 0 s ×ˢ W) :=
      fun j => analyticOnNhd_const.mul (hpowAn j)
    have hRAn : AnalyticOnNhd ℂ (fun y => θ y ^ J * Rem (θ y)) (Metric.ball 0 s ×ˢ W) :=
      (hpowAn J).mul hRemθ
    have hSumAn : AnalyticOnNhd ℂ (fun y => ∑ j ∈ Finset.range J, c j * θ y ^ j)
        (Metric.ball 0 s ×ˢ W) :=
      Finset.analyticOnNhd_fun_sum (Finset.range J) (fun j _ => hTAn j)
    -- The germ of `g ∘ θ` splits into the first `J` terms and a remainder.
    have hgβ : ∀ β : Fin P.count → ℕ,
        P.smallCoeffGerm (fun y => g (θ y)) β =
          (∑ j ∈ Finset.range J, ordinaryGermAt b (fun _ => c j) *
              P.smallCoeffGerm (fun y => θ y ^ j) β) +
            P.smallCoeffGerm (fun y => θ y ^ J * Rem (θ y)) β := by
      intro β
      rw [csSmallCoeffGerm_congr P hs hW hbW hEqF β,
        csSmallCoeffGerm_add P hs hW hbW hSumAn hRAn β,
        csSmallCoeffGerm_sum P hs hW hbW hTAn J β]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact csSmallCoeffGerm_const_mul P hs hW hbW (c j) (hpowAn j) β
    have hR0 : ∀ β ∈ (csProductExponent_fiber_finite P ν).toFinset,
        P.smallCoeffGerm (fun y => θ y ^ J * Rem (θ y)) β = 0 := fun β hβ =>
      csSmallCoeffGerm_mul_vanish P hs hW hbW hθU hθ0 J hRemθ β (hJ β hβ)
    -- Both sides, as finite sums over the fibre of `ν`.
    have hLHS : (∑ᶠ j : ℕ, ordinaryGermAt b (fun _ => c j) * ((P.flagEvaluation θ) ^ j).coeff ν) =
        ∑ j ∈ Finset.range J, ordinaryGermAt b (fun _ => c j) * ((P.flagEvaluation θ) ^ j).coeff ν := by
      apply finsum_eq_sum_of_support_subset
      intro j hj
      rw [Function.mem_support] at hj
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hjJ
      apply hj
      have hz : ∑ β ∈ (csProductExponent_fiber_finite P ν).toFinset,
          P.smallCoeffGerm (fun y => θ y ^ j) β * ∏ t, P.factorGerm t ^ β t = 0 := by
        apply Finset.sum_eq_zero
        intro β hβ
        rw [csSmallCoeffGerm_pow_vanish P hs hW hbW hθU hθ0 j β
          (lt_of_lt_of_le (hJ β hβ) (by omega)), zero_mul]
      show ordinaryGermAt b (fun _ => c j) * ((P.flagEvaluation θ) ^ j).coeff ν = 0
      rw [hcoefPow j ν, hz, mul_zero]
    have hRHS : (∑ β ∈ (csProductExponent_fiber_finite P ν).toFinset,
          P.smallCoeffGerm (fun y => g (θ y)) β * ∏ t, P.factorGerm t ^ β t) =
        ∑ j ∈ Finset.range J, ordinaryGermAt b (fun _ => c j) * ((P.flagEvaluation θ) ^ j).coeff ν := by
      have e1 : ∀ β ∈ (csProductExponent_fiber_finite P ν).toFinset,
          P.smallCoeffGerm (fun y => g (θ y)) β * ∏ t, P.factorGerm t ^ β t =
            ∑ j ∈ Finset.range J, ordinaryGermAt b (fun _ => c j) *
              P.smallCoeffGerm (fun y => θ y ^ j) β * ∏ t, P.factorGerm t ^ β t := by
        intro β hβ
        rw [hgβ β, hR0 β hβ, add_zero, Finset.sum_mul]
      rw [Finset.sum_congr rfl e1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [hcoefPow j ν, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro β _
      rw [mul_assoc]
    rw [hLHS]
    exact hRHS.symm
  rw [csFlagEvaluation_arrayOfCoeff P (fun y => g (θ y))]
  unfold constantSeries germSum
  congr 1
  funext ν
  exact key ν

end Hilbert16.AdditiveA
