import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BinBumpDerivatives
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.SmoothJetNorm
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
/-! # Real independent jets of locally finite bin sums -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint

/-- A unit coordinate direction, real or imaginary, has norm one. -/
private lemma norm_unitSlotDirection {d : ℕ} (j : Fin d) (b : Bool) :
    ‖(Pi.single j (if b then Complex.I else 1) : ComplexSpace d)‖ = 1 := by
  rw [Pi.norm_single]
  cases b <;> simp

/-- On an open set where the function is smooth, the independent jet along a word is the
iterated real derivative evaluated at the unit directions of the word. -/
private lemma complexIndependentJet_eq_iteratedFDeriv_apply {d : ℕ}
    {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (word : List (ComplexDerivativeSlot d)) :
    ∀ {x : ComplexSpace d}, x ∈ U →
      complexIndependentJet word f x =
        iteratedFDeriv ℝ word.length f x
          (fun i => (Pi.single (word.get i).1 (if (word.get i).2 then Complex.I else 1) :
            ComplexSpace d)) := by
  induction word with
  | nil =>
    intro x _
    change f x = iteratedFDeriv ℝ 0 f x _
    rw [iteratedFDeriv_zero_apply]
  | cons s rest ih =>
    obtain ⟨j, b⟩ := s
    intro x hx
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ rest.length f) x :=
      (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top _)
    have hev : Filter.EventuallyEq (nhds x)
        (fun y => iteratedFDeriv ℝ rest.length f y
          (fun i => (Pi.single (rest.get i).1 (if (rest.get i).2 then Complex.I else 1) :
            ComplexSpace d)))
        (complexIndependentJet rest f) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (ih hy).symm
    show fderiv ℝ (complexIndependentJet rest f) x (Pi.single j (if b then Complex.I else 1)) =
      iteratedFDeriv ℝ (rest.length + 1) f x _
    rw [DifferentiableAt.iteratedFDeriv_succ_apply_left' hdiff,
      ← hev.fderiv_eq (𝕜 := ℝ)]
    rfl

/-- The operator norm of the iterated derivative bounds an independent jet. -/
private lemma independentJet_norm_le_iteratedFDeriv {d : ℕ}
    {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : ComplexSpace d} (hx : x ∈ U)
    (word : List (ComplexDerivativeSlot d)) :
    ‖complexIndependentJet word f x‖ ≤ ‖iteratedFDeriv ℝ word.length f x‖ := by
  rw [complexIndependentJet_eq_iteratedFDeriv_apply hU hf word hx]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans (le_of_eq ?_)
  simp only [norm_unitSlotDirection, Finset.prod_const_one, mul_one]

/-- Derivatives of the complex bin weight, through a fixed order, are uniformly bounded. -/
private lemma binBump_iteratedFDeriv_bound (N : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ r : ℕ, r ≤ N → ∀ u : ℝ,
      ‖iteratedFDeriv ℝ r (fun v : ℝ => (binBump v : ℂ)) u‖ ≤ B := by
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (binBump v : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_binBump (⊤ : ℕ∞))
  have hsupp : HasCompactSupport (fun v : ℝ => (binBump v : ℂ)) := by
    refine HasCompactSupport.intro' (K := Icc (-1 : ℝ) 1) isCompact_Icc isClosed_Icc ?_
    intro u hu
    have hu' : ¬ (-1 ≤ u ∧ u ≤ 1) := by simpa [mem_Icc] using hu
    rcases not_and_or.mp hu' with hu | hu
    · exact Complex.ofReal_eq_zero.mpr (binBump_eq_zero_of_le_neg_one (le_of_not_ge hu))
    · exact Complex.ofReal_eq_zero.mpr (binBump_eq_zero_of_one_le (le_of_not_ge hu))
  obtain ⟨C, _, hC⟩ := hsupp.exists_bound_iteratedFDeriv hsmooth N
  refine ⟨max 1 C, le_max_left _ _, fun r hr u => (hC r hr u).trans (le_max_right _ _)⟩

/-- By continuity, near `x` only the four integers from `floor (L x)-1` to
`floor (L x)+2` contribute (the support argument in
`contDiffOn_binWindow_single`). Let `B ≥ 1` bound the first `N` derivatives
of the bin weight. On the open set, identify derivatives within the set with
ordinary derivatives. Translation does not affect positive derivatives of `L`.
`norm_iteratedFDerivWithin_comp_le` bounds the derivative of order `r` of
the weight by `r! B D^r`; `norm_iteratedFDerivWithin_mul_le` bounds each
product by `2^r N! B M D^r`. Sum the four terms and apply
`complexIndependentJet_norm_le_iteratedFDeriv`. One may take
`C = 4 * 2^N * N! * B`, using `D ≥ 1` to raise the order to `N`.
Source: `06-additive.tex:1436–1450`; `07-regular.tex:459–477`;
`04-calculus.tex:90–109,280–313`. -/
theorem binWindow_independentJet_bound (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (d : ℕ) (U : Set (ComplexSpace d)) (L : ComplexSpace d → ℝ)
        (term : ℤ → ComplexSpace d → ℂ) (x : ComplexSpace d) (M D : ℝ),
        IsOpen U → x ∈ U → ContDiffOn ℝ (⊤ : ℕ∞) L U → 0 ≤ M → 1 ≤ D →
        (∀ r : ℕ, 1 ≤ r → r ≤ N → ‖iteratedFDeriv ℝ r L x‖ ≤ D ^ r) →
        (∀ p ∈ Finset.Icc (⌊L x⌋ - 1) (⌊L x⌋ + 2),
          ContDiffOn ℝ (⊤ : ℕ∞) (term p) U ∧
            ∀ r : ℕ, r ≤ N → ‖iteratedFDeriv ℝ r (term p) x‖ ≤ M * D ^ r) →
        ∀ word : List (ComplexDerivativeSlot d), word.length ≤ N →
          ‖complexIndependentJet word
            (fun y => ∑ᶠ p : ℤ, (binBump (L y - p) : ℂ) * term p y) x‖ ≤
              C * M * D ^ N := by
  obtain ⟨B, hB1, hB⟩ := binBump_iteratedFDeriv_bound N
  let C : ℝ := 4 * (2 : ℝ) ^ N * (N.factorial : ℝ) * B
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    have hB0 : 0 ≤ B := le_trans (by norm_num) hB1
    positivity
  · intro d U L term x M D hU hx hL hM hD1 hLder hterm word hlen
    let n : ℕ := word.length
    have hn : n ≤ N := hlen
    let p₀ : ℤ := ⌊L x⌋
    let S : Finset ℤ := Finset.Icc (p₀ - 1) (p₀ + 2)
    let φ : ComplexSpace d → ℝ := fun y => |L y - L x|
    let V : Set (ComplexSpace d) := U ∩ φ ⁻¹' Iio (1 / 2)
    have hVopen : IsOpen V := by
      have hOn : ContinuousOn φ U :=
        continuous_abs.comp_continuousOn (hL.continuousOn.sub continuousOn_const)
      simpa [φ, V] using hOn.isOpen_inter_preimage hU isOpen_Iio
    have hxV : x ∈ V := by
      refine ⟨hx, ?_⟩
      show |L x - L x| < 1 / 2
      rw [sub_self, abs_zero]
      norm_num
    have hVU : V ⊆ U := Set.inter_subset_left
    have heq_on : ∀ y ∈ V,
        (∑ᶠ p : ℤ, (binBump (L y - p) : ℂ) * term p y) =
          ∑ p ∈ S, (binBump (L y - p) : ℂ) * term p y := by
      intro y hy
      have habs : |L y - L x| < 1 / 2 := mem_Iio.mp hy.2
      have hfloor : (p₀ : ℝ) ≤ L x := Int.floor_le (L x)
      have hceil : L x < (p₀ : ℝ) + 1 := Int.lt_floor_add_one (L x)
      have hsplit := abs_lt.mp habs
      have hlow : (p₀ : ℝ) - 1 / 2 < L y := by linarith
      have hhigh : L y < (p₀ : ℝ) + 3 / 2 := by linarith
      rw [finsum_eq_sum_of_support_subset (s := S)]
      intro p hp
      rw [Function.mem_support] at hp
      by_contra hnot
      rw [binBump_eq_zero_outside_window hlow hhigh hnot, Complex.ofReal_zero, zero_mul] at hp
      exact hp rfl
    have hweight_cd (p : ℤ) :
        ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (binBump (L y - (p : ℝ)) : ℂ)) V := by
      have hg : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (binBump v : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_binBump (⊤ : ℕ∞))
      exact hg.comp_contDiffOn ((hL.mono hVU).sub contDiffOn_const)
    have hterm_cd (p : ℤ) (hp : p ∈ S) : ContDiffOn ℝ (⊤ : ℕ∞) (term p) V :=
      (hterm p (by simpa [S, p₀] using hp)).1.mono hVU
    have hprod_cd (p : ℤ) (hp : p ∈ S) :
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y => (binBump (L y - (p : ℝ)) : ℂ) * term p y) V :=
      (hweight_cd p).mul (hterm_cd p hp)
    have hsum_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => ∑ p ∈ S, (binBump (L y - (p : ℝ)) : ℂ) * term p y) V :=
      ContDiffOn.sum fun p hp => hprod_cd p hp
    have hfinsum_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => ∑ᶠ p : ℤ, (binBump (L y - p) : ℂ) * term p y) V :=
      hsum_cd.congr heq_on
    have hshift (p : ℤ) (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ N) :
        ‖iteratedFDerivWithin ℝ i (fun y => L y - (p : ℝ)) V x‖ ≤ D ^ i := by
      rw [iteratedFDerivWithin_of_isOpen i hVopen hxV]
      have hLAt : ContDiffAt ℝ i L x :=
        (hL.contDiffAt (hU.mem_nhds hx)).of_le
          (WithTop.coe_le_coe.mpr (le_top : (i : ℕ∞) ≤ ⊤))
      have hCAt : ContDiffAt ℝ i (fun _ : ComplexSpace d => (p : ℝ)) x := contDiffAt_const
      have hfun : (fun y => L y - (p : ℝ)) =
          (fun y => L y) - fun _ : ComplexSpace d => (p : ℝ) := by
        ext; rfl
      rw [hfun, iteratedFDeriv_sub_apply hLAt hCAt]
      have hzero : iteratedFDeriv ℝ i (fun _ : ComplexSpace d => (p : ℝ)) x = 0 := by
        simpa using congrFun
          (iteratedFDeriv_const_of_ne (Nat.one_le_iff_ne_zero.mp hi1) (p : ℝ)) x
      rw [hzero, sub_zero]
      exact hLder i hi1 hi
    have hweight (p : ℤ) (i : ℕ) (hi : i ≤ n) :
        ‖iteratedFDerivWithin ℝ i (fun y => (binBump (L y - (p : ℝ)) : ℂ)) V x‖
          ≤ (i.factorial : ℝ) * B * D ^ i := by
      have hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun v : ℝ => (binBump v : ℂ)) (Set.univ : Set ℝ) :=
        (Complex.ofRealCLM.contDiff.comp (contDiff_binBump (⊤ : ℕ∞))).contDiffOn
      have hcomp := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ)
        (g := fun v : ℝ => (binBump v : ℂ)) (f := fun y => L y - (p : ℝ))
        (n := i) (s := V) (t := (Set.univ : Set ℝ)) (x := x)
        hg ((hL.mono hVU).sub contDiffOn_const) (by simp)
        uniqueDiffOn_univ hVopen.uniqueDiffOn (by simp) hxV
        (C := B) (D := D)
        (fun j hj => by
          rw [iteratedFDerivWithin_univ]
          exact hB j (hj.trans (hi.trans hn)) (L x - (p : ℝ)))
        (fun j hj1 hj => hshift p j hj1 (hj.trans (hi.trans hn)))
      exact hcomp
    have hterm_le (p : ℤ) (hp : p ∈ S) (i : ℕ) (hi : i ≤ N) :
        ‖iteratedFDerivWithin ℝ i (term p) V x‖ ≤ M * D ^ i := by
      rw [iteratedFDerivWithin_of_isOpen i hVopen hxV]
      exact (hterm p (by simpa [S, p₀] using hp)).2 i hi
    have hprod (p : ℤ) (hp : p ∈ S) :
        ‖iteratedFDerivWithin ℝ n
            (fun y => (binBump (L y - (p : ℝ)) : ℂ) * term p y) V x‖
          ≤ (2 : ℝ) ^ n * (N.factorial : ℝ) * B * M * D ^ n := by
      have hmul := norm_iteratedFDerivWithin_mul_le (hweight_cd p) (hterm_cd p hp)
        hVopen.uniqueDiffOn hxV (n := n) (by simp)
      let K : ℝ := (N.factorial : ℝ) * B * M * D ^ n
      calc
        ‖iteratedFDerivWithin ℝ n
            (fun y => (binBump (L y - (p : ℝ)) : ℂ) * term p y) V x‖
            ≤ ∑ i ∈ Finset.range (n + 1),
                (n.choose i : ℝ) *
                  ‖iteratedFDerivWithin ℝ i (fun y => (binBump (L y - (p : ℝ)) : ℂ)) V x‖ *
                  ‖iteratedFDerivWithin ℝ (n - i) (term p) V x‖ := hmul
        _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * K := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ n := Finset.mem_range_succ_iff.mp hi
          have hWi := hweight p i hi'
          have hTi := hterm_le p hp (n - i) ((Nat.sub_le n i).trans hn)
          have hfac : (i.factorial : ℝ) ≤ (N.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (hi'.trans hn)
          have hpow : D ^ i * D ^ (n - i) = D ^ n := by
            rw [← pow_add, Nat.add_sub_of_le hi']
          have hstep :
              (n.choose i : ℝ) *
                  ‖iteratedFDerivWithin ℝ i (fun y => (binBump (L y - (p : ℝ)) : ℂ)) V x‖ *
                ‖iteratedFDerivWithin ℝ (n - i) (term p) V x‖
                ≤ (n.choose i : ℝ) * ((i.factorial : ℝ) * B * D ^ i) *
                  (M * D ^ (n - i)) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hWi (Nat.cast_nonneg _)) hTi
              (norm_nonneg _) (by positivity)
          refine hstep.trans ?_
          have hre :
              (n.choose i : ℝ) * ((i.factorial : ℝ) * B * D ^ i) * (M * D ^ (n - i))
                = (n.choose i : ℝ) *
                  ((i.factorial : ℝ) * B * D ^ i * (M * D ^ (n - i))) := by
            ring
          rw [hre]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc
            (i.factorial : ℝ) * B * D ^ i * (M * D ^ (n - i))
                = (i.factorial : ℝ) * B * M * (D ^ i * D ^ (n - i)) := by ring
            _ = (i.factorial : ℝ) * B * M * D ^ n := by rw [hpow]
            _ = (i.factorial : ℝ) * (B * M * D ^ n) := by ring
            _ ≤ (N.factorial : ℝ) * (B * M * D ^ n) := by
                refine mul_le_mul_of_nonneg_right hfac ?_
                have hB0 : 0 ≤ B := le_trans (by norm_num) hB1
                positivity
            _ = K := by simp only [K]; ring
        _ = (2 : ℝ) ^ n * (N.factorial : ℝ) * B * M * D ^ n := by
          rw [← Finset.sum_mul]
          have hchoose : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := by
            simpa [one_add_one_eq_two, one_pow, one_mul, mul_one] using (add_pow (1 : ℝ) 1 n).symm
          rw [hchoose]
          simp [K]
          ring
    have hcard : S.card = 4 := by
      have hsub : (p₀ + 2) + 1 - (p₀ - 1) = (4 : ℤ) := by ring
      change (Finset.Icc (p₀ - 1) (p₀ + 2)).card = 4
      rw [Int.card_Icc, hsub]
      rfl
    have hsum_bound :
        ‖iteratedFDeriv ℝ n
            (fun y => ∑ p ∈ S, (binBump (L y - (p : ℝ)) : ℂ) * term p y) x‖
          ≤ 4 * (2 : ℝ) ^ n * (N.factorial : ℝ) * B * M * D ^ n := by
      rw [iteratedFDeriv_fun_sum_apply fun p hp =>
        ((hprod_cd p hp).contDiffAt (hVopen.mem_nhds hxV)).of_le
          (WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤))]
      refine (norm_sum_le _ _).trans ?_
      let K : ℝ := (2 : ℝ) ^ n * (N.factorial : ℝ) * B * M * D ^ n
      calc
        ∑ p ∈ S, ‖iteratedFDeriv ℝ n
            (fun y => (binBump (L y - (p : ℝ)) : ℂ) * term p y) x‖
            ≤ ∑ p ∈ S, K := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [← (iteratedFDerivWithin_of_isOpen n hVopen) hxV]
          exact hprod p hp
        _ = 4 * (2 : ℝ) ^ n * (N.factorial : ℝ) * B * M * D ^ n := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
          simp only [K]
          ring
    have hev :
        (fun y => ∑ᶠ p : ℤ, (binBump (L y - p) : ℂ) * term p y) =ᶠ[nhds x]
          (fun y => ∑ p ∈ S, (binBump (L y - (p : ℝ)) : ℂ) * term p y) :=
      Filter.eventuallyEq_of_mem (hVopen.mem_nhds hxV) heq_on
    have hagree :
        iteratedFDeriv ℝ n (fun y => ∑ᶠ p : ℤ, (binBump (L y - p) : ℂ) * term p y) x =
          iteratedFDeriv ℝ n
            (fun y => ∑ p ∈ S, (binBump (L y - (p : ℝ)) : ℂ) * term p y) x :=
      (Filter.EventuallyEq.iteratedFDeriv ℝ hev n).eq_of_nhds
    have hjet := independentJet_norm_le_iteratedFDeriv hVopen hfinsum_cd hxV word
    have hjet' :
        ‖complexIndependentJet word
            (fun y => ∑ᶠ p : ℤ, (binBump (L y - p) : ℂ) * term p y) x‖
          ≤ ‖iteratedFDeriv ℝ n
              (fun y => ∑ᶠ p : ℤ, (binBump (L y - p) : ℂ) * term p y) x‖ := by
      simpa [n] using hjet
    refine hjet'.trans ?_
    rw [hagree]
    refine hsum_bound.trans ?_
    have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hn
    have hDp : D ^ n ≤ D ^ N := pow_le_pow_right₀ hD1 hn
    have hD0 : 0 ≤ D := le_trans (by norm_num) hD1
    have hnonneg : 0 ≤ 4 * (N.factorial : ℝ) * B * M := by
      have hB0 : 0 ≤ B := le_trans (by norm_num) hB1
      positivity
    calc
      4 * (2 : ℝ) ^ n * (N.factorial : ℝ) * B * M * D ^ n
          = (4 * (N.factorial : ℝ) * B * M) * ((2 : ℝ) ^ n * D ^ n) := by ring
      _ ≤ (4 * (N.factorial : ℝ) * B * M) * ((2 : ℝ) ^ N * D ^ N) := by
          apply mul_le_mul_of_nonneg_left _ hnonneg
          exact mul_le_mul h2 hDp (pow_nonneg hD0 n) (pow_nonneg (by norm_num) N)
      _ = C * M * D ^ N := by dsimp [C]; ring

end Hilbert16.AdditiveA
