import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BinWindowJetBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.CauchyCenterDerivatives
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RealPartBallDerivatives
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
/-! # Independent defects of bin-weighted sums of holomorphic terms -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint

/-- Bin weights vanish off the four integers `p₀ - 1, …, p₀ + 2` when the argument lies in
`(p₀ - 1/2, p₀ + 3/2)`. -/
private lemma binDefect_window_real (u : ℝ) (p₀ : ℤ) (h₁ : (p₀ : ℝ) - 1 / 2 < u)
    (h₂ : u < (p₀ : ℝ) + 3 / 2) :
    (∑ᶠ p : ℤ, binBump (u - p)) = ∑ p ∈ Finset.Icc (p₀ - 1) (p₀ + 2), binBump (u - p) := by
  rw [finsum_eq_sum_of_support_subset (s := Finset.Icc (p₀ - 1) (p₀ + 2))]
  intro p hp
  rw [Function.mem_support] at hp
  by_contra hnot
  rw [binBump_eq_zero_outside_window h₁ h₂ hnot] at hp
  exact hp rfl

/-- Complex-valued weighted sums reduce to the same window. -/
private lemma binDefect_window_complex (u : ℝ) (p₀ : ℤ) (h₁ : (p₀ : ℝ) - 1 / 2 < u)
    (h₂ : u < (p₀ : ℝ) + 3 / 2) (F : ℤ → ℂ) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * F p) =
      ∑ p ∈ Finset.Icc (p₀ - 1) (p₀ + 2), (binBump (u - p) : ℂ) * F p := by
  rw [finsum_eq_sum_of_support_subset (s := Finset.Icc (p₀ - 1) (p₀ + 2))]
  intro p hp
  rw [Function.mem_support] at hp
  by_contra hnot
  rw [binBump_eq_zero_outside_window h₁ h₂ hnot, Complex.ofReal_zero, zero_mul] at hp
  exact hp rfl

/-- The bin weights on the window add up to one. -/
private lemma binDefect_window_sum_one (u : ℝ) (p₀ : ℤ) (h₁ : (p₀ : ℝ) - 1 / 2 < u)
    (h₂ : u < (p₀ : ℝ) + 3 / 2) :
    ∑ p ∈ Finset.Icc (p₀ - 1) (p₀ + 2), (binBump (u - p) : ℂ) = 1 := by
  have h := binDefect_window_real u p₀ h₁ h₂
  rw [finsum_binBump_eq_one] at h
  rw [← Complex.ofReal_sum, ← h, Complex.ofReal_one]

/-- A weighted sum whose weights add up to one, written around a constant `t`. -/
private lemma binDefect_sum_split {ι : Type*} (S : Finset ι) (β a : ι → ℂ) (t : ℂ)
    (h₁ : ∑ i ∈ S, β i = 1) :
    ∑ i ∈ S, β i * a i = t + ∑ i ∈ S, β i * (a i - t) := by
  have ht : ∑ i ∈ S, β i * t = t := by rw [← Finset.sum_mul, h₁, one_mul]
  simp only [mul_sub, Finset.sum_sub_distrib, ht]
  ring

/-- A finite sum of bin-weighted smooth terms is smooth on an open set. -/
private lemma binDefect_contDiffOn_window {d : ℕ} {U : Set (ComplexSpace d)}
    {L : ComplexSpace d → ℝ} (hL : ContDiffOn ℝ (⊤ : ℕ∞) L U) (S : Finset ℤ)
    (F : ℤ → ComplexSpace d → ℂ) (hF : ∀ p ∈ S, ContDiffOn ℝ (⊤ : ℕ∞) (F p) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ p ∈ S, (binBump (L y - p) : ℂ) * F p y) U := by
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (binBump v : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_binBump (⊤ : ℕ∞))
  refine ContDiffOn.sum fun p hp => ?_
  have hw : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (binBump (L y - (p : ℝ)) : ℂ)) U :=
    hg.comp_contDiffOn (hL.sub contDiffOn_const)
  exact hw.mul (hF p hp)

/-- A function holomorphic on an open set is smooth there, as a real function. -/
private lemma binDefect_contDiffOn_of_analytic {d : ℕ} {U : Set (ComplexSpace d)}
    {g : ComplexSpace d → ℂ} (hg : AnalyticOnNhd ℂ g U) : ContDiffOn ℝ (⊤ : ℕ∞) g U := by
  intro y hy
  exact (((hg y hy).contDiffAt (n := (⊤ : ℕ∞))).restrict_scalars (𝕜 := ℝ)).contDiffWithinAt

/-- Independent jets on an open set depend only on the function there. -/
private lemma binDefect_jet_congr {d : ℕ} {f g : ComplexSpace d → ℂ} {O : Set (ComplexSpace d)}
    (hO : IsOpen O) (hfg : ∀ y ∈ O, f y = g y) :
    ∀ (w : List (ComplexDerivativeSlot d)), ∀ z ∈ O,
      complexIndependentJet w f z = complexIndependentJet w g z := by
  intro w
  induction w with
  | nil =>
    intro z hz
    show f z = g z
    exact hfg z hz
  | cons s rest ih =>
    obtain ⟨j, b⟩ := s
    intro z hz
    have hev : complexIndependentJet rest f =ᶠ[nhds z] complexIndependentJet rest g := by
      filter_upwards [hO.mem_nhds hz] with v hv
      exact ih v hv
    show fderiv ℝ (complexIndependentJet rest f) z _ = fderiv ℝ (complexIndependentJet rest g) z _
    rw [hev.fderiv_eq]

/-- On an open set where a function is smooth, an independent jet is an iterated real derivative
at the unit coordinate directions of the word. -/
private lemma binDefect_jet_eq_iteratedFDeriv {d : ℕ}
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

/-- Smoothness of a function on an open set gives the order-`i` derivative at points of the set. -/
private lemma binDefect_contDiffAt_nat {d : ℕ} {U : Set (ComplexSpace d)}
    {f : ComplexSpace d → ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    {x : ComplexSpace d} (hx : x ∈ U) (i : ℕ) : ContDiffAt ℝ i f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr (le_top : (i : ℕ∞) ≤ ⊤))

/-- Independent jets are additive on an open set where both summands are smooth. -/
private lemma binDefect_jet_add {d : ℕ} {f h : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hh : ContDiffOn ℝ (⊤ : ℕ∞) h U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => f y + h y) x =
      complexIndependentJet word f x + complexIndependentJet word h x := by
  have hsum : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => f y + h y) U := hf.add hh
  have hadd : iteratedFDeriv ℝ word.length (fun y => f y + h y) x =
      iteratedFDeriv ℝ word.length f x + iteratedFDeriv ℝ word.length h x :=
    iteratedFDeriv_add_apply (binDefect_contDiffAt_nat hU hf hx word.length)
      (binDefect_contDiffAt_nat hU hh hx word.length)
  rw [binDefect_jet_eq_iteratedFDeriv hU hsum word hx,
    binDefect_jet_eq_iteratedFDeriv hU hf word hx, binDefect_jet_eq_iteratedFDeriv hU hh word hx,
    hadd]
  rfl

/-- For a function complex differentiable at `y`, the real derivative is complex linear. -/
private lemma binDefect_real_fderiv_eq_complex {d : ℕ} {g : ComplexSpace d → ℂ}
    {y v : ComplexSpace d} (hg : DifferentiableAt ℂ g y) :
    fderiv ℝ g y v = fderiv ℂ g y v := by
  rw [hg.fderiv_restrictScalars ℝ]
  rfl

/-- Independent jets of a holomorphic function are holomorphic on the same open set. -/
private lemma binDefect_jet_analytic {d : ℕ} {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (word : List (ComplexDerivativeSlot d)) :
    AnalyticOnNhd ℂ (complexIndependentJet word f) U := by
  induction word with
  | nil => exact hf
  | cons s rest ih =>
    obtain ⟨j, b⟩ := s
    have hCval : ∀ y ∈ U, (fderiv ℂ (complexIndependentJet rest f) y)
        (Pi.single j (if b then Complex.I else 1) : ComplexSpace d) =
          complexIndependentJet ((j, b) :: rest) f y := by
      intro y hy
      exact (binDefect_real_fderiv_eq_complex ((ih y hy).differentiableAt)).symm
    have happ : AnalyticOnNhd ℂ (fun y => (fderiv ℂ (complexIndependentJet rest f) y)
        (Pi.single j (if b then Complex.I else 1) : ComplexSpace d)) U :=
      (ContinuousLinearMap.apply ℂ ℂ (Pi.single j (if b then Complex.I else 1) :
        ComplexSpace d)).comp_analyticOnNhd (AnalyticOnNhd.fderiv ih)
    exact AnalyticOnNhd.congr' happ
      (Filter.eventuallyEq_of_mem hU.mem_nhdsSet_self fun y hy => hCval y hy)

/-- Jets of a holomorphic function have zero independent defect: the derivative in the
direction `i e_c` is `i` times the derivative in the direction `e_c`. -/
private lemma binDefect_holomorphic_zero {d : ℕ} {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    {x : ComplexSpace d} (hx : x ∈ U) (w : List (ComplexDerivativeSlot d)) (c : Fin d) :
    complexIndependentJet ((c, true) :: w) f x =
      Complex.I * complexIndependentJet ((c, false) :: w) f x := by
  have hdiff : DifferentiableAt ℂ (complexIndependentJet w f) x :=
    ((binDefect_jet_analytic hU hf w) x hx).differentiableAt
  have hsmul : (Pi.single c Complex.I : ComplexSpace d) =
      Complex.I • (Pi.single c 1 : ComplexSpace d) := by
    funext j
    by_cases h : j = c
    · subst h
      simp
    · simp [h]
  change fderiv ℝ (complexIndependentJet w f) x (Pi.single c Complex.I) =
    Complex.I * fderiv ℝ (complexIndependentJet w f) x (Pi.single c 1)
  rw [binDefect_real_fderiv_eq_complex hdiff, binDefect_real_fderiv_eq_complex hdiff, hsmul,
    map_smul, smul_eq_mul]

/-- The independent anti-Cauchy–Riemann defect, with any word of length at most `N`, of a bin-weighted
sum of holomorphic terms is bounded by the size of the differences of the active terms.

Proof sketch. Put `p₀ := ⌊16 Re Lc x⌋`, `L y := 16 (Lc y).re`, `B := ball x ρ`; on `B`, `|L y − L x| ≤ 1/4`, so
only `p ∈ S := Icc (p₀ − 1) (p₀ + 2)` have nonzero weight (as in `binWindow_independentJet_bound`). Since
`∑ᶠ p, binBump (L y − p) = 1` (`finsum_binBump_eq_one`), on `B`
`g y = term p₀ y + ∑ᶠ p, binBump (L y − p) * (term p y − term p₀ y)`. The defect operator
`J ↦ J_{(c,true)::w} − I J_{(c,false)::w}` vanishes on the jets of the holomorphic `term p₀`
(`fderiv ℝ` of a holomorphic function at `Pi.single c I` is `I` times at `Pi.single c 1`, as in
`holomorphic_independentDefect_zero_local`, `PrefixValues.lean:4225`, with `complexIndependentJet_congr` on `B`).
For the second sum apply `binWindow_independentJet_bound (N + 1)` (`BinWindowJetBound.lean:91`) to the words
`(c, b) :: w` with `U := B`, `M := ε` and `D := 2 (N + 2)/ρ` (`≥ 1` as `ρ ≤ 1`): the term bounds are
`real_iteratedFDeriv_center_bound` (`CauchyCenterDerivatives.lean:15`) for the holomorphic differences, the weight
bounds `realPart_iteratedFDeriv_bound_of_analytic_ball` (`RealPartBallDerivatives.lean:18`) for `16 Lc` with
oscillation `1/4 ≤ 1`. Both defect terms are then at most `C₀ ε D^{N+1}`; take `C := 2 C₀ (2 (N + 2))^{N+1}`.
Source: `06-additive.tex:1436–1460`; `04-calculus.tex:101–127`. -/
theorem binWindow_defect_bound (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (d : ℕ) (Lc : ComplexSpace d → ℂ) (term : ℤ → ComplexSpace d → ℂ)
        (x : ComplexSpace d) (ρ ε : ℝ), 0 < ρ → ρ ≤ 1 → 0 ≤ ε →
        AnalyticOnNhd ℂ Lc (Metric.ball x ρ) →
        (∀ y ∈ Metric.ball x ρ, ‖Lc y - Lc x‖ ≤ 1 / 64) →
        (∀ p ∈ Finset.Icc (⌊16 * (Lc x).re⌋ - 1) (⌊16 * (Lc x).re⌋ + 2),
          AnalyticOnNhd ℂ (term p) (Metric.ball x ρ) ∧
            ∀ y ∈ Metric.ball x ρ, ‖term p y - term ⌊16 * (Lc x).re⌋ y‖ ≤ ε) →
        ∀ (word : List (ComplexDerivativeSlot d)), word.length ≤ N → ∀ c : Fin d,
          ‖complexIndependentJet ((c, true) :: word)
              (fun y => ∑ᶠ p : ℤ, (binBump (16 * (Lc y).re - p) : ℂ) * term p y) x -
            Complex.I * complexIndependentJet ((c, false) :: word)
              (fun y => ∑ᶠ p : ℤ, (binBump (16 * (Lc y).re - p) : ℂ) * term p y) x‖ ≤
            C * ε / ρ ^ (N + 1) := by
  obtain ⟨C₀, hC₀, hJ⟩ := binWindow_independentJet_bound (N + 1)
  refine ⟨2 * C₀ * (2 * ((N : ℝ) + 2)) ^ (N + 1),
    mul_nonneg (mul_nonneg (by norm_num) hC₀) (pow_nonneg (by positivity) _), ?_⟩
  intro d Lc term x ρ ε hρ hρ1 hε hLc hLcb hterm word hlen c
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2 * ((N : ℝ) + 2) / ρ := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by
    rw [hD, le_div_iff₀ hρ]
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hD0 : 0 ≤ D := by linarith
  have hUopen : IsOpen (Metric.ball x ρ) := Metric.isOpen_ball
  have hxU : x ∈ Metric.ball x ρ := Metric.mem_ball_self hρ
  have hcentre : ⌊16 * (Lc x).re⌋ ∈ Finset.Icc (⌊16 * (Lc x).re⌋ - 1) (⌊16 * (Lc x).re⌋ + 2) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hTana : AnalyticOnNhd ℂ (term ⌊16 * (Lc x).re⌋) (Metric.ball x ρ) :=
    (hterm _ hcentre).1
  have hTcd := binDefect_contDiffOn_of_analytic hTana
  have hfl : ((⌊16 * (Lc x).re⌋ : ℤ) : ℝ) ≤ 16 * (Lc x).re := Int.floor_le _
  have hcl : 16 * (Lc x).re < ((⌊16 * (Lc x).re⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  -- oscillation of `16 Re Lc` on the ball
  have hre : ∀ y ∈ Metric.ball x ρ, |16 * (Lc y).re - 16 * (Lc x).re| ≤ 1 / 4 := by
    intro y hy
    have h1 : |(Lc y).re - (Lc x).re| ≤ 1 / 64 := by
      have h := Complex.abs_re_le_norm (Lc y - Lc x)
      rw [Complex.sub_re] at h
      exact h.trans (hLcb y hy)
    have h16 : |(16 : ℝ)| = 16 := by norm_num
    rw [show 16 * (Lc y).re - 16 * (Lc x).re = 16 * ((Lc y).re - (Lc x).re) by ring, abs_mul,
      h16]
    linarith
  have hwin : ∀ y ∈ Metric.ball x ρ,
      ((⌊16 * (Lc x).re⌋ : ℤ) : ℝ) - 1 / 2 < 16 * (Lc y).re ∧
        16 * (Lc y).re < ((⌊16 * (Lc x).re⌋ : ℤ) : ℝ) + 3 / 2 := by
    intro y hy
    have h := abs_le.mp (hre y hy)
    constructor <;> linarith [h.1, h.2]
  -- smoothness of the weight and of the difference sum
  have hLc_cd := binDefect_contDiffOn_of_analytic hLc
  have hre_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (Lc y).re) (Metric.ball x ρ) :=
    (Complex.reCLM.contDiff.comp_contDiffOn hLc_cd).congr (fun y _ => by simp)
  have hL : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => 16 * (Lc y).re) (Metric.ball x ρ) :=
    contDiffOn_const.mul hre_cd
  have hterm' : ∀ p ∈ Finset.Icc (⌊16 * (Lc x).re⌋ - 1) (⌊16 * (Lc x).re⌋ + 2),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => term p y - term ⌊16 * (Lc x).re⌋ y) (Metric.ball x ρ) ∧
        ∀ r : ℕ, r ≤ N + 1 →
          ‖iteratedFDeriv ℝ r (fun y => term p y - term ⌊16 * (Lc x).re⌋ y) x‖ ≤ ε * D ^ r := by
    intro p hp
    obtain ⟨hpan, hpb⟩ := hterm p hp
    have hsub : AnalyticOnNhd ℂ (fun y => term p y - term ⌊16 * (Lc x).re⌋ y)
        (Metric.ball x ρ) :=
      hpan.sub hTana
    refine ⟨binDefect_contDiffOn_of_analytic hsub, fun r hr => ?_⟩
    have hk := real_iteratedFDeriv_center_bound (N + 1) hρ hε hsub hpb r hr
    have hD' : 2 * (((N + 1 : ℕ) : ℝ) + 1) / ρ = D := by
      rw [hD]
      push_cast
      ring
    rw [hD'] at hk
    exact hk
  -- derivative bounds of the real part of `16 Lc`
  have hana16 : AnalyticOnNhd ℂ (fun y => 16 * Lc y) (Metric.ball x ρ) :=
    (analyticOnNhd_const (v := (16 : ℂ))).mul hLc
  have hbound16 : ∀ y ∈ Metric.ball x ρ, ‖16 * Lc y - 16 * Lc x‖ ≤ 1 / 4 := by
    intro y hy
    have h16 : ‖(16 : ℂ)‖ = 16 := by norm_num
    rw [← mul_sub, norm_mul, h16]
    linarith [hLcb y hy]
  have hLder : ∀ r : ℕ, 1 ≤ r → r ≤ N + 1 →
      ‖iteratedFDeriv ℝ r (fun y => 16 * (Lc y).re) x‖ ≤ D ^ r := by
    intro r hr1 hrN
    have hk := realPart_iteratedFDeriv_bound_of_analytic_ball (f := fun y => 16 * Lc y)
      (x := x) (R := ρ) (M := 1 / 4) hρ (by norm_num) hana16 hbound16 (N + 1) r hr1 hrN
    have e : (fun y => 16 * (Lc y).re) =
        (fun y : ComplexSpace d => ((fun y => (16 : ℂ) * Lc y) y).re) := by
      funext y
      simp
    rw [e]
    refine le_trans hk ?_
    have hD' : 2 * (((N + 1 : ℕ) : ℝ) + 1) / ρ = D := by
      rw [hD]
      push_cast
      ring
    rw [hD']
    linarith [pow_nonneg hD0 r]
  -- the window sum with the centre term subtracted is smooth on the ball
  have hG2cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => ∑ᶠ p : ℤ, (binBump (16 * (Lc y).re - p) : ℂ) *
        (term p y - term ⌊16 * (Lc x).re⌋ y)) (Metric.ball x ρ) := by
    refine (binDefect_contDiffOn_window hL
      (Finset.Icc (⌊16 * (Lc x).re⌋ - 1) (⌊16 * (Lc x).re⌋ + 2))
      (fun p y => term p y - term ⌊16 * (Lc x).re⌋ y) (fun p hp => (hterm' p hp).1)).congr ?_
    intro y hy
    obtain ⟨h1, h2⟩ := hwin y hy
    exact binDefect_window_complex _ _ h1 h2 _
  -- the window sum equals the centre term plus the weighted differences on the ball
  have hdecomp : ∀ y ∈ Metric.ball x ρ,
      (∑ᶠ p : ℤ, (binBump (16 * (Lc y).re - p) : ℂ) * term p y) =
        term ⌊16 * (Lc x).re⌋ y +
          ∑ᶠ p : ℤ, (binBump (16 * (Lc y).re - p) : ℂ) *
            (term p y - term ⌊16 * (Lc x).re⌋ y) := by
    intro y hy
    obtain ⟨h1, h2⟩ := hwin y hy
    have e1 : (∑ᶠ p : ℤ, (binBump (16 * (Lc y).re - p) : ℂ) * term p y) =
        ∑ p ∈ Finset.Icc (⌊16 * (Lc x).re⌋ - 1) (⌊16 * (Lc x).re⌋ + 2),
          (binBump (16 * (Lc y).re - p) : ℂ) * term p y :=
      binDefect_window_complex _ _ h1 h2 _
    have e2 : (∑ᶠ p : ℤ, (binBump (16 * (Lc y).re - p) : ℂ) *
          (term p y - term ⌊16 * (Lc x).re⌋ y)) =
        ∑ p ∈ Finset.Icc (⌊16 * (Lc x).re⌋ - 1) (⌊16 * (Lc x).re⌋ + 2),
          (binBump (16 * (Lc y).re - p) : ℂ) * (term p y - term ⌊16 * (Lc x).re⌋ y) :=
      binDefect_window_complex _ _ h1 h2 _
    rw [e1, e2]
    exact binDefect_sum_split _ _ _ _ (binDefect_window_sum_one _ _ h1 h2)
  -- the defect of the centre term vanishes, and the defect of the differences is bounded
  have hJ1 := (binDefect_jet_congr hUopen hdecomp ((c, true) :: word) x hxU).trans
    (binDefect_jet_add hUopen hTcd hG2cd ((c, true) :: word) hxU)
  have hJ2 := (binDefect_jet_congr hUopen hdecomp ((c, false) :: word) x hxU).trans
    (binDefect_jet_add hUopen hTcd hG2cd ((c, false) :: word) hxU)
  have hhol := binDefect_holomorphic_zero hUopen hTana hxU word c
  have hlen1 : ((c, true) :: word).length ≤ N + 1 := by
    simp only [List.length_cons]
    omega
  have hlen2 : ((c, false) :: word).length ≤ N + 1 := by
    simp only [List.length_cons]
    omega
  have hb1 : ‖complexIndependentJet ((c, true) :: word)
      (fun y => ∑ᶠ p : ℤ, (binBump (16 * (Lc y).re - p) : ℂ) *
        (term p y - term ⌊16 * (Lc x).re⌋ y)) x‖ ≤ C₀ * ε * D ^ (N + 1) :=
    hJ d (Metric.ball x ρ) (fun y => 16 * (Lc y).re)
      (fun p y => term p y - term ⌊16 * (Lc x).re⌋ y) x ε D hUopen hxU hL hε hD1 hLder hterm'
      ((c, true) :: word) hlen1
  have hb2 : ‖complexIndependentJet ((c, false) :: word)
      (fun y => ∑ᶠ p : ℤ, (binBump (16 * (Lc y).re - p) : ℂ) *
        (term p y - term ⌊16 * (Lc x).re⌋ y)) x‖ ≤ C₀ * ε * D ^ (N + 1) :=
    hJ d (Metric.ball x ρ) (fun y => 16 * (Lc y).re)
      (fun p y => term p y - term ⌊16 * (Lc x).re⌋ y) x ε D hUopen hxU hL hε hD1 hLder hterm'
      ((c, false) :: word) hlen2
  have hsplit : complexIndependentJet ((c, true) :: word)
        (fun y => ∑ᶠ p : ℤ, (binBump (16 * (Lc y).re - p) : ℂ) * term p y) x -
      Complex.I * complexIndependentJet ((c, false) :: word)
        (fun y => ∑ᶠ p : ℤ, (binBump (16 * (Lc y).re - p) : ℂ) * term p y) x =
      complexIndependentJet ((c, true) :: word)
        (fun y => ∑ᶠ p : ℤ, (binBump (16 * (Lc y).re - p) : ℂ) *
          (term p y - term ⌊16 * (Lc x).re⌋ y)) x -
      Complex.I * complexIndependentJet ((c, false) :: word)
        (fun y => ∑ᶠ p : ℤ, (binBump (16 * (Lc y).re - p) : ℂ) *
          (term p y - term ⌊16 * (Lc x).re⌋ y)) x := by
    rw [hJ1, hJ2, hhol]
    ring
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  refine (add_le_add hb1 hb2).trans (le_of_eq ?_)
  rw [hD, div_pow]
  ring

end Hilbert16.AdditiveA
