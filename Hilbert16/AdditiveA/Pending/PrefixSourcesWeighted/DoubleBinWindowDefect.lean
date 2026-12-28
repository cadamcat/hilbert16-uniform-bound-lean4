import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BinWindowJetBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.CauchyCenterDerivatives
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.DoubleBinJetBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RealPartBallDerivatives
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
/-! # Independent defects of doubly bin-weighted sums of holomorphic terms -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint

/-! ### Independent jets of analytic and smooth functions -/

/-- Independent jets of an analytic function on an open set are analytic there. -/
private lemma dbwDefect_jet_analytic {n : ℕ} {O : Set (ComplexSpace n)} (hO : IsOpen O)
    {f : ComplexSpace n → ℂ} (hf : AnalyticOnNhd ℂ f O) (word : List (ComplexDerivativeSlot n)) :
    AnalyticOnNhd ℂ (complexIndependentJet word f) O := by
  induction word with
  | nil => exact hf
  | cons s rest ih =>
    obtain ⟨j, b⟩ := s
    intro y hy
    have hev : (fun z => fderiv ℂ (complexIndependentJet rest f) z
        (Pi.single j (if b then Complex.I else 1))) =ᶠ[nhds y]
        (fun z => fderiv ℝ (complexIndependentJet rest f) z
          (Pi.single j (if b then Complex.I else 1))) := by
      filter_upwards [hO.mem_nhds hy] with z hz
      rw [(ih z hz).differentiableAt.fderiv_restrictScalars (𝕜 := ℝ)]
      rfl
    let ev : (ComplexSpace n →L[ℂ] ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.apply ℂ ℂ (Pi.single j (if b then Complex.I else 1))
    have hap : AnalyticAt ℂ ev (fderiv ℂ (complexIndependentJet rest f) y) :=
      ev.analyticAt _
    have hder := hap.comp (ih.fderiv y hy)
    exact hder.congr hev

/-- An independent jet of a holomorphic function has vanishing anti-Cauchy–Riemann defect. -/
private lemma dbwDefect_defect_analytic {n : ℕ} {O : Set (ComplexSpace n)} (hO : IsOpen O)
    {f : ComplexSpace n → ℂ} (hf : AnalyticOnNhd ℂ f O) {x : ComplexSpace n} (hx : x ∈ O)
    (c : Fin n) (word : List (ComplexDerivativeSlot n)) :
    complexIndependentJet ((c, true) :: word) f x =
      Complex.I * complexIndependentJet ((c, false) :: word) f x := by
  have hG : AnalyticAt ℂ (complexIndependentJet word f) x :=
    dbwDefect_jet_analytic hO hf word x hx
  have hdiff : DifferentiableAt ℂ (complexIndependentJet word f) x := hG.differentiableAt
  have hsm : (Pi.single c Complex.I : ComplexSpace n) =
      Complex.I • (Pi.single c (1 : ℂ) : ComplexSpace n) := by
    funext j
    by_cases h : j = c
    · subst h; simp
    · simp [h]
  change fderiv ℝ (complexIndependentJet word f) x (Pi.single c (if true then Complex.I else 1)) =
    Complex.I * fderiv ℝ (complexIndependentJet word f) x
      (Pi.single c (if false then Complex.I else 1))
  rw [hdiff.fderiv_restrictScalars (𝕜 := ℝ)]
  simp only [↓reduceIte, Bool.false_eq_true, ContinuousLinearMap.coe_restrictScalars']
  rw [hsm, map_smul, smul_eq_mul]

/-- Independent jets of a smooth function on an open set are smooth there. -/
private lemma dbwDefect_jet_contDiffOn {n : ℕ} {O : Set (ComplexSpace n)} (hO : IsOpen O)
    {f : ComplexSpace n → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O)
    (word : List (ComplexDerivativeSlot n)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (complexIndependentJet word f) O := by
  induction word with
  | nil => exact hf
  | cons s rest ih =>
    obtain ⟨j, b⟩ := s
    have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ (complexIndependentJet rest f) z) O :=
      ih.fderiv_of_isOpen hO (by simp)
    exact hd.clm_apply contDiffOn_const

/-- Independent jets agree on an open set where the functions agree. -/
private lemma dbwDefect_jet_congr {n : ℕ} {O : Set (ComplexSpace n)} (hO : IsOpen O)
    {f g : ComplexSpace n → ℂ} (hfg : EqOn f g O) :
    ∀ word : List (ComplexDerivativeSlot n),
      EqOn (complexIndependentJet word f) (complexIndependentJet word g) O
  | [] => hfg
  | (j, b) :: rest => fun z hz => by
    have hev : complexIndependentJet rest f =ᶠ[nhds z] complexIndependentJet rest g := by
      filter_upwards [hO.mem_nhds hz] with w hw
      exact dbwDefect_jet_congr hO hfg rest hw
    show fderiv ℝ (complexIndependentJet rest f) z _ = fderiv ℝ (complexIndependentJet rest g) z _
    rw [hev.fderiv_eq]

/-- Independent jets are additive on an open set where the summands are smooth. -/
private lemma dbwDefect_jet_add {n : ℕ} {O : Set (ComplexSpace n)} (hO : IsOpen O)
    {f h : ComplexSpace n → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O)
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) h O) (word : List (ComplexDerivativeSlot n)) :
    ∀ y ∈ O, complexIndependentJet word (fun z => f z + h z) y =
      complexIndependentJet word f y + complexIndependentJet word h y := by
  induction word with
  | nil => intro y _; rfl
  | cons s rest ih =>
    obtain ⟨j, b⟩ := s
    intro y hy
    have hev : complexIndependentJet rest (fun z => f z + h z) =ᶠ[nhds y]
        (fun z => complexIndependentJet rest f z + complexIndependentJet rest h z) := by
      filter_upwards [hO.mem_nhds hy] with z hz
      exact ih z hz
    have hdf : DifferentiableAt ℝ (complexIndependentJet rest f) y :=
      ((dbwDefect_jet_contDiffOn hO hf rest).contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
    have hdh : DifferentiableAt ℝ (complexIndependentJet rest h) y :=
      ((dbwDefect_jet_contDiffOn hO hh rest).contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
    show fderiv ℝ (complexIndependentJet rest (fun z => f z + h z)) y _ =
      fderiv ℝ (complexIndependentJet rest f) y _ + fderiv ℝ (complexIndependentJet rest h) y _
    rw [hev.fderiv_eq, fderiv_fun_add hdf hdh, add_apply]

/-! ### Bin weights and finite windows -/

/-- A smooth real function composed with the complex bin weight is smooth on a set. -/
private lemma dbwDefect_binBump_contDiffOn {d : ℕ} {B : Set (ComplexSpace d)}
    {L : ComplexSpace d → ℝ} (hL : ContDiffOn ℝ (⊤ : ℕ∞) L B) (p : ℤ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (binBump (L y - p) : ℂ)) B :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_binBump (⊤ : ℕ∞))).comp_contDiffOn
    (hL.sub contDiffOn_const)

/-- A bin-weighted sum over `ℤ` equals the finite sum over the window of the centre. -/
private lemma dbwDefect_finsum_bin {u : ℝ} {p₀ : ℤ} (hu1 : (p₀ : ℝ) - 1 / 2 < u)
    (hu2 : u < (p₀ : ℝ) + 3 / 2) (F : ℤ → ℂ) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * F p) =
      ∑ p ∈ Finset.Icc (p₀ - 1) (p₀ + 2), (binBump (u - p) : ℂ) * F p := by
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.Icc (p₀ - 1) (p₀ + 2))]
  intro p hp
  rw [Function.mem_support] at hp
  by_contra hnot
  rw [binBump_eq_zero_outside_window hu1 hu2 hnot, Complex.ofReal_zero, zero_mul] at hp
  exact hp rfl

/-- The finite window of the centre carries total bin weight one. -/
private lemma dbwDefect_binBump_sum {u : ℝ} {p₀ : ℤ} (hu1 : (p₀ : ℝ) - 1 / 2 < u)
    (hu2 : u < (p₀ : ℝ) + 3 / 2) :
    ∑ p ∈ Finset.Icc (p₀ - 1) (p₀ + 2), (binBump (u - p) : ℂ) = 1 := by
  have hsupp : Function.support (fun p : ℤ => binBump (u - p)) ⊆
      ↑(Finset.Icc (p₀ - 1) (p₀ + 2)) := by
    intro p hp
    rw [Function.mem_support] at hp
    by_contra hnot
    exact hp (binBump_eq_zero_outside_window hu1 hu2 hnot)
  have h1 := finsum_binBump_eq_one u
  rw [finsum_eq_sum_of_support_subset _ hsupp] at h1
  exact_mod_cast h1

/-- Splitting a doubly weighted sum around the centre pair `(p₀, q₀)`. -/
private lemma dbwDefect_bin_split (S S' : Finset ℤ) (a b : ℤ → ℂ) (T : ℤ → ℤ → ℂ) (p₀ q₀ : ℤ)
    (ha : ∑ p ∈ S, a p = 1) (hb : ∑ q ∈ S', b q = 1) :
    ∑ p ∈ S, a p * ∑ q ∈ S', b q * T p q =
      T p₀ q₀ + ∑ p ∈ S, a p * ∑ q ∈ S', b q * (T p q - T p₀ q) +
        ∑ q ∈ S', b q * (T p₀ q - T p₀ q₀) := by
  have e : ∑ p ∈ S, a p * ∑ q ∈ S', b q * T p₀ q = ∑ q ∈ S', b q * T p₀ q := by
    rw [← Finset.sum_mul, ha, one_mul]
  have hpt : ∀ p, a p * ∑ q ∈ S', b q * (T p q - T p₀ q) =
      a p * ∑ q ∈ S', b q * T p q - a p * ∑ q ∈ S', b q * T p₀ q := by
    intro p
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have h1 : ∑ p ∈ S, a p * ∑ q ∈ S', b q * (T p q - T p₀ q) =
      ∑ p ∈ S, a p * ∑ q ∈ S', b q * T p q - ∑ q ∈ S', b q * T p₀ q := by
    rw [Finset.sum_congr rfl fun p _ => hpt p, Finset.sum_sub_distrib, e]
  have e2 : ∑ q ∈ S', b q * T p₀ q₀ = T p₀ q₀ := by
    rw [← Finset.sum_mul, hb, one_mul]
  have h3 : ∑ q ∈ S', b q * (T p₀ q - T p₀ q₀) =
      ∑ q ∈ S', b q * T p₀ q - ∑ q ∈ S', b q * T p₀ q₀ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [h1, h3, e2]
  ring

/-- A function holomorphic at every point of a ball is smooth on the ball. -/
private lemma dbwDefect_contDiffOn_of_analytic {d : ℕ} {B : Set (ComplexSpace d)}
    {f : ComplexSpace d → ℂ} (hf : AnalyticOnNhd ℂ f B) :
    ContDiffOn ℝ (⊤ : ℕ∞) f B :=
  fun y hy => ((hf y hy).contDiffAt.restrict_scalars (𝕜 := ℝ)).contDiffWithinAt

/-- The real part of a holomorphic function, scaled by sixteen, is smooth on a set. -/
private lemma dbwDefect_scaled_re_contDiffOn {d : ℕ} {B : Set (ComplexSpace d)}
    {F : ComplexSpace d → ℂ} (hF : AnalyticOnNhd ℂ F B) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => 16 * (F y).re) B := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (F y).re) B :=
    Complex.reCLM.contDiff.comp_contDiffOn (dbwDefect_contDiffOn_of_analytic hF)
  exact contDiffOn_const.mul h1

/-- A two-term defect bound: if both jets are bounded by `K`, the defect is bounded by `2 K`. -/
private lemma dbwDefect_defect_le {d : ℕ} (F : ComplexSpace d → ℂ) (x : ComplexSpace d)
    (c : Fin d) (word : List (ComplexDerivativeSlot d)) (K : ℝ)
    (h1 : ‖complexIndependentJet ((c, true) :: word) F x‖ ≤ K)
    (h2 : ‖complexIndependentJet ((c, false) :: word) F x‖ ≤ K) :
    ‖complexIndependentJet ((c, true) :: word) F x -
        Complex.I * complexIndependentJet ((c, false) :: word) F x‖ ≤ 2 * K := by
  calc ‖complexIndependentJet ((c, true) :: word) F x -
        Complex.I * complexIndependentJet ((c, false) :: word) F x‖
      ≤ ‖complexIndependentJet ((c, true) :: word) F x‖ +
          ‖Complex.I * complexIndependentJet ((c, false) :: word) F x‖ := norm_sub_le _ _
    _ ≤ K + K := by
        rw [norm_mul, Complex.norm_I, one_mul]
        linarith
    _ = 2 * K := by ring

/-! ### Main theorem -/

/-- The independent defect of a sum over two families of bins of holomorphic terms is bounded by the
sizes of the differences of the active terms in the outer and in the inner bin index.

Proof sketch. With `p₀ := ⌊16 Re LQ x⌋`, `p₀' := ⌊16 Re Lq x⌋`, only the sixteen pairs of
`Icc (p₀ − 1) (p₀ + 2) × Icc (p₀' − 1) (p₀' + 2)` are active on the ball (oscillation `≤ 1/4`). Using
`finsum_binBump_eq_one` in both indices, on the ball
`g = T_{p₀,p₀'} + ∑ᶠ p ∑ᶠ p' β_p β'_{p'} (T_{p,p'} − T_{p₀,p'}) + ∑ᶠ p' β'_{p'} (T_{p₀,p'} − T_{p₀,p₀'})`.
The first term is holomorphic (zero defect, as in `binWindow_defect_bound`); bound all jets of the second by
`exists_doubleBinWindow_independentJet_bound (N + 1)` (`DoubleBinJetBound.lean:18`) with `M := εQ` and of the third
by `binWindow_independentJet_bound (N + 1)` with `M := εq`, both with `D := 2 (N + 2)/ρ` and the Cauchy bounds
`real_iteratedFDeriv_center_bound`, `realPart_iteratedFDeriv_bound_of_analytic_ball`.
Source: `06-additive.tex:1436–1460`; `04-calculus.tex:101–127`. -/
theorem doubleBinWindow_defect_bound (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (d : ℕ) (LQ Lq : ComplexSpace d → ℂ) (term : ℤ → ℤ → ComplexSpace d → ℂ)
        (x : ComplexSpace d) (ρ εQ εq : ℝ), 0 < ρ → ρ ≤ 1 → 0 ≤ εQ → 0 ≤ εq →
        AnalyticOnNhd ℂ LQ (Metric.ball x ρ) → AnalyticOnNhd ℂ Lq (Metric.ball x ρ) →
        (∀ y ∈ Metric.ball x ρ, ‖LQ y - LQ x‖ ≤ 1 / 64) →
        (∀ y ∈ Metric.ball x ρ, ‖Lq y - Lq x‖ ≤ 1 / 64) →
        (∀ p ∈ Finset.Icc (⌊16 * (LQ x).re⌋ - 1) (⌊16 * (LQ x).re⌋ + 2),
          ∀ p' ∈ Finset.Icc (⌊16 * (Lq x).re⌋ - 1) (⌊16 * (Lq x).re⌋ + 2),
            AnalyticOnNhd ℂ (term p p') (Metric.ball x ρ) ∧
            (∀ y ∈ Metric.ball x ρ, ‖term p p' y - term ⌊16 * (LQ x).re⌋ p' y‖ ≤ εQ) ∧
            ∀ y ∈ Metric.ball x ρ, ‖term p p' y - term p ⌊16 * (Lq x).re⌋ y‖ ≤ εq) →
        ∀ (word : List (ComplexDerivativeSlot d)), word.length ≤ N → ∀ c : Fin d,
          ‖complexIndependentJet ((c, true) :: word)
              (fun y => ∑ᶠ p : ℤ, (binBump (16 * (LQ y).re - p) : ℂ) *
                ∑ᶠ p' : ℤ, (binBump (16 * (Lq y).re - p') : ℂ) * term p p' y) x -
            Complex.I * complexIndependentJet ((c, false) :: word)
              (fun y => ∑ᶠ p : ℤ, (binBump (16 * (LQ y).re - p) : ℂ) *
                ∑ᶠ p' : ℤ, (binBump (16 * (Lq y).re - p') : ℂ) * term p p' y) x‖ ≤
            C * (εQ + εq) / ρ ^ (N + 1) := by
  obtain ⟨C₁, hC₁1, hC₁⟩ := exists_doubleBinWindow_independentJet_bound (N + 1)
  obtain ⟨C₂, hC₂0, hC₂⟩ := binWindow_independentJet_bound (N + 1)
  refine ⟨2 * (C₁ + C₂) * (2 * (((N + 1 : ℕ) : ℝ) + 1)) ^ (N + 1),
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity), ?_⟩
  intro d LQ Lq term x ρ εQ εq hρ hρ1 hεQ hεq hLQ hLq hLQb hLqb hterm word hword c
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = 2 * (((N + 1 : ℕ) : ℝ) + 1) / ρ := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hDdef]
    exact div_nonneg (by positivity) hρ.le
  have hD1 : 1 ≤ D := by
    rw [hDdef, le_div_iff₀ hρ, one_mul]
    have : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hfl1 : ((⌊16 * (LQ x).re⌋ : ℤ) : ℝ) ≤ 16 * (LQ x).re := Int.floor_le _
  have hfl2 : 16 * (LQ x).re < ((⌊16 * (LQ x).re⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have hfl3 : ((⌊16 * (Lq x).re⌋ : ℤ) : ℝ) ≤ 16 * (Lq x).re := Int.floor_le _
  have hfl4 : 16 * (Lq x).re < ((⌊16 * (Lq x).re⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  set p₀ : ℤ := ⌊16 * (LQ x).re⌋ with hp₀
  set q₀ : ℤ := ⌊16 * (Lq x).re⌋ with hq₀
  set B : Set (ComplexSpace d) := Metric.ball x ρ with hBdef
  have hBo : IsOpen B := Metric.isOpen_ball
  have hxB : x ∈ B := Metric.mem_ball_self hρ
  have hp₀S : p₀ ∈ Finset.Icc (p₀ - 1) (p₀ + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hq₀S : q₀ ∈ Finset.Icc (q₀ - 1) (q₀ + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  -- the bin variables move by at most a quarter on the ball
  have hcloseQ : ∀ y ∈ B, |16 * (LQ y).re - 16 * (LQ x).re| ≤ 1 / 4 := by
    intro y hy
    have h1 : |(LQ y - LQ x).re| ≤ ‖LQ y - LQ x‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re] at h1
    have h2 := hLQb y hy
    have h3 : 16 * (LQ y).re - 16 * (LQ x).re = 16 * ((LQ y).re - (LQ x).re) := by ring
    rw [h3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith
  have hcloseq : ∀ y ∈ B, |16 * (Lq y).re - 16 * (Lq x).re| ≤ 1 / 4 := by
    intro y hy
    have h1 : |(Lq y - Lq x).re| ≤ ‖Lq y - Lq x‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re] at h1
    have h2 := hLqb y hy
    have h3 : 16 * (Lq y).re - 16 * (Lq x).re = 16 * ((Lq y).re - (Lq x).re) := by ring
    rw [h3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith
  have hwQ : ∀ y ∈ B, (p₀ : ℝ) - 1 / 2 < 16 * (LQ y).re ∧ 16 * (LQ y).re < (p₀ : ℝ) + 3 / 2 := by
    intro y hy
    have h := abs_le.mp (hcloseQ y hy)
    constructor <;> linarith [h.1, h.2]
  have hwq : ∀ y ∈ B, (q₀ : ℝ) - 1 / 2 < 16 * (Lq y).re ∧ 16 * (Lq y).re < (q₀ : ℝ) + 3 / 2 := by
    intro y hy
    have h := abs_le.mp (hcloseq y hy)
    constructor <;> linarith [h.1, h.2]
  -- smoothness and derivative bounds of the bin variables
  have hLQr : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => 16 * (LQ y).re) B :=
    dbwDefect_scaled_re_contDiffOn hLQ
  have hLqr : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => 16 * (Lq y).re) B :=
    dbwDefect_scaled_re_contDiffOn hLq
  have hder16 : ∀ (F : ComplexSpace d → ℂ), AnalyticOnNhd ℂ F B →
      (∀ y ∈ B, ‖F y - F x‖ ≤ 1 / 64) →
      ∀ r : ℕ, 1 ≤ r → r ≤ N + 1 → ‖iteratedFDeriv ℝ r (fun y => 16 * (F y).re) x‖ ≤ D ^ r := by
    intro F hF hFb r hr1 hrN
    have hana16 : AnalyticOnNhd ℂ (fun y => (16 : ℂ) * F y) B :=
      fun y hy => analyticAt_const.mul (hF y hy)
    have hbnd : ∀ y ∈ B, ‖(16 : ℂ) * F y - (16 : ℂ) * F x‖ ≤ 1 / 4 := by
      intro y hy
      rw [← mul_sub, norm_mul]
      have := hFb y hy
      norm_num
      linarith
    have hmain : ‖iteratedFDeriv ℝ r (fun y => (16 * F y).re) x‖ ≤
        1 / 4 * (2 * (((N + 1 : ℕ) : ℝ) + 1) / ρ) ^ r :=
      realPart_iteratedFDeriv_bound_of_analytic_ball (f := fun y => (16 : ℂ) * F y) (x := x)
        (R := ρ) (M := 1 / 4) hρ (by norm_num) hana16 hbnd (N + 1) r hr1 hrN
    have hfun : (fun y => 16 * (F y).re) = fun y => (16 * F y).re := by
      funext y
      simp [Complex.mul_re]
    rw [hfun]
    rw [← hDdef] at hmain
    have hDp : 0 ≤ D ^ r := pow_nonneg hD0 r
    linarith
  have hLQ'der : ∀ r : ℕ, 1 ≤ r → r ≤ N + 1 →
      ‖iteratedFDeriv ℝ r (fun y => 16 * (LQ y).re) x‖ ≤ D ^ r :=
    fun r h1 h2 => hder16 LQ hLQ hLQb r h1 h2
  have hLqder : ∀ r : ℕ, 1 ≤ r → r ≤ N + 1 →
      ‖iteratedFDeriv ℝ r (fun y => 16 * (Lq y).re) x‖ ≤ D ^ r :=
    fun r h1 h2 => hder16 Lq hLq hLqb r h1 h2
  have hLQ'bd : ∀ y ∈ B, |16 * (LQ y).re - 16 * (LQ x).re| < 1 / 2 :=
    fun y hy => lt_of_le_of_lt (hcloseQ y hy) (by norm_num)
  have hLqbd : ∀ y ∈ B, |16 * (Lq y).re - 16 * (Lq x).re| < 1 / 2 :=
    fun y hy => lt_of_le_of_lt (hcloseq y hy) (by norm_num)
  -- the window terms: differences in the outer and in the inner index
  have hT2 : ∀ p ∈ Finset.Icc (p₀ - 1) (p₀ + 2), ∀ q ∈ Finset.Icc (q₀ - 1) (q₀ + 2),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => term p q y - term p₀ q y) B ∧
        ∀ r : ℕ, r ≤ N + 1 →
          ‖iteratedFDeriv ℝ r (fun y => term p q y - term p₀ q y) x‖ ≤ εQ * D ^ r := by
    intro p hp q hq
    obtain ⟨ha1, hb1, _⟩ := hterm p hp q hq
    obtain ⟨ha0, _, _⟩ := hterm p₀ hp₀S q hq
    have hana : AnalyticOnNhd ℂ (fun y => term p q y - term p₀ q y) B := ha1.sub ha0
    refine ⟨dbwDefect_contDiffOn_of_analytic hana, fun r hr => ?_⟩
    have h := real_iteratedFDeriv_center_bound (N + 1) hρ hεQ hana hb1 r hr
    rw [← hDdef] at h
    exact h
  have hT3 : ∀ q ∈ Finset.Icc (q₀ - 1) (q₀ + 2),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => term p₀ q y - term p₀ q₀ y) B ∧
        ∀ r : ℕ, r ≤ N + 1 →
          ‖iteratedFDeriv ℝ r (fun y => term p₀ q y - term p₀ q₀ y) x‖ ≤ εq * D ^ r := by
    intro q hq
    obtain ⟨ha1, _, hb1⟩ := hterm p₀ hp₀S q hq
    obtain ⟨ha0, _, _⟩ := hterm p₀ hp₀S q₀ hq₀S
    have hana : AnalyticOnNhd ℂ (fun y => term p₀ q y - term p₀ q₀ y) B := ha1.sub ha0
    refine ⟨dbwDefect_contDiffOn_of_analytic hana, fun r hr => ?_⟩
    have h := real_iteratedFDeriv_center_bound (N + 1) hρ hεq hana hb1 r hr
    rw [← hDdef] at h
    exact h
  -- jet bounds of the two correction sums
  have hS2b : ∀ w : List (ComplexDerivativeSlot d), w.length ≤ N + 1 →
      ‖complexIndependentJet w (fun y => ∑ᶠ p : ℤ, (binBump (16 * (LQ y).re - p) : ℂ) *
          ∑ᶠ q : ℤ, (binBump (16 * (Lq y).re - q) : ℂ) * (term p q y - term p₀ q y)) x‖ ≤
        C₁ * εQ * D ^ (N + 1) := fun w hw =>
    hC₁ d B (fun y => 16 * (LQ y).re) (fun y => 16 * (Lq y).re)
      (fun p q y => term p q y - term p₀ q y) x εQ D hBo hxB hLQr hLqr hεQ hD1 hLQ'bd hLqbd
      hLQ'der hLqder hT2 w hw
  have hS3b : ∀ w : List (ComplexDerivativeSlot d), w.length ≤ N + 1 →
      ‖complexIndependentJet w (fun y => ∑ᶠ q : ℤ, (binBump (16 * (Lq y).re - q) : ℂ) *
          (term p₀ q y - term p₀ q₀ y)) x‖ ≤ C₂ * εq * D ^ (N + 1) := fun w hw =>
    hC₂ d B (fun y => 16 * (Lq y).re) (fun q y => term p₀ q y - term p₀ q₀ y) x εq D hBo hxB
      hLqr hεq hD1 hLqder hT3 w hw
  -- the bin-weighted sums over `ℤ` are finite sums over the windows of the centre
  have hgfin : ∀ y ∈ B,
      (∑ᶠ p : ℤ, (binBump (16 * (LQ y).re - p) : ℂ) *
        ∑ᶠ p' : ℤ, (binBump (16 * (Lq y).re - p') : ℂ) * term p p' y) =
      ∑ p ∈ Finset.Icc (p₀ - 1) (p₀ + 2), (binBump (16 * (LQ y).re - p) : ℂ) *
        ∑ q ∈ Finset.Icc (q₀ - 1) (q₀ + 2), (binBump (16 * (Lq y).re - q) : ℂ) * term p q y := by
    intro y hy
    have hin : ∀ p : ℤ, (∑ᶠ p' : ℤ, (binBump (16 * (Lq y).re - p') : ℂ) * term p p' y) =
        ∑ q ∈ Finset.Icc (q₀ - 1) (q₀ + 2), (binBump (16 * (Lq y).re - q) : ℂ) * term p q y :=
      fun p => dbwDefect_finsum_bin (hwq y hy).1 (hwq y hy).2 (fun q => term p q y)
    simp only [hin]
    exact dbwDefect_finsum_bin (hwQ y hy).1 (hwQ y hy).2
      (fun p => ∑ q ∈ Finset.Icc (q₀ - 1) (q₀ + 2),
        (binBump (16 * (Lq y).re - q) : ℂ) * term p q y)
  have hS2fin : ∀ y ∈ B,
      (∑ᶠ p : ℤ, (binBump (16 * (LQ y).re - p) : ℂ) *
        ∑ᶠ q : ℤ, (binBump (16 * (Lq y).re - q) : ℂ) * (term p q y - term p₀ q y)) =
      ∑ p ∈ Finset.Icc (p₀ - 1) (p₀ + 2), (binBump (16 * (LQ y).re - p) : ℂ) *
        ∑ q ∈ Finset.Icc (q₀ - 1) (q₀ + 2),
          (binBump (16 * (Lq y).re - q) : ℂ) * (term p q y - term p₀ q y) := by
    intro y hy
    have hin : ∀ p : ℤ, (∑ᶠ q : ℤ, (binBump (16 * (Lq y).re - q) : ℂ) *
        (term p q y - term p₀ q y)) =
        ∑ q ∈ Finset.Icc (q₀ - 1) (q₀ + 2),
          (binBump (16 * (Lq y).re - q) : ℂ) * (term p q y - term p₀ q y) :=
      fun p => dbwDefect_finsum_bin (hwq y hy).1 (hwq y hy).2 (fun q => term p q y - term p₀ q y)
    simp only [hin]
    exact dbwDefect_finsum_bin (hwQ y hy).1 (hwQ y hy).2
      (fun p => ∑ q ∈ Finset.Icc (q₀ - 1) (q₀ + 2),
        (binBump (16 * (Lq y).re - q) : ℂ) * (term p q y - term p₀ q y))
  have hS3fin : ∀ y ∈ B,
      (∑ᶠ q : ℤ, (binBump (16 * (Lq y).re - q) : ℂ) * (term p₀ q y - term p₀ q₀ y)) =
      ∑ q ∈ Finset.Icc (q₀ - 1) (q₀ + 2),
        (binBump (16 * (Lq y).re - q) : ℂ) * (term p₀ q y - term p₀ q₀ y) :=
    fun y hy => dbwDefect_finsum_bin (hwq y hy).1 (hwq y hy).2 (fun q => term p₀ q y - term p₀ q₀ y)
  -- the pointwise decomposition `g = T + S2 + S3` on the ball
  have hgEqpt : ∀ y ∈ B,
      (∑ᶠ p : ℤ, (binBump (16 * (LQ y).re - p) : ℂ) *
        ∑ᶠ p' : ℤ, (binBump (16 * (Lq y).re - p') : ℂ) * term p p' y) =
      term p₀ q₀ y +
        (∑ᶠ p : ℤ, (binBump (16 * (LQ y).re - p) : ℂ) *
          ∑ᶠ q : ℤ, (binBump (16 * (Lq y).re - q) : ℂ) * (term p q y - term p₀ q y)) +
        ∑ᶠ q : ℤ, (binBump (16 * (Lq y).re - q) : ℂ) * (term p₀ q y - term p₀ q₀ y) := by
    intro y hy
    rw [hgfin y hy, hS2fin y hy, hS3fin y hy]
    exact dbwDefect_bin_split (Finset.Icc (p₀ - 1) (p₀ + 2)) (Finset.Icc (q₀ - 1) (q₀ + 2))
      (fun p => (binBump (16 * (LQ y).re - p) : ℂ))
      (fun q => (binBump (16 * (Lq y).re - q) : ℂ)) (fun p q => term p q y) p₀ q₀
      (dbwDefect_binBump_sum (hwQ y hy).1 (hwQ y hy).2)
      (dbwDefect_binBump_sum (hwq y hy).1 (hwq y hy).2)
  -- names for the three pieces of `g`
  set gfun : ComplexSpace d → ℂ := fun y => ∑ᶠ p : ℤ, (binBump (16 * (LQ y).re - p) : ℂ) *
    ∑ᶠ p' : ℤ, (binBump (16 * (Lq y).re - p') : ℂ) * term p p' y with hgfun
  set S2fun : ComplexSpace d → ℂ := fun y => ∑ᶠ p : ℤ, (binBump (16 * (LQ y).re - p) : ℂ) *
    ∑ᶠ q : ℤ, (binBump (16 * (Lq y).re - q) : ℂ) * (term p q y - term p₀ q y) with hS2fun
  set S3fun : ComplexSpace d → ℂ := fun y => ∑ᶠ q : ℤ, (binBump (16 * (Lq y).re - q) : ℂ) *
    (term p₀ q y - term p₀ q₀ y) with hS3fun
  set T0fun : ComplexSpace d → ℂ := fun y => term p₀ q₀ y with hT0fun
  -- smoothness of the three pieces on the ball
  have hT0an : AnalyticOnNhd ℂ T0fun B := (hterm p₀ hp₀S q₀ hq₀S).1
  have hT0sm : ContDiffOn ℝ (⊤ : ℕ∞) T0fun B := dbwDefect_contDiffOn_of_analytic hT0an
  have hS2sm : ContDiffOn ℝ (⊤ : ℕ∞) S2fun B := by
    have hSumS : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ p ∈ Finset.Icc (p₀ - 1) (p₀ + 2),
        (binBump (16 * (LQ y).re - p) : ℂ) * ∑ q ∈ Finset.Icc (q₀ - 1) (q₀ + 2),
          (binBump (16 * (Lq y).re - q) : ℂ) * (term p q y - term p₀ q y)) B := by
      apply ContDiffOn.sum
      intro p hp
      apply ContDiffOn.mul (dbwDefect_binBump_contDiffOn hLQr p)
      apply ContDiffOn.sum
      intro q hq
      exact ContDiffOn.mul (dbwDefect_binBump_contDiffOn hLqr q)
        ((dbwDefect_contDiffOn_of_analytic (hterm p hp q hq).1).sub
          (dbwDefect_contDiffOn_of_analytic (hterm p₀ hp₀S q hq).1))
    exact hSumS.congr fun y hy => hS2fin y hy
  have hS3sm : ContDiffOn ℝ (⊤ : ℕ∞) S3fun B := by
    have hSumS : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ q ∈ Finset.Icc (q₀ - 1) (q₀ + 2),
        (binBump (16 * (Lq y).re - q) : ℂ) * (term p₀ q y - term p₀ q₀ y)) B := by
      apply ContDiffOn.sum
      intro q hq
      exact ContDiffOn.mul (dbwDefect_binBump_contDiffOn hLqr q)
        ((dbwDefect_contDiffOn_of_analytic (hterm p₀ hp₀S q hq).1).sub hT0sm)
    exact hSumS.congr fun y hy => hS3fin y hy
  -- linearity of the defect and vanishing on the holomorphic piece
  have hEqOn : EqOn gfun (fun y => T0fun y + S2fun y + S3fun y) B :=
    fun y hy => hgEqpt y hy
  have hJg : ∀ v : List (ComplexDerivativeSlot d), complexIndependentJet v gfun x =
      complexIndependentJet v (fun y => T0fun y + S2fun y + S3fun y) x :=
    fun v => dbwDefect_jet_congr hBo hEqOn v hxB
  have hT0S2sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => T0fun y + S2fun y) B := hT0sm.add hS2sm
  have hA1 : ∀ v : List (ComplexDerivativeSlot d),
      complexIndependentJet v (fun y => T0fun y + S2fun y + S3fun y) x =
        complexIndependentJet v (fun y => T0fun y + S2fun y) x +
          complexIndependentJet v S3fun x :=
    fun v => dbwDefect_jet_add hBo hT0S2sm hS3sm v x hxB
  have hA2 : ∀ v : List (ComplexDerivativeSlot d),
      complexIndependentJet v (fun y => T0fun y + S2fun y) x =
        complexIndependentJet v T0fun x + complexIndependentJet v S2fun x :=
    fun v => dbwDefect_jet_add hBo hT0sm hS2sm v x hxB
  have hdefT : complexIndependentJet ((c, true) :: word) T0fun x =
      Complex.I * complexIndependentJet ((c, false) :: word) T0fun x :=
    dbwDefect_defect_analytic hBo hT0an hxB c word
  have hsplitJ : complexIndependentJet ((c, true) :: word) gfun x -
      Complex.I * complexIndependentJet ((c, false) :: word) gfun x =
      (complexIndependentJet ((c, true) :: word) S2fun x -
        Complex.I * complexIndependentJet ((c, false) :: word) S2fun x) +
      (complexIndependentJet ((c, true) :: word) S3fun x -
        Complex.I * complexIndependentJet ((c, false) :: word) S3fun x) := by
    rw [hJg, hJg, hA1, hA1, hA2, hA2, hdefT]
    ring
  -- bounds of the two correction pieces
  have hS2K := dbwDefect_defect_le S2fun x c word (C₁ * εQ * D ^ (N + 1))
    (hS2b ((c, true) :: word) (by simp only [List.length_cons]; omega))
    (hS2b ((c, false) :: word) (by simp only [List.length_cons]; omega))
  have hS3K := dbwDefect_defect_le S3fun x c word (C₂ * εq * D ^ (N + 1))
    (hS3b ((c, true) :: word) (by simp only [List.length_cons]; omega))
    (hS3b ((c, false) :: word) (by simp only [List.length_cons]; omega))
  -- the final constant
  have hX : 0 ≤ D ^ (N + 1) := pow_nonneg hD0 _
  have hC₁e : 0 ≤ C₁ := by linarith
  have hDpow : D ^ (N + 1) = (2 * (((N + 1 : ℕ) : ℝ) + 1)) ^ (N + 1) / ρ ^ (N + 1) := by
    rw [hDdef, div_pow]
  have key : 2 * (C₁ * εQ * D ^ (N + 1)) + 2 * (C₂ * εq * D ^ (N + 1)) ≤
      2 * (C₁ + C₂) * D ^ (N + 1) * (εQ + εq) := by
    nlinarith [mul_nonneg hX (mul_nonneg hC₁e hεq), mul_nonneg hX (mul_nonneg hC₂0 hεQ)]
  have eq2 : 2 * (C₁ + C₂) * D ^ (N + 1) * (εQ + εq) =
      2 * (C₁ + C₂) * (2 * (((N + 1 : ℕ) : ℝ) + 1)) ^ (N + 1) * (εQ + εq) / ρ ^ (N + 1) := by
    rw [hDpow]
    ring
  rw [hsplitJ]
  exact le_trans (norm_add_le _ _) (le_trans (add_le_add hS2K hS3K) (by linarith [key, eq2]))

end Hilbert16.AdditiveA
