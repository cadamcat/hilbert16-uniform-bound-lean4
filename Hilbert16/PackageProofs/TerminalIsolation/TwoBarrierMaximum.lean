import Hilbert16.PackageProofs.TerminalIsolation.SubexponentialMaximum
/-!
The logarithmic maximum principle on a good-contour domain with the infinity
barrier `δ Re (Z e^{a₀ s})` and the left barrier `C₀ e^{(3/2) f_b} Re (Z^{-1/2})`,
for a holomorphic coordinate `Z = exp L` with `|Im L| < π/2`.
Source: 03-separation.tex:460–478.
-/

open Set Filter
open scoped Topology

namespace Hilbert16.PackageProofs.TerminalIsolation

/- Proof sketch. Put `Φ w := ((4 * A * Real.exp (3/2 * fb) : ℝ) : ℂ) * Complex.exp (-(1/2 : ℂ) * L w)`
and `g w := h w * Complex.exp (-(Λ : ℂ) - Φ w)`, `P w := Z w * Complex.exp ((a₀ : ℂ) * w)`.
`(Φ w).re = 4 A e^{(3/2) fb} e^{-(L w).re / 2} cos ((L w).im / 2) ≥ 0` since
`|(L w).im / 2| < π/4`. Apply `norm_le_of_subexponential_of_holomorphic_barrier`
to `g`, `P`, `C = 1`:
* `DiffContOnCl` from `hh`, `hL`, `hZ` (`exp`, products, constants).
* frontier: in the first case `‖g‖ ≤ e^Λ e^{-Λ} e^{-Re Φ} ≤ 1`; in the second
  (`w.re = ub`), `(L w).re ≤ fb + 1`, `e^{-1/2} ≥ 1/2` and `cos ((L w).im/2) ≥ 1/2`
  give `Re Φ w ≥ A e^{fb}`, so `‖g‖ ≤ 1`.
* `hpos`, `hproper` from `htilt`, `hre`, `him` (`‖w‖ ≤ |w.re| + B`, `w.re ≥ ub`).
* growth: `‖g‖ ≤ ‖h‖ ≤ exp (K (Z w).re + c)`; for `e^{a₀ w.re} ≥ 2K/ε`,
  `K (Z w).re ≤ ε (P w).re` by `htilt`; otherwise `w.re ≤ U_ε` and
  `(Z w).re ≤ ‖Z w‖ = e^{(L w).re} ≤ e^{f U_ε + 1}` by `hX` and `hmono`.
Then `‖g z‖ ≤ 1` gives the claim, since `‖exp (-Λ - Φ z)‖ = e^{-Λ - Re Φ z}` and
`Re Φ z ≤ 4 A e^{(3/2) fb} e^{-(L z).re/2}`. -/
/-- The two-barrier maximum principle in a holomorphic logarithmic coordinate. -/
theorem norm_le_of_two_barriers {U : Set ℂ} {h Z L : ℂ → ℂ} {f : ℝ → ℝ}
    {ub fb Λ A K c a₀ B : ℝ}
    (hh : DiffContOnCl ℂ h U) (hZ : DiffContOnCl ℂ Z U) (hL : DiffContOnCl ℂ L U)
    (hΛ : 0 ≤ Λ) (hA : 0 ≤ A) (hK : 0 ≤ K) (ha₀ : 0 < a₀)
    (hclosure : ∀ w ∈ closure U, ub ≤ w.re)
    (hlift : ∀ w ∈ closure U, Complex.exp (L w) = Z w)
    (hangle : ∀ w ∈ closure U, |(L w).im| < Real.pi / 2)
    (hX : ∀ w ∈ closure U, |(L w).re - f w.re| ≤ 1)
    (hmono : MonotoneOn f (Ici ub)) (hfb : f ub = fb)
    (htilt : ∀ w ∈ closure U,
      Real.exp (a₀ * w.re) / 2 * (Z w).re ≤ (Z w * Complex.exp ((a₀ : ℂ) * w)).re)
    (hre : ∀ w ∈ closure U, 1 ≤ (Z w).re)
    (him : ∀ w ∈ closure U, |w.im| ≤ B)
    (hgrowth : ∀ w ∈ closure U, ‖h w‖ ≤ Real.exp (K * (Z w).re + c))
    (hfront : ∀ w ∈ frontier U, ‖h w‖ ≤ Real.exp Λ ∨
      (w.re = ub ∧ ‖h w‖ ≤ Real.exp (A * Real.exp fb)))
    {z : ℂ} (hz : z ∈ U) :
    ‖h z‖ ≤ Real.exp (Λ + 4 * A * Real.exp (3 / 2 * fb) * Real.exp (-(L z).re / 2)) := by
  let Φ : ℂ → ℂ := fun w =>
    ((4 * A * Real.exp (3 / 2 * fb) : ℝ) : ℂ) *
      Complex.exp (((-(1 / 2 : ℝ)) : ℂ) * L w)
  let g : ℂ → ℂ := fun w => Complex.exp (-(Λ : ℂ) - Φ w) * h w
  let P : ℂ → ℂ := fun w => Z w * Complex.exp ((a₀ : ℂ) * w)
  have hId : DiffContOnCl ℂ (fun w : ℂ => w) U := by
    exact ⟨fun w hw => differentiableAt_id.differentiableWithinAt,
      continuousOn_id⟩
  have hcosHalf : ∀ x : ℝ, |x| < Real.pi / 4 →
      (1 : ℝ) / 2 ≤ Real.cos x := by
    intro x hx
    rw [← Real.cos_abs]
    have hmono := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x)
      (by linarith [Real.pi_pos]) hx.le
    rw [Real.cos_pi_div_four] at hmono
    have hsquare : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt : 1 ≤ Real.sqrt 2 := by
      have hnonneg := Real.sqrt_nonneg 2
      nlinarith
    nlinarith
  have hΦ : DiffContOnCl ℂ Φ U := by
    dsimp [Φ]
    exact (Complex.differentiable_exp.comp_diffContOnCl
      (hL.const_smul (((-(1 / 2 : ℝ)) : ℂ)))).const_smul
        ((4 * A * Real.exp (3 / 2 * fb) : ℝ) : ℂ)
  have hg : DiffContOnCl ℂ g U := by
    dsimp [g]
    let e := Complex.differentiable_exp.comp_diffContOnCl
      (hΦ.const_sub (-(Λ : ℂ)))
    exact ⟨e.differentiableOn.mul hh.differentiableOn,
      e.continuousOn.mul hh.continuousOn⟩
  have hP : DiffContOnCl ℂ P U := by
    dsimp [P]
    let e := Complex.differentiable_exp.comp_diffContOnCl
      (hId.const_smul (a₀ : ℂ))
    exact ⟨hZ.differentiableOn.mul e.differentiableOn,
      hZ.continuousOn.mul e.continuousOn⟩
  have hnorm : ∀ w : ℂ, ‖g w‖ = ‖h w‖ * Real.exp (-Λ - (Φ w).re) := by
    intro w
    simp [g, Complex.norm_exp, Complex.sub_re, Complex.neg_re, mul_comm]
  have hΦre (w : ℂ) :
      (Φ w).re = 4 * A * Real.exp (3 / 2 * fb) *
        Real.exp (-(L w).re / 2) * Real.cos ((L w).im / 2) := by
    calc
      (Φ w).re =
          ((4 * A * Real.exp (3 / 2 * fb) : ℝ) : ℂ).re *
            (Complex.exp (((-(1 / 2 : ℝ)) : ℂ) * L w)).re := by
              dsimp [Φ]
              rw [Complex.mul_re]
              simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      _ = 4 * A * Real.exp (3 / 2 * fb) *
          Real.exp (-(L w).re / 2) * Real.cos ((L w).im / 2) := by
            rw [Complex.exp_re]
            simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re,
              Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
              neg_zero, zero_mul, sub_zero, add_zero]
            rw [show (-(1 / 2 : ℝ)) * (L w).re = -(L w).re / 2 by ring]
            rw [show (-(1 / 2 : ℝ)) * (L w).im = -((L w).im / 2) by ring]
            rw [Real.cos_neg]
            ring
  have hΦnonneg : ∀ w ∈ closure U, 0 ≤ (Φ w).re := by
    intro w hw
    rw [hΦre]
    have hy : |(L w).im / 2| < Real.pi / 4 := by
      calc
        |(L w).im / 2| = |(L w).im| / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ < (Real.pi / 2) / 2 :=
          div_lt_div_of_pos_right (hangle w hw) (by norm_num)
        _ = Real.pi / 4 := by ring
    have hcos := hcosHalf ((L w).im / 2) hy
    positivity
  have hExpHalf : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
    norm_num at h ⊢
    exact h
  have hΦleft : ∀ w ∈ frontier U,
      w.re = ub → A * Real.exp fb ≤ (Φ w).re := by
    intro w hw hwre
    have hwcl := frontier_subset_closure hw
    have hXw := abs_le.mp (hX w hwcl)
    rw [hwre, hfb] at hXw
    have hLlower : fb - 1 ≤ (L w).re := by linarith
    have hy : |(L w).im / 2| < Real.pi / 4 := by
      calc
        |(L w).im / 2| = |(L w).im| / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ < (Real.pi / 2) / 2 :=
          div_lt_div_of_pos_right (hangle w hwcl) (by norm_num)
        _ = Real.pi / 4 := by ring
    have hcos := hcosHalf ((L w).im / 2) hy
    have hexp : Real.exp (fb - 1 / 2) ≤
        Real.exp (3 / 2 * fb) * Real.exp (-(L w).re / 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    have hbase : Real.exp fb / 2 ≤ Real.exp (fb - 1 / 2) := by
      rw [show fb - 1 / 2 = fb + -(1 / 2 : ℝ) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left
        (by norm_num at hExpHalf ⊢; exact hExpHalf) (Real.exp_pos fb).le
    have hfactor : Real.exp (fb - 1 / 2) / 2 ≤
        Real.exp (3 / 2 * fb) * Real.exp (-(L w).re / 2) *
          Real.cos ((L w).im / 2) := by
      calc
        Real.exp (fb - 1 / 2) / 2 =
            Real.exp (fb - 1 / 2) * (1 / 2 : ℝ) := by ring
        _ ≤ Real.exp (fb - 1 / 2) * Real.cos ((L w).im / 2) :=
          mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le
        _ ≤ Real.exp (3 / 2 * fb) * Real.exp (-(L w).re / 2) *
            Real.cos ((L w).im / 2) := by
          exact mul_le_mul_of_nonneg_right hexp (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hfactor (by positivity : 0 ≤ 4 * A)
    rw [show 4 * A * (Real.exp (fb - 1 / 2) / 2) =
      2 * A * Real.exp (fb - 1 / 2) by ring] at hmul
    have hmul' : A * Real.exp fb ≤ 2 * A * Real.exp (fb - 1 / 2) := by
      have := mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ 2 * A)
      nlinarith
    calc
      A * Real.exp fb ≤ 2 * A * Real.exp (fb - 1 / 2) := hmul'
      _ ≤ 4 * A * Real.exp (3 / 2 * fb) * Real.exp (-(L w).re / 2) *
          Real.cos ((L w).im / 2) := by
            calc
              2 * A * Real.exp (fb - 1 / 2) ≤
                  4 * A * (Real.exp (3 / 2 * fb) * Real.exp (-(L w).re / 2) *
                    Real.cos ((L w).im / 2)) := hmul
              _ = 4 * A * Real.exp (3 / 2 * fb) * Real.exp (-(L w).re / 2) *
                  Real.cos ((L w).im / 2) := by ring
      _ = (Φ w).re := (hΦre w).symm
  have hfrontg : ∀ w ∈ frontier U, ‖g w‖ ≤ 1 := by
    intro w hw
    rcases hfront w hw with htop | ⟨hwre, hleft⟩
    · rw [hnorm]
      have hphinn := hΦnonneg w (frontier_subset_closure hw)
      calc
        ‖h w‖ * Real.exp (-Λ - (Φ w).re) ≤
            Real.exp Λ * Real.exp (-Λ - (Φ w).re) :=
          mul_le_mul_of_nonneg_right htop (Real.exp_pos _).le
        _ = Real.exp (-(Φ w).re) := by
          rw [← Real.exp_add]
          congr 1
          ring
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    · rw [hnorm]
      have hΦw := hΦleft w hw hwre
      have hfactor : Real.exp (-Λ - (Φ w).re) ≤
          Real.exp (-(Λ + A * Real.exp fb)) :=
        Real.exp_le_exp.mpr (by linarith)
      calc
        ‖h w‖ * Real.exp (-Λ - (Φ w).re) ≤
            Real.exp (A * Real.exp fb) * Real.exp (-Λ - (Φ w).re) :=
          mul_le_mul_of_nonneg_right hleft (Real.exp_pos _).le
        _ ≤ Real.exp (A * Real.exp fb) *
            Real.exp (-(Λ + A * Real.exp fb)) :=
          mul_le_mul_of_nonneg_left hfactor (Real.exp_pos _).le
        _ = Real.exp (-Λ) := by
          rw [← Real.exp_add]
          congr 1
          ring
        _ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hΛ)
  have hPnonneg : ∀ w ∈ closure U, 0 ≤ (P w).re := by
    intro w hw
    have hu := hclosure w hw
    have hZre := hre w hw
    have htilt' := htilt w hw
    have he : 0 ≤ Real.exp (a₀ * w.re) / 2 := by positivity
    have hbase : 0 ≤ Real.exp (a₀ * w.re) / 2 * (Z w).re :=
      mul_nonneg he (by linarith)
    dsimp [P]
    linarith
  have hPtilt : ∀ w ∈ closure U,
      Real.exp (a₀ * w.re) / 2 ≤ (P w).re := by
    intro w hw
    have hZre := hre w hw
    have he : 0 ≤ Real.exp (a₀ * w.re) / 2 := by positivity
    have htilt' := htilt w hw
    have h := mul_le_mul_of_nonneg_left hZre he
    dsimp [P]
    linarith
  have hPproper : ∀ D : ℝ, ∃ R : ℝ,
      ∀ w ∈ closure U, R ≤ ‖w‖ → D ≤ (P w).re := by
    intro D
    let T := Real.log (2 * max D 1) / a₀
    refine ⟨T + 2 * |ub| + B, ?_⟩
    intro w hw hR
    have hu := hclosure w hw
    have himw := him w hw
    have huabs : |w.re| ≤ w.re + 2 * |ub| := by
      apply abs_le.mpr
      constructor
      · have hneg : -w.re ≤ |ub| := by
          linarith [neg_le_abs ub]
        nlinarith
      · nlinarith [abs_nonneg ub]
    have hnormw : ‖w‖ ≤ w.re + 2 * |ub| + B := by
      calc
        ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ ≤ w.re + 2 * |ub| + B := by linarith
    have hTu : T ≤ w.re := by
      dsimp [T]
      linarith
    have hlog : Real.log (2 * max D 1) ≤ a₀ * w.re := by
      have hTu' : Real.log (2 * max D 1) / a₀ ≤ w.re := by
        simpa [T] using hTu
      have htmp := (div_le_iff₀ ha₀).mp hTu'
      nlinarith [htmp]
    have hexp : 2 * max D 1 ≤ Real.exp (a₀ * w.re) := by
      calc
        2 * max D 1 = Real.exp (Real.log (2 * max D 1)) := by
          rw [Real.exp_log (by positivity)]
        _ ≤ Real.exp (a₀ * w.re) := Real.exp_le_exp.mpr hlog
    have hdiv : max D 1 ≤ Real.exp (a₀ * w.re) / 2 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      linarith
    exact (le_trans (le_max_left D 1) (le_trans hdiv (hPtilt w hw)))
  have hgrowthG : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧
      ∀ w ∈ closure U, ‖g w‖ ≤ M * Real.exp (ε * (P w).re) := by
    intro ε hε
    let T := max ub (Real.log (1 + 2 * K / ε) / a₀)
    let M := Real.exp (c + K * Real.exp (f T + 1))
    refine ⟨M, (Real.exp_pos _).le, ?_⟩
    intro w hw
    have hu := hclosure w hw
    have hZre := hre w hw
    have hPnn := hPnonneg w hw
    have hΦnn := hΦnonneg w hw
    have hweight : Real.exp (-Λ - (Φ w).re) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have hg_le_h : ‖g w‖ ≤ ‖h w‖ := by
      rw [hnorm]
      calc
        ‖h w‖ * Real.exp (-Λ - (Φ w).re) ≤ ‖h w‖ * 1 :=
          mul_le_mul_of_nonneg_left hweight (norm_nonneg _)
        _ = ‖h w‖ := by ring
    have hexpbound := hgrowth w hw
    have hXupper : (L w).re ≤ f w.re + 1 := by
      have hx := abs_le.mp (hX w hw)
      linarith
    have hexponent : K * (Z w).re + c ≤
        c + K * Real.exp (f T + 1) + ε * (P w).re := by
      by_cases hlarge : 1 + 2 * K / ε ≤ Real.exp (a₀ * w.re)
      · have hratio : 2 * K / ε ≤ Real.exp (a₀ * w.re) := by linarith
        have hKupper : K ≤ ε * (Real.exp (a₀ * w.re) / 2) := by
          have hmul := (div_le_iff₀ hε).mp hratio
          nlinarith
        have hKZ := mul_le_mul_of_nonneg_right hKupper (by linarith : 0 ≤ (Z w).re)
        calc
          K * (Z w).re + c ≤
              ε * (Real.exp (a₀ * w.re) / 2 * (Z w).re) + c := by
            nlinarith [hKZ]
          _ ≤ ε * (P w).re + c := by
            nlinarith [mul_le_mul_of_nonneg_left (htilt w hw) hε.le]
          _ ≤ c + K * Real.exp (f T + 1) + ε * (P w).re := by
            nlinarith [mul_nonneg hK (Real.exp_pos (f T + 1)).le]
      · have hsmall : Real.exp (a₀ * w.re) < 1 + 2 * K / ε := lt_of_not_ge hlarge
        have hlog : a₀ * w.re < Real.log (1 + 2 * K / ε) := by
          have hpos : 0 < 1 + 2 * K / ε := by positivity
          have hh : Real.exp (a₀ * w.re) <
              Real.exp (Real.log (1 + 2 * K / ε)) := by
            rwa [Real.exp_log hpos]
          exact Real.exp_lt_exp.mp hh
        have hwT : w.re ≤ T := by
          have hcut : w.re < Real.log (1 + 2 * K / ε) / a₀ := by
            apply (lt_div_iff₀ ha₀).2
            nlinarith
          dsimp [T]
          exact le_trans hcut.le (le_max_right _ _)
        have hfT : f w.re ≤ f T :=
          hmono (Set.mem_Ici.mpr hu) (Set.mem_Ici.mpr (le_max_left _ _)) hwT
        have hZbound : (Z w).re ≤ Real.exp (f T + 1) := by
          calc
            (Z w).re ≤ ‖Z w‖ := Complex.re_le_norm _
            _ = Real.exp (L w).re := by rw [← hlift w hw, Complex.norm_exp]
            _ ≤ Real.exp (f T + 1) := by
              apply Real.exp_le_exp.mpr
              linarith [hXupper, hfT]
        have hKZ : K * (Z w).re ≤ K * Real.exp (f T + 1) :=
          mul_le_mul_of_nonneg_left hZbound hK
        nlinarith [hKZ, hPnn]
    calc
      ‖g w‖ ≤ ‖h w‖ := hg_le_h
      _ ≤ Real.exp (K * (Z w).re + c) := hexpbound
      _ ≤ Real.exp (c + K * Real.exp (f T + 1) + ε * (P w).re) :=
        Real.exp_le_exp.mpr hexponent
      _ = M * Real.exp (ε * (P w).re) := by
        simp [M, Real.exp_add]
  have hmax := norm_le_of_subexponential_of_holomorphic_barrier
    hg hP (by norm_num : (0 : ℝ) ≤ 1) hgrowthG hfrontg hPnonneg hPproper hz
  have hmax' : ‖h z‖ * Real.exp (-Λ - (Φ z).re) ≤ 1 := by
    simpa only [hnorm z] using hmax
  have hresult : ‖h z‖ ≤ Real.exp (Λ + (Φ z).re) := by
    have hcancel : Real.exp (-Λ - (Φ z).re) * Real.exp (Λ + (Φ z).re) = 1 := by
      rw [← Real.exp_add]
      rw [show -Λ - (Φ z).re + (Λ + (Φ z).re) = 0 by ring, Real.exp_zero]
    have hmul := mul_le_mul_of_nonneg_right hmax'
      (Real.exp_pos (Λ + (Φ z).re)).le
    calc
      ‖h z‖ = ‖h z‖ *
          (Real.exp (-Λ - (Φ z).re) * Real.exp (Λ + (Φ z).re)) := by
            rw [hcancel, mul_one]
      _ = (‖h z‖ * Real.exp (-Λ - (Φ z).re)) * Real.exp (Λ + (Φ z).re) := by ring
      _ ≤ 1 * Real.exp (Λ + (Φ z).re) := hmul
      _ = Real.exp (Λ + (Φ z).re) := by ring
  have hΦupper : (Φ z).re ≤
      4 * A * Real.exp (3 / 2 * fb) * Real.exp (-(L z).re / 2) := by
    rw [hΦre]
    have hcos := Real.cos_le_one ((L z).im / 2)
    have hcoef : 0 ≤ 4 * A * Real.exp (3 / 2 * fb) * Real.exp (-(L z).re / 2) :=
      by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcos hcoef]
  exact hresult.trans (Real.exp_le_exp.mpr (by linarith [hΦupper]))

end Hilbert16.PackageProofs.TerminalIsolation
