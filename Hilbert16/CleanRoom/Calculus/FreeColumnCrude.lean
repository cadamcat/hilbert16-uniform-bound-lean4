import Hilbert16.CleanRoom.Calculus.CapGapColumn
import Hilbert16.CleanRoom.Calculus.FreeColumnDescent
import Hilbert16.PackageProofs.PathEstimates.Construction.CapVerticalBounds
import Hilbert16.PackageProofs.PathEstimates.Construction.CxCapAux
import Hilbert16.PackageProofs.PathEstimates.Construction.CxFree
import Hilbert16.PackageProofs.PathEstimates.Construction.CxGood
import Hilbert16.PackageProofs.PathEstimates.Construction.CxTower
import Hilbert16.PackageProofs.PathEstimates.Construction.EntireCap
import Hilbert16.PackageProofs.PathEstimates.Construction.EntireCapDefs
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCalc
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCap
import Hilbert16.PackageProofs.PathEstimates.Construction.RealClasses
import Hilbert16.PackageProofs.PathEstimates.Construction.TowerCompare
import Hilbert16.PackageProofs.PathEstimates.Construction.VertCalc
/-! # Finite jets of all orders of the free logarithms off the axis

Besides the two controlled vertical jets, a finite request reads jets of higher order of the
exponentials of the free logarithms, but only up to an exponential loss in the logarithm itself.
Such a bound follows from the free rules alone, in every order.
Source: `02-flags.tex:389–424,508–552`; `04-calculus.tex:46–57`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.PathEstimates

/-- A finite power of an exponential is absorbed in one exponential. -/
theorem crude_absorb {A K X : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hX : 1 ≤ X) (N : ℕ) :
    A * (1 + Real.exp (K * X)) ^ N ≤ Real.exp ((A + N * (K + 1)) * X) := by
  have X0 : 0 ≤ X := zero_le_one.trans hX
  have a : A ≤ Real.exp (A * X) := by
    have h1 := Real.add_one_le_exp (A * X)
    have h2 := le_mul_of_one_le_right hA hX
    linarith only [h1, h2]
  have b : 1 + Real.exp (K * X) ≤ Real.exp ((K + 1) * X) := by
    have h1 : 1 ≤ Real.exp (K * X) := Real.one_le_exp (mul_nonneg hK X0)
    have h2 : 2 ≤ Real.exp X := by have := Real.add_one_le_exp X; linarith only [this, hX]
    have h3 : Real.exp ((K + 1) * X) = Real.exp (K * X) * Real.exp X := by rw [← Real.exp_add]; ring_nf
    rw [h3]
    nlinarith only [h1, h2]
  calc _ ≤ Real.exp (A * X) * Real.exp ((K + 1) * X) ^ N :=
        mul_le_mul a (pow_le_pow_left₀ (by positivity) b N) (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf

/-- The jets of a capped gap in all orders, from its first real jet and any bound of the jets of
the child. Source: `02-flags.tex:305–322,426–447,519–552`. -/
theorem capGap_crude {Q : ℝ} (hQ : 1 ≤ Q) (p : ℕ) :
    ∃ floor : ℝ, 1 ≤ floor ∧
      ∀ {x₀ a τ : ℝ} {f : ℝ → ℝ} {u : ℝ}, 0 < x₀ → 0 < τ → Smooth f →
        floor ≤ capFun x₀ a τ f u → 8 ≤ deriv f u →
        |deriv (capFun x₀ a τ f) u| ≤ Q * capFun x₀ a τ f u * plog p (capFun x₀ a τ f u) →
        ∀ {ρ : ℝ} {G : ℝ → ℂ}, ρ * capFun x₀ a τ f u ≤ 8 → VSm G (Ioo (-ρ) ρ) →
          (∀ w ∈ Ioo (-ρ) ρ, ‖G w‖ ≤ 10) → (∀ w ∈ Ioo (-ρ) ρ, |(G w).re| ≤ 1 / 8) →
          (∀ w ∈ Ioo (-ρ) ρ, ‖G w‖ ≤ 2 * deriv f u * |w|) →
          ∀ (S : ℕ) (M : ℝ), 0 ≤ M → VJ S M G (Ioo (-ρ) ρ) →
          VJ S (capCoreConst S * (4 * capFun x₀ a τ f u) * (1 + capLambda S M) ^ S)
            (fun w => ((τ * Real.exp (f u) : ℝ) : ℂ) * Complex.exp (G w) *
              (1 - Complex.exp (-(((expGap x₀ a u : ℝ) : ℂ) * Complex.exp (Complex.I * w)) /
                (((τ * Real.exp (f u) : ℝ) : ℂ) * Complex.exp (G w))))) (Ioo (-ρ) ρ) := by
  let B := Q / capLoss
  have Bpos : 0 < B := div_pos (by linarith only [hQ]) capLoss_pos
  obtain ⟨cut, slow⟩ := eventually_plog_div_le B p (show (0 : ℝ) < 1 / 64 by norm_num)
  refine ⟨max 16 cut, (by norm_num : (1 : ℝ) ≤ 16).trans (le_max_left _ _), ?_⟩
  intro x₀ a τ f u hx hτ hf big rate jet1 ρ G short smooth near real lip S M Mn jets
  set g := capFun x₀ a τ f u
  set l := deriv f u
  set x := expGap x₀ a u
  set y := τ * Real.exp (f u)
  have xpos : 0 < x := expGap_pos hx a u
  have ypos : 0 < y := capValue_pos hτ u
  have g16 : 16 ≤ g := (le_max_left _ _).trans big
  have g1 : 1 ≤ g := by linarith only [g16]
  have gpos : 0 < g := by linarith only [g1]
  have pl : 1 ≤ plog p g := one_le_plog g1 p
  have half : min x y / 2 ≤ g := capFun_lower hx hτ u
  have U : IsOpen (Ioo (-ρ) ρ) := isOpen_Ioo
  have shape : (fun w : ℝ => ((y : ℝ) : ℂ) * Complex.exp (G w) *
      (1 - Complex.exp (-((x : ℂ) * Complex.exp (Complex.I * w)) / ((y : ℂ) * Complex.exp (G w))))) =
      fun w : ℝ => (y : ℂ) * Complex.exp (G w) *
        (1 - Complex.exp (-(((x : ℂ) * Complex.exp (Complex.I * w)) / ((y : ℂ) * Complex.exp (G w))))) := by
    funext w
    rw [neg_div]
  rw [shape]
  intro w hw t ht htS
  let X : ℝ → ℂ := vexp x 0
  have Xeq (w : ℝ) : X w = (x : ℂ) * Complex.exp (Complex.I * w) := by simp [X, vexp]
  have Xn (w : ℝ) : ‖X w‖ = x := by
    rw [show X = vexp x 0 from rfl, norm_vexp, Real.exp_zero, mul_one, abs_of_pos xpos]
  have Xj (s : ℕ) (w : ℝ) : ‖iteratedDeriv s X w‖ ≤ ‖X w‖ := by
    rw [show X = vexp x 0 from rfl, iteratedDeriv_vexp, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  have yne : (y : ℂ) ≠ 0 := by exact_mod_cast ypos.ne'
  have Ynorm : ‖(y : ℂ) * Complex.exp (G w)‖ = y * Real.exp (G w).re := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ypos, Complex.norm_exp]
  have sector : ‖(y : ℂ) * Complex.exp (G w)‖ ≤ 2 * ‖X w‖ →
      ‖X w / ((y : ℂ) * Complex.exp (G w))‖ / 2 ≤ (X w / ((y : ℂ) * Complex.exp (G w))).re := by
    intro against
    have high : capCut ≤ x / y := by
      rw [Ynorm, Xn] at against
      have low : Real.exp (-10) ≤ Real.exp (G w).re := by
        apply Real.exp_le_exp.mpr
        have := (Complex.abs_re_le_norm (G w)).trans (near w hw)
        linarith only [(abs_le.mp this).1]
      rw [le_div_iff₀ ypos]
      unfold capCut
      have := mul_le_mul_of_nonneg_left low ypos.le
      linarith only [this, against]
    have childRate : l ≤ B * plog p g := by
      have h := largeCap_rate (a := a) (J := Q * plog p g) hx hτ hf high (by linarith only [rate])
        (jet1.trans_eq (by ring))
      exact h.trans_eq (by ring)
    have tiny : l ≤ 1 / 64 * g := childRate.trans (slow g ((le_max_right _ _).trans big))
    have width : |w| * g ≤ 8 := by
      have : |w| ≤ ρ := (abs_lt.mpr hw).le
      exact (mul_le_mul_of_nonneg_right this gpos.le).trans short
    have quarter : ‖G w‖ ≤ 1 / 4 := by
      refine (lip w hw).trans ?_
      have := mul_le_mul_of_nonneg_right tiny (abs_nonneg w)
      nlinarith only [this, width]
    have hw1 : |w| ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left g16 (abs_nonneg w)
      linarith only [this, width]
    have value : X w / ((y : ℂ) * Complex.exp (G w)) = ((x / y : ℝ) : ℂ) * Complex.exp (Complex.I * w - G w) := by
      rw [Xeq, Complex.exp_sub]
      push_cast
      field_simp
    have q0 : 0 < x / y := div_pos xpos ypos
    rw [value, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q0, Complex.norm_exp,
      Complex.re_ofReal_mul, Complex.exp_re]
    have angle : |(Complex.I * (w : ℂ) - G w).im| ≤ 1 := by
      have im : (Complex.I * (w : ℂ) - G w).im = w - (G w).im := by simp
      rw [im]
      refine (abs_sub _ _).trans ?_
      linarith only [hw1, (Complex.abs_im_le_norm (G w)).trans quarter]
    have cosine := half_le_cos angle
    have := mul_le_mul_of_nonneg_left cosine
      (mul_nonneg q0.le (Real.exp_pos (Complex.I * (w : ℂ) - G w).re).le)
    linarith only [this]
  have core := entireCap_jets U yne (vexp_smooth x 0 _) smooth hw (S := S) Mn (fun s _ => Xj s w)
    (fun s hs hs2 => jets w hw s hs hs2) sector t ht htS
  have rewriteCap : (fun v : ℝ => (y : ℂ) * Complex.exp (G v) * (1 - Complex.exp (-(((x : ℂ) *
      Complex.exp (Complex.I * v)) / ((y : ℂ) * Complex.exp (G v)))))) =
      fun v => (y : ℂ) * Complex.exp (G v) * (1 - Complex.exp (-(vexp x 0 v / ((y : ℂ) * Complex.exp (G v))))) := by
    funext v
    rw [show vexp x 0 v = (x : ℂ) * Complex.exp (Complex.I * v) from Xeq v]
  rw [rewriteCap]
  refine core.trans ?_
  have Yn : ‖(y : ℂ) * Complex.exp (G w)‖ ≤ 2 * y := by
    rw [Ynorm, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ ypos.le
    exact (Real.exp_le_exp.mpr ((le_abs_self _).trans ((real w hw).trans (by norm_num : (1 : ℝ) / 8 ≤ 1 / 2)))).trans
      exp_half_le_two
  have size : min ‖vexp x 0 w‖ ‖(y : ℂ) * Complex.exp (G w)‖ ≤ 4 * g := by
    have : min ‖X w‖ ‖(y : ℂ) * Complex.exp (G w)‖ ≤ 2 * min x y := by
      rw [Xn]
      rcases le_total x y with h | h
      · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith only [xpos])
      · rw [min_eq_right h]; exact (min_le_right _ _).trans Yn
    exact this.trans (by linarith only [half])
  have lam1 : 1 ≤ capLambda S M := capLambda_one_le S Mn
  have lam0 : 0 ≤ capLambda S M := zero_le_one.trans lam1
  have ratio0 : 0 ≤ min 1 (‖vexp x 0 w‖ / ‖(y : ℂ) * Complex.exp (G w)‖) := le_min zero_le_one (by positivity)
  have base : 1 + min 1 (‖vexp x 0 w‖ / ‖(y : ℂ) * Complex.exp (G w)‖) * capLambda S M ≤ 1 + capLambda S M := by
    have h := mul_le_mul_of_nonneg_right (min_le_left 1 (‖vexp x 0 w‖ / ‖(y : ℂ) * Complex.exp (G w)‖)) lam0
    linarith only [h]
  have power : (1 + min 1 (‖vexp x 0 w‖ / ‖(y : ℂ) * Complex.exp (G w)‖) * capLambda S M) ^ t ≤
      (1 + capLambda S M) ^ S :=
    (pow_le_pow_left₀ (by positivity) base t).trans (pow_le_pow_right₀ (by linarith only [lam0]) htS)
  exact mul_le_mul (mul_le_mul_of_nonneg_left size (capCoreConst_nonneg S)) power (by positivity)
    (mul_nonneg (capCoreConst_nonneg S) (by linarith only [gpos]))

/-- The levels of a controlled exponential tower stay near their real values on short segments.
Source: `02-flags.tex:449–465,521–530`. -/
theorem tower_below {K : ℝ} (hK : 0 ≤ K) (q n : ℕ) :
    ∃ floor : ℝ, ∀ {f ρ : ℝ} {g : ℝ → ℂ}, 1 ≤ f → floor ≤ f → 0 < ρ →
      VSm g (Ioo (-ρ) ρ) → VJ 2 (K * f * plog q f) g (Ioo (-ρ) ρ) → g 0 = f →
      (∀ w ∈ Ioo (-ρ) ρ, |w| * (Real.exp^[n]) (2 * f) ≤ 8) →
      ∀ s < n, ∀ w ∈ Ioo (-ρ) ρ, ((Complex.exp^[s]) (2 * g w)).re ≤ (Real.exp^[s]) (2 * f) + 1 := by
  have thresholds : ∀ s : ℕ, ∃ T₀ : ℝ, ∀ f, T₀ ≤ f → 32 * 8 * ((clevelConst 2 s (K, q)).1 * f *
      plog (clevelConst 2 s (K, q)).2 f) ≤ Real.exp (3 / 4 * f) :=
    fun s => eventually_cap_threshold 8 _ _
  choose cut slow using thresholds
  refine ⟨∑ s ∈ Finset.range n, |cut s|, ?_⟩
  intro f ρ g f1 floor ρpos smooth jets real short
  have U : IsOpen (Ioo (-ρ) ρ) := isOpen_Ioo
  have zero : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith only [ρpos], ρpos⟩
  have doubled : VSm (fun w => 2 * g w) (Ioo (-ρ) ρ) := smooth.const_mul 2
  have doubledJets : VJ 2 (K * (2 * f) * plog q (2 * f)) (fun w => 2 * g w) (Ioo (-ρ) ρ) := by
    refine (jets.const_mul U smooth 2).mono ?_
    have hp := plog_mono f1 (show f ≤ 2 * f by linarith only [f1]) q
    calc ‖(2 : ℂ)‖ * (K * f * plog q f) = K * (2 * f) * plog q f := by
          rw [show ‖(2 : ℂ)‖ = 2 by norm_num]; ring
      _ ≤ K * (2 * f) * plog q (2 * f) := mul_le_mul_of_nonneg_left hp (by positivity)
  have doubledReal : (fun w => 2 * g w) 0 = ((2 * f : ℝ) : ℂ) := by
    change 2 * g 0 = _
    rw [real]; push_cast; ring
  have levels : ∀ s < n, (8 : ℝ) * ((clevelConst 2 s (K, q)).1 * (Real.exp^[s]) (2 * f) *
      plog (clevelConst 2 s (K, q)).2 ((Real.exp^[s]) (2 * f))) ≤ Real.exp ((Real.exp^[s]) (2 * f)) := by
    intro s hs
    set R := (Real.exp^[s]) (2 * f)
    have hR : 2 * f ≤ R := exp_iter_ge _ s
    have R1 : 1 ≤ R := by linarith only [hR, f1]
    have above : cut s ≤ R := by
      have single := Finset.single_le_sum (f := fun s => |cut s|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hs)
      have self := le_abs_self (cut s)
      change |cut s| ≤ _ at single
      linarith only [single, self, floor, hR, f1]
    have base := slow s R above
    have nonneg : 0 ≤ (clevelConst 2 s (K, q)).1 * R * plog (clevelConst 2 s (K, q)).2 R := by
      have := clevelConst_nonneg 2 s (P := q) hK
      have := plog_nonneg R1 (clevelConst 2 s (K, q)).2
      positivity
    have grow : Real.exp (3 / 4 * R) ≤ Real.exp R := Real.exp_le_exp.2 (by linarith only [R1])
    linarith only [base, nonneg, grow]
  have level := clevel_bounds (by norm_num : 1 ≤ 2) doubled (by linarith only [f1] : (1 : ℝ) ≤ 2 * f) hK
    doubledJets doubledReal zero short levels
  exact fun s hs => (level s hs.le).2 hs

#print axioms capGap_crude
#print axioms tower_below

end Hilbert16.CleanRoom
