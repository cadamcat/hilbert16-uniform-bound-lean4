import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.CapGapColumn
import Hilbert16.CleanRoom.Calculus.PreparedCapNativeFormula
import Hilbert16.CleanRoom.Calculus.PreparedEntireFreePath
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.PackageProofs.PathEstimates.Construction.CapVerticalBounds
import Hilbert16.PackageProofs.PathEstimates.Construction.CxBoundary
import Hilbert16.PackageProofs.PathEstimates.Construction.CxDerived
import Hilbert16.PackageProofs.PathEstimates.Construction.CxGood
import Hilbert16.PackageProofs.PathEstimates.Construction.CxTower
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCalc
import Hilbert16.PackageProofs.PathEstimates.Construction.TowerCompare
import Hilbert16.PackageProofs.PathEstimates.Construction.VertCalc
/-! # Two vertical jets of the free logarithms at one column

Every free path that follows the global continuation rules has, at a column where its real
data are regular, two vertical jets of polylogarithmic size on the angular segment of each
free node. The descent uses the real floors, the order of the rates and the two real jets of
the gaps between adjacent free nodes; the tunings of the caps, the anchors and the fixed
backstep of the rules do not enter.
Source: `02-flags.tex:288–336,389–404,426–552`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.PathEstimates

theorem polylog_mono {K K' f : ℝ} {q q' : ℕ} (hK : 0 ≤ K) (le : K ≤ K') (pow : q ≤ q') (hf : 1 ≤ f) :
    K * f * plog q f ≤ K' * f * plog q' f :=
  mul_le_mul (mul_le_mul_of_nonneg_right le (by linarith only [hf])) (plog_mono_pow hf pow)
    (plog_nonneg hf _) (mul_nonneg (hK.trans le) (by linarith only [hf]))

/-- The square of an iterated exponential of a controlled logarithm.
Source: `02-flags.tex:449–465,521–530`. -/
theorem tower_vertical {K : ℝ} (hK : 0 ≤ K) (q : ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ (K' : ℝ) (q' : ℕ) (floor : ℝ), 0 ≤ K' ∧ ∀ {f ρ : ℝ} {g : ℝ → ℂ}, 1 ≤ f → floor ≤ f → 0 < ρ →
      VSm g (Ioo (-ρ) ρ) → VJ 2 (K * f * plog q f) g (Ioo (-ρ) ρ) → g 0 = f →
      (∀ w ∈ Ioo (-ρ) ρ, |w| * (Real.exp^[n]) (2 * f) ≤ 8) →
      VJ 2 (K' * (Real.exp^[n]) (2 * f) ^ 2 * plog q' ((Real.exp^[n]) (2 * f)))
        (fun w => (Complex.exp^[n]) (2 * g w) ^ 2) (Ioo (-ρ) ρ) := by
  have thresholds : ∀ s : ℕ, ∃ T₀ : ℝ, ∀ f, T₀ ≤ f → 32 * 8 * ((clevelConst 2 s (K, q)).1 * f *
      plog (clevelConst 2 s (K, q)).2 f) ≤ Real.exp (3 / 4 * f) :=
    fun s => eventually_cap_threshold 8 _ _
  choose cut slow using thresholds
  set c := clevelConst 2 n (K, q) with hc
  have c0 : 0 ≤ c.1 := clevelConst_nonneg 2 n hK
  refine ⟨2 ^ 2 * (c.1 + Real.exp 1) ^ 2, c.2 + c.2, ∑ s ∈ Finset.range n, |cut s|, by positivity, ?_⟩
  intro f ρ g f1 floor ρpos smooth jets real short
  set T := (Real.exp^[n]) (2 * f)
  have T2 : 2 * f ≤ T := exp_iter_ge (2 * f) n
  have T1 : 1 ≤ T := by linarith only [T2, f1]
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
  have top : VJ 2 (c.1 * T * plog c.2 T) (fun w => (Complex.exp^[n]) (2 * g w)) (Ioo (-ρ) ρ) := (level n le_rfl).1
  have below := (level (n - 1) (by omega)).2 (by omega)
  have topSmooth : VSm (fun w => (Complex.exp^[n]) (2 * g w)) (Ioo (-ρ) ρ) := doubled.cexp_iterate n
  have size : ∀ w ∈ Ioo (-ρ) ρ, ‖(Complex.exp^[n]) (2 * g w)‖ ≤ Real.exp 1 * T := by
    intro w hw
    rw [cexp_iterate_pred hn, Complex.norm_exp]
    have e1 : T = Real.exp ((Real.exp^[n - 1]) (2 * f)) := rexp_iterate_pred hn _
    rw [e1, ← Real.exp_add, add_comm 1]
    exact Real.exp_le_exp.2 (below w hw)
  have pl : 1 ≤ plog c.2 T := one_le_plog T1 _
  have M0 : 0 ≤ c.1 * T * plog c.2 T := by positivity
  have square := top.mul U top topSmooth topSmooth size size M0 M0
  have shape : (fun w => (Complex.exp^[n]) (2 * g w) ^ 2) =
      fun w => (Complex.exp^[n]) (2 * g w) * (Complex.exp^[n]) (2 * g w) := funext fun w => sq _
  rw [shape]
  refine square.mono ?_
  have sum : c.1 * T * plog c.2 T + Real.exp 1 * T ≤ (c.1 + Real.exp 1) * T * plog c.2 T := by
    have : Real.exp 1 * T ≤ Real.exp 1 * T * plog c.2 T := le_mul_of_one_le_right (by positivity) pl
    linarith only [this]
  have both := mul_self_le_mul_self (by positivity) sum
  rw [plog_add]
  linarith only [both]

/-- The closeness of a controlled vertical trace to its real data on a segment of length at
most `8 / Λ`. Source: `02-flags.tex:389–404`. -/
theorem trace_close {g : ℝ → ℂ} {f L K ρ : ℝ} {q : ℕ} (hK : 0 ≤ K) (hf : 1 ≤ f) (rate : f / 2 ≤ L)
    (slow : (4 * (8 + 1) ^ 2 * K + 1) * plog q f ≤ 1 / 8 * f) (ρpos : 0 < ρ) (short : ρ ≤ 8 / L)
    (smooth : VSm g (Ioo (-ρ) ρ)) (jets : VJ 2 (K * f * plog q f) g (Ioo (-ρ) ρ))
    (value : g 0 = f) (first : deriv g 0 = Complex.I * L) :
    ∀ w ∈ Ioo (-ρ) ρ, |(g w).re - f| ≤ 1 / 8 ∧ ‖deriv g w - Complex.I * L‖ ≤ 1 / 8 * L ∧
      ‖g w - f‖ ≤ 9 / 8 * L * |w| ∧ ‖g w - f‖ ≤ 9 ∧ ‖iteratedDeriv 1 g w‖ ≤ 2 * L ∧
      ‖iteratedDeriv 2 g w‖ ≤ L ^ 2 := by
  have Lpos : 0 < L := by linarith only [hf, rate]
  have pl := one_le_plog hf q
  have bound (w : ℝ) (hw : w ∈ Ioo (-ρ) ρ) :
      |(g w).re - f| ≤ 1 / 8 ∧ ‖deriv g w - Complex.I * L‖ ≤ 1 / 8 * L := by
    obtain ⟨re, _, der⟩ := taylor_consequences le_rfl smooth jets value first hw
    obtain ⟨a, b⟩ := close_arith hK hf pl rate (by norm_num : (0 : ℝ) ≤ 8) ((abs_lt.mpr hw).le.trans short) slow
      (by norm_num : (0 : ℝ) ≤ 1 / 8)
    exact ⟨re.trans a, der.trans b⟩
  have derivative (w : ℝ) (hw : w ∈ Ioo (-ρ) ρ) : ‖deriv g w‖ ≤ 9 / 8 * L := by
    have tri := norm_add_le (deriv g w - Complex.I * L) (Complex.I * L)
    rw [sub_add_cancel, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Lpos] at tri
    linarith only [tri, (bound w hw).2]
  intro w hw
  have zero : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith only [ρpos], ρpos⟩
  have moved : ‖g w - f‖ ≤ 9 / 8 * L * |w| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x hx => ((smooth.contDiffAt isOpen_Ioo hx 1).differentiableAt (by norm_num))) derivative
      (convex_Ioo _ _) zero hw
    rw [value, sub_zero, Real.norm_eq_abs] at h
    exact h
  refine ⟨(bound w hw).1, (bound w hw).2, moved, moved.trans ?_, ?_, ?_⟩
  · have short : |w| ≤ 8 / L := (abs_lt.mpr hw).le.trans short
    calc
      _ ≤ 9 / 8 * L * (8 / L) := mul_le_mul_of_nonneg_left short (by positivity)
      _ = 9 := by field_simp
  · rw [iteratedDeriv_one]
    linarith only [derivative w hw, Lpos]
  · refine (jets w hw 2 (by norm_num) le_rfl).trans ?_
    have small : K * plog q f ≤ 1 / 8 * f := by nlinarith only [slow, mul_nonneg hK (zero_le_one.trans pl), pl]
    have h := mul_le_mul_of_nonneg_left small (by linarith only [hf] : 0 ≤ f)
    nlinarith only [h, rate, hf]

variable {m k : ℕ} {F : FlagSignature m k}

/-- The vertical trace of a free logarithm at a column. -/
def freeTrace (P : FreePath F) (u : ℝ) (l : Fin k) : ℝ → ℂ := fun w => P.freeLog ((u : ℂ) + Complex.I * w) l

/-- The angular segment of a node at a column. -/
def nodeSegment (P : FreePath F) (u : ℝ) (i : Fin m) : Set ℝ := Ioo (-(8 / P.rate i u)) (8 / P.rate i u)

/-- The real data which the vertical estimates of the free logarithms read at one column.
Source: `02-flags.tex:366–387,426–505`. -/
structure FreeColumn (P : FreePath F) (u floor C : ℝ) (p : ℕ) : Prop where
  started : P.start < u
  value : ∀ l : Fin k, floor ≤ P.referenceLog (F.freeNode l) u
  gap : ∀ l l' : Fin k, F.freeNode l < F.freeNode l' →
    floor ≤ P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode l') u
  rate : ∀ l : Fin k, P.referenceLog (F.freeNode l) u / 2 ≤ P.rate (F.freeNode l) u
  order : ∀ l l' : Fin k, F.freeNode l ≤ F.freeNode l' → P.rate (F.freeNode l') u ≤ P.rate (F.freeNode l) u
  curve : ∀ l : Fin k, |deriv (P.rate (F.freeNode l)) u| ≤ P.rate (F.freeNode l) u ^ 2 / 16
  gapJets : ∀ l l' : Fin k, (F.freeNode l').val = (F.freeNode l).val + 1 →
    let g := P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode l') u
    |P.rate (F.freeNode l) u - P.rate (F.freeNode l') u| ≤ C * g * plog p g ∧
      |deriv (P.rate (F.freeNode l)) u - deriv (P.rate (F.freeNode l')) u| ≤ C * g * plog p g

namespace FreeColumn

variable {P : FreePath F} {u floor C : ℝ} {p : ℕ}

theorem mono (h : FreeColumn P u floor C p) {floor' : ℝ} (le : floor' ≤ floor) : FreeColumn P u floor' C p :=
  { h with value := fun l => le.trans (h.value l), gap := fun l l' o => le.trans (h.gap l l' o) }

end FreeColumn

theorem freeTrace_smooth (P : FreePath F) (rules : FollowsFreeRules P) (u : ℝ) (l : Fin k) (U : Set ℝ) :
    VSm (freeTrace P u l) U := by
  intro n
  have line : ContDiff ℝ n (fun w : ℝ => (u : ℂ) + Complex.I * (w : ℂ)) :=
    contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have whole : ContDiff ℂ n (fun z => P.freeLog z l) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (((ContinuousLinearMap.proj l : ComplexSpace k →L[ℂ] ℂ).analyticAt _).comp
      (FreePath.analytic_freeLog_of_followsFreeRules P rules z (mem_univ z))).contDiffAt
  exact ((whole.restrict_scalars ℝ).comp line).contDiffOn

theorem freeTrace_zero (P : FreePath F) {u : ℝ} (past : P.start < u) (l : Fin k) :
    freeTrace P u l 0 = (P.referenceLog (F.freeNode l) u : ℂ) := by
  simp only [freeTrace, Complex.ofReal_zero, mul_zero, add_zero]
  exact FreePath.freeLog_ofReal P past l

theorem freeTrace_deriv_zero (P : FreePath F) (rules : FollowsFreeRules P) {u : ℝ} (past : P.start < u) (l : Fin k) :
    deriv (freeTrace P u l) 0 = Complex.I * (P.rate (F.freeNode l) u : ℂ) := by
  have analytic : AnalyticAt ℂ (fun z => P.freeLog z l) (u : ℂ) :=
    ((ContinuousLinearMap.proj l : ComplexSpace k →L[ℂ] ℂ).analyticAt _).comp
      (FreePath.analytic_freeLog_of_followsFreeRules P rules (u : ℂ) (mem_univ _))
  have complexDerivative := analytic.differentiableAt.hasDerivAt
  have alongReal : HasDerivAt (fun t : ℝ => P.freeLog (t : ℂ) l) (deriv (fun z => P.freeLog z l) (u : ℂ)) u :=
    complexDerivative.comp_ofReal
  have real : HasDerivAt (fun t : ℝ => (P.referenceLog (F.freeNode l) t : ℂ)) (P.rate (F.freeNode l) u : ℂ) u :=
    (((P.referenceLog_smooth _).differentiable (by simp)) u).hasDerivAt.ofReal_comp
  have near : (fun t : ℝ => P.freeLog (t : ℂ) l) =ᶠ[nhds u] fun t => (P.referenceLog (F.freeNode l) t : ℂ) := by
    filter_upwards [Ioi_mem_nhds past] with t ht
    exact FreePath.freeLog_ofReal P ht l
  have equal : deriv (fun z => P.freeLog z l) (u : ℂ) = (P.rate (F.freeNode l) u : ℂ) :=
    (alongReal.congr_of_eventuallyEq near.symm).unique real
  have line : HasDerivAt (fun w : ℝ => (u : ℂ) + Complex.I * (w : ℂ)) Complex.I 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).const_add (u : ℂ)
    simpa using h
  have point : (u : ℂ) + Complex.I * ((0 : ℝ) : ℂ) = (u : ℂ) := by simp
  have outer : HasDerivAt (fun z => P.freeLog z l) (P.rate (F.freeNode l) u : ℂ) ((u : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) := by
    rw [point, ← equal]; exact complexDerivative
  have h := outer.comp (0 : ℝ) line
  rw [mul_comm]
  exact h.deriv

#print axioms tower_vertical
#print axioms trace_close
#print axioms freeTrace_smooth
#print axioms freeTrace_zero
#print axioms freeTrace_deriv_zero

end Hilbert16.CleanRoom
