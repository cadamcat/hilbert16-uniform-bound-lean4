import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.SheetDerivatives
/-! # First derivatives of the logarithms of a chart from those of its backgrounds

Near an input where representatives of all logarithms and backgrounds of a band have one tag, the flag identity of the
chart holds at every point of their common domain: the exponential of the logarithm of a free node is its free
coordinate, and the logarithm of a dependent node is the sum of the exponentials of the later logarithms with the
dependency coefficients plus the background. Differentiating, the first derivative of a free logarithm is the free
direction divided by the free coordinate, and that of a dependent logarithm is a combination of later ones with the
later scales as weights plus the derivative of the background. Going down from the last node, the logarithms of the
nodes from the band on do not move in the free directions of the earlier nodes, and their first derivatives are at most
`(1 + D) (1 + s E)^(m - i)` when the backgrounds have first derivatives at most `D`, the scales of the nodes from the
band on are at most `E`, and the free coordinates of these nodes are at least one; `s` is the size of the coefficients.
Source: `02-flags.tex:17–49,289–336`; `04-calculus.tex:90–127,197–213`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The size of the dependency coefficients of a flag. -/
def coefficientSize (F : FlagSignature m k) : ℝ := ∑ i, ∑ l, |F.coefficient i l|

theorem coefficientSize_nonneg (F : FlagSignature m k) : 0 ≤ coefficientSize F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem row_le_coefficientSize (F : FlagSignature m k) (i : Fin m) :
    ∑ l, |F.coefficient i l| ≤ coefficientSize F :=
  Finset.single_le_sum (f := fun i => ∑ l, |F.coefficient i l|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

/-- The first derivatives of the logarithms of the nodes from a band on, at an input where representatives of all
logarithms and backgrounds of the band have one tag: they vanish in the free directions of the earlier nodes, and they
are bounded by the derivatives of the backgrounds, the scales and the size of the coefficients.
Source: `02-flags.tex:17–49`; `04-calculus.tex:90–127,197–213`. -/
theorem flagLog_derivatives (C : PacketCore Tag F n b) {sign : Bool} {j : Fin m} {τ : Tag}
    {x : ComplexSpace (n + k)} (L : ∀ i, RepresentativeAt (C.logarithm sign j i) τ x)
    (B : ∀ i, RepresentativeAt (C.background sign j i) τ x) {D E : ℝ} (D0 : 0 ≤ D) (E0 : 0 ≤ E)
    (bg : ∀ i, j ≤ i → ∀ v : ComplexSpace (n + k), (∀ l, F.freeNode l < j → v (Fin.natAdd n l) = 0) →
      ‖fderiv ℝ ((C.background sign j i).value (B i).representative) x v‖ ≤ D * ‖v‖)
    (scale : ∀ i, j ≤ i → ‖Complex.exp ((C.logarithm sign j i).value (L i).representative x)‖ ≤ E)
    (free : ∀ l, j ≤ F.freeNode l → 1 ≤ ‖x (Fin.natAdd n l)‖) :
    ∀ i, j ≤ i →
      (∀ v : ComplexSpace (n + k), (∀ a, v (Fin.castAdd k a) = 0) →
        (∀ l, j ≤ F.freeNode l → v (Fin.natAdd n l) = 0) →
        fderiv ℝ ((C.logarithm sign j i).value (L i).representative) x v = 0) ∧
      ∀ v : ComplexSpace (n + k), (∀ l, F.freeNode l < j → v (Fin.natAdd n l) = 0) →
        ‖fderiv ℝ ((C.logarithm sign j i).value (L i).representative) x v‖ ≤
          (1 + D) * (1 + coefficientSize F * E) ^ (m - i.val) * ‖v‖ := by
  classical
  set ℓ : Fin m → ComplexSpace (n + k) → ℂ := fun i => (C.logarithm sign j i).value (L i).representative with hℓ
  set β : Fin m → ComplexSpace (n + k) → ℂ := fun i => (C.background sign j i).value (B i).representative with hβ
  set s := coefficientSize F with hs
  have s0 : 0 ≤ s := coefficientSize_nonneg F
  -- the common domain of the representatives, where the flag identity holds
  let U : Set (ComplexSpace (n + k)) := (⋂ i, (C.logarithm sign j i).domain (L i).representative) ∩
    ⋂ i, (C.background sign j i).domain (B i).representative
  have openU : IsOpen U := (isOpen_iInter_of_finite fun i => (C.logarithm sign j i).domain_open _).inter
    (isOpen_iInter_of_finite fun i => (C.background sign j i).domain_open _)
  have xU : x ∈ U := ⟨mem_iInter.mpr fun i => (L i).contains, mem_iInter.mpr fun i => (B i).contains⟩
  have identity : ∀ y ∈ U, (∀ l, Complex.exp (ℓ (F.freeNode l) y) = y (Fin.natAdd n l)) ∧
      ∀ i, i ∉ Set.range F.freeNode → ℓ i y = ∑ l, (F.coefficient i l : ℂ) * Complex.exp (ℓ l y) + β i y := by
    intro y hy
    exact C.flag_identity sign j τ y (fun i => ⟨(L i).representative, mem_iInter.mp hy.1 i, (L i).same_lift⟩)
      (fun i => ⟨(B i).representative, mem_iInter.mp hy.2 i, (B i).same_lift⟩)
  have diffℓ (i : Fin m) : DifferentiableAt ℝ (ℓ i) x :=
    (((C.logarithm sign j i).smooth _).contDiffAt
      (((C.logarithm sign j i).domain_open _).mem_nhds (L i).contains)).differentiableAt (by simp)
  have diffβ (i : Fin m) : DifferentiableAt ℝ (β i) x :=
    (((C.background sign j i).smooth _).contDiffAt
      (((C.background sign j i).domain_open _).mem_nhds (B i).contains)).differentiableAt (by simp)
  -- the derivative of a free logarithm
  have freeD (l : Fin k) (v : ComplexSpace (n + k)) :
      Complex.exp (ℓ (F.freeNode l) x) * fderiv ℝ (ℓ (F.freeNode l)) x v = v (Fin.natAdd n l) := by
    have e : (fun y => Complex.exp (ℓ (F.freeNode l) y)) =ᶠ[𝓝 x] fun y => y (Fin.natAdd n l) :=
      Filter.eventually_of_mem (openU.mem_nhds xU) fun y hy => (identity y hy).1 l
    have h1 : HasFDerivAt (fun y => Complex.exp (ℓ (F.freeNode l) y))
        (Complex.exp (ℓ (F.freeNode l) x) • fderiv ℝ (ℓ (F.freeNode l)) x) x :=
      (diffℓ _).hasFDerivAt.cexp
    have h2 : HasFDerivAt (fun y : ComplexSpace (n + k) => y (Fin.natAdd n l))
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + k) => ℂ) (Fin.natAdd n l)) x :=
      hasFDerivAt_apply (Fin.natAdd n l) x
    have same := congrArg (fun T : ComplexSpace (n + k) →L[ℝ] ℂ => T v) (h1.unique (h2.congr_of_eventuallyEq e))
    simpa using same
  -- the derivative of a dependent logarithm
  have depD (i : Fin m) (hi : i ∉ Set.range F.freeNode) (v : ComplexSpace (n + k)) :
      fderiv ℝ (ℓ i) x v = ∑ l, (F.coefficient i l : ℂ) * (Complex.exp (ℓ l x) * fderiv ℝ (ℓ l) x v) +
        fderiv ℝ (β i) x v := by
    have e : ℓ i =ᶠ[𝓝 x] fun y => ∑ l, (F.coefficient i l : ℂ) * Complex.exp (ℓ l y) + β i y :=
      Filter.eventually_of_mem (openU.mem_nhds xU) fun y hy => (identity y hy).2 i hi
    have hsum : HasFDerivAt (fun y => ∑ l, (F.coefficient i l : ℂ) * Complex.exp (ℓ l y))
        (∑ l, (F.coefficient i l : ℂ) • (Complex.exp (ℓ l x) • fderiv ℝ (ℓ l) x)) x :=
      HasFDerivAt.fun_sum fun l _ => ((diffℓ l).hasFDerivAt.cexp).const_mul (F.coefficient i l : ℂ)
    have hall := hsum.fun_add (diffβ i).hasFDerivAt
    rw [e.fderiv_eq, hall.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul]
  -- the backgrounds do not move in the free directions of the earlier nodes
  have bgZero (i : Fin m) (v : ComplexSpace (n + k)) (ord : ∀ a, v (Fin.castAdd k a) = 0)
      (late : ∀ l, j ≤ F.freeNode l → v (Fin.natAdd n l) = 0) : fderiv ℝ (β i) x v = 0 := by
    refine fderiv_apply_eq_zero_of_line (diffβ i) ?_
    have cont : Continuous fun t : ℝ => x + t • v := by fun_prop
    have near : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ (C.background sign j i).domain (B i).representative := by
      have h := cont.continuousAt (x := 0)
      have mem : (C.background sign j i).domain (B i).representative ∈ 𝓝 (x + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]
        exact ((C.background sign j i).domain_open _).mem_nhds (B i).contains
      exact h.preimage_mem_nhds mem
    filter_upwards [near] with t ht
    exact C.background_independent sign j i (B i).representative _ _ ht (B i).contains
      (fun a => by simp [ord a]) (fun l hl => by simp [late l (Fin.le_iff_val_le_val.mpr hl)])
  -- going down from the last node
  have key : ∀ d : ℕ, ∀ i : Fin m, m - i.val ≤ d → j ≤ i →
      (∀ v : ComplexSpace (n + k), (∀ a, v (Fin.castAdd k a) = 0) →
        (∀ l, j ≤ F.freeNode l → v (Fin.natAdd n l) = 0) → fderiv ℝ (ℓ i) x v = 0) ∧
      ∀ v : ComplexSpace (n + k), (∀ l, F.freeNode l < j → v (Fin.natAdd n l) = 0) →
        ‖fderiv ℝ (ℓ i) x v‖ ≤ (1 + D) * (1 + s * E) ^ (m - i.val) * ‖v‖ := by
    intro d
    induction d with
    | zero =>
      intro i hi _
      have := i.isLt
      omega
    | succ d ih =>
      intro i hi ji
      have base1 : 1 ≤ 1 + s * E := by nlinarith
      by_cases hfree : i ∈ Set.range F.freeNode
      · obtain ⟨l, rfl⟩ := hfree
        have xl : x (Fin.natAdd n l) = Complex.exp (ℓ (F.freeNode l) x) := ((identity x xU).1 l).symm
        have ne : Complex.exp (ℓ (F.freeNode l) x) ≠ 0 := Complex.exp_ne_zero _
        have formula (v : ComplexSpace (n + k)) :
            fderiv ℝ (ℓ (F.freeNode l)) x v = v (Fin.natAdd n l) / x (Fin.natAdd n l) := by
          rw [xl, eq_div_iff ne, mul_comm]
          exact freeD l v
        refine ⟨fun v _ late => ?_, fun v _ => ?_⟩
        · rw [formula, late l ji, zero_div]
        · rw [formula, norm_div]
          have one := free l ji
          calc ‖v (Fin.natAdd n l)‖ / ‖x (Fin.natAdd n l)‖ ≤ ‖v (Fin.natAdd n l)‖ :=
                div_le_self (norm_nonneg _) one
            _ ≤ ‖v‖ := norm_le_pi_norm v _
            _ ≤ (1 + D) * (1 + s * E) ^ (m - (F.freeNode l).val) * ‖v‖ :=
                le_mul_of_one_le_left (norm_nonneg _)
                  (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ base1))
      · have later (l : Fin m) (hl : i < l) := ih l (by have := l.isLt; have : i.val < l.val := hl; omega)
          (ji.trans hl.le)
        refine ⟨fun v ord late => ?_, fun v early => ?_⟩
        · rw [depD i hfree v, bgZero i v ord late, add_zero]
          refine Finset.sum_eq_zero fun l _ => ?_
          by_cases hl : i < l
          · rw [(later l hl).1 v ord late, mul_zero, mul_zero]
          · rw [F.triangular i l (not_lt.mp hl), Complex.ofReal_zero, zero_mul]
        · set Λ : ℝ := (1 + D) * (1 + s * E) ^ (m - i.val - 1) with hΛ
          have Λ0 : 0 ≤ Λ := by positivity
          have DΛ : D ≤ Λ := by
            have : 1 ≤ (1 + s * E) ^ (m - i.val - 1) := one_le_pow₀ base1
            nlinarith
          have term (l : Fin m) : ‖(F.coefficient i l : ℂ) * (Complex.exp (ℓ l x) * fderiv ℝ (ℓ l) x v)‖ ≤
              |F.coefficient i l| * (E * (Λ * ‖v‖)) := by
            by_cases hl : i < l
            · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
              refine mul_le_mul_of_nonneg_left (mul_le_mul (scale l (ji.trans hl.le)) ?_ (norm_nonneg _) E0)
                (abs_nonneg _)
              refine ((later l hl).2 v early).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
              refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ base1 ?_) (by linarith)
              have := l.isLt
              have : i.val < l.val := hl
              omega
            · rw [F.triangular i l (not_lt.mp hl), Complex.ofReal_zero, zero_mul, norm_zero, abs_zero, zero_mul]
          have sumle : ‖∑ l, (F.coefficient i l : ℂ) * (Complex.exp (ℓ l x) * fderiv ℝ (ℓ l) x v)‖ ≤
              s * E * Λ * ‖v‖ := by
            refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => term l).trans ?_)
            rw [← Finset.sum_mul]
            have row := row_le_coefficientSize F i
            have : 0 ≤ E * (Λ * ‖v‖) := by positivity
            calc (∑ l, |F.coefficient i l|) * (E * (Λ * ‖v‖)) ≤ s * (E * (Λ * ‖v‖)) :=
                  mul_le_mul_of_nonneg_right row this
              _ = s * E * Λ * ‖v‖ := by ring
          have expo : m - i.val = (m - i.val - 1) + 1 := by
            have := i.isLt
            omega
          rw [depD i hfree v]
          calc ‖∑ l, (F.coefficient i l : ℂ) * (Complex.exp (ℓ l x) * fderiv ℝ (ℓ l) x v) +
                fderiv ℝ (β i) x v‖
              ≤ s * E * Λ * ‖v‖ + D * ‖v‖ := (norm_add_le _ _).trans (add_le_add sumle (bg i ji v early))
            _ ≤ s * E * Λ * ‖v‖ + Λ * ‖v‖ := by gcongr
            _ = (1 + D) * (1 + s * E) ^ (m - i.val) * ‖v‖ := by
                rw [expo, pow_succ, hΛ]
                ring
  intro i ji
  exact key (m - i.val) i le_rfl ji

#print axioms flagLog_derivatives

end Hilbert16.CleanRoom
