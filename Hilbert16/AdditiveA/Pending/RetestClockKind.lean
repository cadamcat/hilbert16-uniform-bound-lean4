import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
/-!
# Retests keep the kind of a clock
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

variable {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {A : PrimitiveFlagMap model D} {A' : PrimitiveFlagMap model D'}

private theorem positiveCombination_tendsto_atTop
    (scale : ℕ → Fin m → ℝ) (c : Fin m → ℝ)
    (positive : ∀ q i, 0 < scale q i)
    (diverges : ∀ i, Tendsto (fun q => scale q i) atTop atTop)
    (hierarchy : ∀ i j, i < j → Tendsto (fun q => scale q j / scale q i) atTop (𝓝 0))
    (positive_leading : ∃ i, 0 < c i ∧ ∀ j, j < i → c j = 0) :
    Tendsto (fun q => ∑ i, c i * scale q i) atTop atTop := by
  obtain ⟨i₀, hi₀, hbefore⟩ := positive_leading
  let g : ℕ → ℝ := fun q => ∑ i : Fin m, c i * (scale q i / scale q i₀)
  have hterm : ∀ i : Fin m,
      Tendsto (fun q => c i * (scale q i / scale q i₀)) atTop
        (𝓝 (if i = i₀ then c i₀ else 0)) := by
    intro i
    rcases lt_trichotomy i i₀ with hlt | rfl | hgt
    · rw [if_neg hlt.ne]
      simp [hbefore i hlt]
    · rw [if_pos rfl]
      have hdiv : (fun q => c i * (scale q i / scale q i)) = fun _ => c i := by
        ext q
        rw [div_self (positive q i).ne', mul_one]
      rw [hdiv]
      exact tendsto_const_nhds
    · rw [if_neg hgt.ne']
      simpa using (hierarchy i₀ i hgt).const_mul (c i)
  have hg : Tendsto g atTop (𝓝 (c i₀)) := by
    simpa [g] using tendsto_finset_sum Finset.univ (fun i _ => hterm i)
  have hmul : Tendsto (fun q => scale q i₀ * g q) atTop atTop :=
    (diverges i₀).atTop_mul_pos hi₀ hg
  refine hmul.congr fun q => ?_
  dsimp [g]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : scale q i₀ ≠ 0 := (positive q i₀).ne'
  calc
    scale q i₀ * (c i * (scale q i / scale q i₀)) =
        c i * (scale q i₀ * (scale q i / scale q i₀)) := by ring
    _ = c i * scale q i := by rw [mul_div_cancel₀ _ hne]

private theorem primary_eval_tendsto_atTop (P : PrimaryCombination D) :
    Tendsto (fun q => P.eval (D.reference q)) atTop atTop := by
  have hsum : Tendsto (fun q => ∑ i, P.coefficient i * D.flag.scale q i) atTop atTop :=
    positiveCombination_tendsto_atTop D.flag.scale P.coefficient D.flag.positive
      D.flag.diverges D.flag.hierarchy P.positive_leading
  refine Filter.tendsto_atTop.2 fun B => ?_
  filter_upwards [hsum.eventually (eventually_gt_atTop (B + P.ordinary.bound))] with q hsum
  have hrem := P.ordinary.bounded
    (fun j => D.reference q (Fin.castAdd k j)) (D.reference_ordinary q)
  have hrem' : -P.ordinary.bound ≤ P.ordinary.value
      (fun j => D.reference q (Fin.castAdd k j)) := (abs_le.mp hrem).1
  have heval : P.eval (D.reference q) =
      (∑ i, P.coefficient i * D.flag.scale q i) +
        P.ordinary.value (fun j => D.reference q (Fin.castAdd k j)) := by
    unfold PrimaryCombination.eval
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [← D.reference_scale q]
  linarith

private theorem retest_primary_eval_tendsto_atTop
    (R : PrimitiveRetest A A') (P : PrimaryCombination D) :
    Tendsto (fun q => P.eval (R.oldCoordinates (D'.reference q))) atTop atTop := by
  have hsum : Tendsto
      (fun q => ∑ i, P.coefficient i * D'.flag.scale q (R.oldNode i)) atTop atTop := by
    apply positiveCombination_tendsto_atTop
      (fun q i => D'.flag.scale q (R.oldNode i)) P.coefficient
    · intro q i
      exact D'.flag.positive q (R.oldNode i)
    · intro i
      exact D'.flag.diverges (R.oldNode i)
    · intro i j hij
      exact D'.flag.hierarchy (R.oldNode i) (R.oldNode j) (R.oldNode.strictMono hij)
    · exact P.positive_leading
  have hrem : ∀ᶠ q in atTop, -P.ordinary.bound ≤ P.ordinary.value
      (fun j => R.oldCoordinates (D'.reference q) (Fin.castAdd k j)) := by
    filter_upwards [R.reference_domain] with q hq
    have hold := R.old_admissible (D'.reference q) hq
    have hbound := P.ordinary.bounded
      (fun j => R.oldCoordinates (D'.reference q) (Fin.castAdd k j)) hold.1
    exact (abs_le.mp hbound).1
  refine Filter.tendsto_atTop.2 fun B => ?_
  filter_upwards [hsum.eventually (eventually_gt_atTop (B + P.ordinary.bound)),
    R.reference_domain, hrem] with q hsum hdomain hrem
  have heval : P.eval (R.oldCoordinates (D'.reference q)) =
      (∑ i, P.coefficient i * D'.flag.scale q (R.oldNode i)) +
        P.ordinary.value (fun j => R.oldCoordinates (D'.reference q) (Fin.castAdd k j)) := by
    unfold PrimaryCombination.eval
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [R.exact_scales (D'.reference q) hdomain i, ← D'.reference_scale q]
  linarith

/- Proof sketch. Suppose `A.clockExpression j = .primary r` and
`A'.clockExpression j = .ordinary v'` (the other direction is symmetric). Let `x_q =
D'.reference q`; eventually `x_q ∈ R.domain` (`R.reference_domain`), so
`R.oldCoordinates x_q ∈ D.domain` (`R.old_admissible`) and `x_q ∈ D'.domain`
(`R.domain_inside`). By `A.clock_identity`, `R.arguments_identity` and
`A'.clock_identity`: `(A.primary r).eval (R.oldCoordinates x_q) = v'.value (ordinary part of
x_q)`, whose modulus is at most `v'.bound`. By `R.exact_scales` and `D'.reference_scale`
the left side is `∑ i, cᵢ * flag'.scale q (R.oldNode i) + o` with `|o| ≤ (A.primary
r).ordinary.bound` (the old ordinary part lies in `D.ordinaryDomain`). With the leading node
`i₀` (`positive_leading`: `0 < c i₀`, earlier coefficients zero), `flag'.hierarchy` (ratios
`scale (R.oldNode i) / scale (R.oldNode i₀) → 0` for `i > i₀`, as `R.oldNode` is strictly
monotone) and `flag'.diverges` show the left side tends to `+∞`: contradiction. -/
/-- A retest maps a primary clock to a primary clock and a bounded clock to a bounded
clock. -/
theorem retest_clock_kind {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {A : PrimitiveFlagMap model D} {A' : PrimitiveFlagMap model D'} (R : PrimitiveRetest A A')
    (j : Fin 2) :
    (∃ r, A.clockExpression j = .primary r) ↔ ∃ r', A'.clockExpression j = .primary r' := by
  constructor
  · rintro ⟨r, hr⟩
    cases hv : A'.clockExpression j with
    | primary r' => exact ⟨r', rfl⟩
    | ordinary v' =>
      have hlarge : ∀ᶠ q in atTop,
          v'.bound < (A.primary r).eval (R.oldCoordinates (D'.reference q)) :=
        (retest_primary_eval_tendsto_atTop R (A.primary r)).eventually
          (eventually_gt_atTop v'.bound)
      obtain ⟨q, hlarge, hdomain⟩ := (hlarge.and R.reference_domain).exists
      have heval : (A.primary r).eval (R.oldCoordinates (D'.reference q)) =
          v'.value (fun l => D'.reference q (Fin.castAdd k' l)) := by
        have hclock : (A.clockExpression j).eval (R.oldCoordinates (D'.reference q)) =
            (A'.clockExpression j).eval (D'.reference q) := by
          calc
            _ = model.clock j (A.arguments (R.oldCoordinates (D'.reference q))) :=
              (A.clock_identity (R.oldCoordinates (D'.reference q))
                (R.old_admissible (D'.reference q) hdomain) j).symm
            _ = model.clock j (A'.arguments (D'.reference q)) := by
              rw [R.arguments_identity (D'.reference q) hdomain]
            _ = _ := A'.clock_identity (D'.reference q) (R.domain_inside hdomain) j
        simpa [hr, hv, ClockExpression.eval] using hclock
      have hbound := v'.bounded
        (fun l => D'.reference q (Fin.castAdd k' l)) (D'.reference_ordinary q)
      have hupper := (abs_le.mp hbound).2
      linarith
  · rintro ⟨r', hr'⟩
    cases hv : A.clockExpression j with
    | primary r => exact ⟨r, rfl⟩
    | ordinary v =>
      have hlarge : ∀ᶠ q in atTop,
          v.bound < (A'.primary r').eval (D'.reference q) :=
        (primary_eval_tendsto_atTop (D := D') (A'.primary r')).eventually
          (eventually_gt_atTop v.bound)
      obtain ⟨q, hlarge, hdomain⟩ := (hlarge.and R.reference_domain).exists
      have hold := R.old_admissible (D'.reference q) hdomain
      have heval : v.value
          (fun l => R.oldCoordinates (D'.reference q) (Fin.castAdd k l)) =
          (A'.primary r').eval (D'.reference q) := by
        have hclock : (A.clockExpression j).eval (R.oldCoordinates (D'.reference q)) =
            (A'.clockExpression j).eval (D'.reference q) := by
          calc
            _ = model.clock j (A.arguments (R.oldCoordinates (D'.reference q))) :=
              (A.clock_identity (R.oldCoordinates (D'.reference q)) hold j).symm
            _ = model.clock j (A'.arguments (D'.reference q)) := by
              rw [R.arguments_identity (D'.reference q) hdomain]
            _ = _ := A'.clock_identity (D'.reference q) (R.domain_inside hdomain) j
        simpa [hv, hr', ClockExpression.eval] using hclock
      have hbound := v.bounded
        (fun l => R.oldCoordinates (D'.reference q) (Fin.castAdd k l)) hold.1
      have hupper := (abs_le.mp hbound).2
      linarith

end Hilbert16.AdditiveA
