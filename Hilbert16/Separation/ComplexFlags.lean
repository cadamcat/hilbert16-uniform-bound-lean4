import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Separation.Flags
/-!
Selected complex realizations of triangular logarithmic flags.
Dependent lifted logarithms satisfy the exact affine expression from §2,
lines 40–49 and 73–76. Their real values and smoothness follow from the
free inputs and backgrounds by descending induction.
-/

open Set Filter
open scoped Topology BigOperators

namespace Hilbert16.Separation

universe u
variable {ι : Type u} {l : Filter ι} {m : ℕ}

/-- A coefficient at or before a dependent node vanishes. -/
theorem TriangularRelation.coefficient_eq_zero_of_le {i j : Fin m}
    (r : TriangularRelation m i) (hji : j ≤ i) : r.coefficient j = 0 :=
  r.before_leading j (hji.trans_lt r.later)

namespace LogarithmicFlag

/-- The exact equations for one complex lifted realization. No branch of the
principal complex logarithm enters the dependent-node relation. -/
def IsComplexRealization (F : LogarithmicFlag l m) (f b : Fin m → ℂ) : Prop :=
  ∀ i r, F.node i = some r →
    f i = (∑ j, (r.coefficient j : ℂ) * Complex.exp (f j)) + b i

/-- Exact complex realizations are determined by the free logarithms and
backgrounds. In particular winding of the exponential introduces no ambiguity. -/
theorem IsComplexRealization.ext (F : LogarithmicFlag l m)
    {f g b c : Fin m → ℂ} (hf : F.IsComplexRealization f b)
    (hg : F.IsComplexRealization g c)
    (hfree : ∀ i, F.IsFree i → f i = g i)
    (hbackground : ∀ i, F.IsDependent i → b i = c i) : f = g := by
  have h : ∀ n : ℕ, ∀ i : Fin m, m - i.val = n → f i = g i := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi
      cases hnode : F.node i with
      | none => exact hfree i hnode
      | some r =>
        rw [hf i r hnode, hg i r hnode, hbackground i ⟨r, hnode⟩]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i < j
        · have hj : m - j.val < n := by
            have hjlt := j.isLt
            have hij' : i.val < j.val := hij
            omega
          rw [ih (m - j.val) hj j rfl]
        · simp [r.coefficient_eq_zero_of_le (le_of_not_gt hij)]
  funext i
  exact h (m - i.val) i rfl

/-- The real logarithms of the selected positive scales satisfy the lifted
complex equations after the canonical embedding of the reals. -/
theorem isComplexRealization_real (F : LogarithmicFlag l m) (t : ι) :
    F.IsComplexRealization
      (fun i => (Real.log (F.scales.value i t) : ℂ))
      (fun i => (F.background i t : ℂ)) := by
  intro i r hr
  dsimp only
  rw [F.equation i r hr t]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← Complex.ofReal_exp, Real.exp_log (F.scales.positive j t)]

end LogarithmicFlag

/-- A selected determination on one complex comparison domain. The independent
data are free lifted logarithms and actual backgrounds; all dependent values
are constrained by the exact triangular equations. -/
structure ComplexFlagDetermination {l : Filter ℝ} (F : LogarithmicFlag l m)
    (D : Set ℂ) where
  logarithm : Fin m → ℂ → ℂ
  background : Fin m → ℂ → ℂ
  realization : ∀ z ∈ D,
    F.IsComplexRealization (fun i => logarithm i z) (fun i => background i z)
  free_real : ∀ i, F.IsFree i → ∀ u : ℝ, (u : ℂ) ∈ D →
    logarithm i u = (Real.log (F.scales.value i u) : ℂ)
  background_real : ∀ i, F.IsDependent i → ∀ u : ℝ, (u : ℂ) ∈ D →
    background i u = (F.background i u : ℂ)

namespace ComplexFlagDetermination

variable {l : Filter ℝ} {F : LogarithmicFlag l m} {D E : Set ℂ}

/-- The selected scale is the exponential of its lifted logarithm. -/
noncomputable def scale (G : ComplexFlagDetermination F D) (i : Fin m) (z : ℂ) : ℂ :=
  Complex.exp (G.logarithm i z)

/-- Every selected complex scale is nonzero, even after winding. -/
theorem scale_ne_zero (G : ComplexFlagDetermination F D) (i : Fin m) (z : ℂ) :
    G.scale i z ≠ 0 := Complex.exp_ne_zero _

/-- All lifted logarithms agree with their selected real values on the real ray. -/
theorem logarithm_real (G : ComplexFlagDetermination F D) (i : Fin m)
    {u : ℝ} (hu : (u : ℂ) ∈ D) :
    G.logarithm i u = (Real.log (F.scales.value i u) : ℂ) := by
  have heq := LogarithmicFlag.IsComplexRealization.ext F
    (G.realization u hu) (F.isComplexRealization_real u)
    (fun j hj => G.free_real j hj u hu)
    (fun j hj => G.background_real j hj u hu)
  exact congrFun heq i

/-- All selected scales agree with the original positive real scales. -/
theorem scale_real (G : ComplexFlagDetermination F D) (i : Fin m)
    {u : ℝ} (hu : (u : ℂ) ∈ D) : G.scale i u = (F.scales.value i u : ℂ) := by
  rw [scale, G.logarithm_real i hu, ← Complex.ofReal_exp,
    Real.exp_log (F.scales.positive i u)]

/-- Restriction retains the same selected functions and exact equations. -/
def restrict (G : ComplexFlagDetermination F D) (hED : E ⊆ D) :
    ComplexFlagDetermination F E where
  logarithm := G.logarithm
  background := G.background
  realization := fun z hz => G.realization z (hED hz)
  free_real := fun i hi u hu => G.free_real i hi u (hED hu)
  background_real := fun i hi u hu => G.background_real i hi u (hED hu)

/-- Equal free values and dependent backgrounds identify two determinations
on any common domain, without a global single-valued logarithm assumption. -/
theorem logarithm_eqOn (G : ComplexFlagDetermination F D)
    (H : ComplexFlagDetermination F E) {K : Set ℂ} (hKD : K ⊆ D) (hKE : K ⊆ E)
    (hfree : ∀ i, F.IsFree i → EqOn (G.logarithm i) (H.logarithm i) K)
    (hbackground : ∀ i, F.IsDependent i → EqOn (G.background i) (H.background i) K)
    (i : Fin m) : EqOn (G.logarithm i) (H.logarithm i) K := by
  intro z hz
  have heq := LogarithmicFlag.IsComplexRealization.ext F
    (G.realization z (hKD hz)) (H.realization z (hKE hz))
    (fun j hj => hfree j hj hz) (fun j hj => hbackground j hj hz)
  exact congrFun heq i

/-- Smooth free logarithms and backgrounds give smooth dependent logarithms
on the same local comparison domain at every specified finite order. -/
theorem contDiffOn_logarithm (G : ComplexFlagDetermination F D) {n : ℕ∞}
    (hfree : ∀ i, F.IsFree i → ContDiffOn ℝ n (G.logarithm i) D)
    (hbackground : ∀ i, F.IsDependent i → ContDiffOn ℝ n (G.background i) D)
    (i : Fin m) : ContDiffOn ℝ n (G.logarithm i) D := by
  have h : ∀ q : ℕ, ∀ j : Fin m, m - j.val = q →
      ContDiffOn ℝ n (G.logarithm j) D := by
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro j hj
      cases hnode : F.node j with
      | none => exact hfree j hnode
      | some r =>
        have hterm : ∀ k : Fin m, ContDiffOn ℝ n
            (fun z => (r.coefficient k : ℂ) * Complex.exp (G.logarithm k z)) D := by
          intro k
          by_cases hjk : j < k
          · have hk : m - k.val < q := by
              have hklt := k.isLt
              have hjk' : j.val < k.val := hjk
              omega
            exact contDiffOn_const.mul (ih (m - k.val) hk k rfl).cexp
          · simpa only [r.coefficient_eq_zero_of_le (le_of_not_gt hjk),
              Complex.ofReal_zero, zero_mul] using
              (contDiffOn_const : ContDiffOn ℝ n (fun _ : ℂ => (0 : ℂ)) D)
        have hexpr : ContDiffOn ℝ n (fun z =>
            (∑ k, (r.coefficient k : ℂ) * Complex.exp (G.logarithm k z)) +
              G.background j z) D :=
          (ContDiffOn.sum fun k _ => hterm k).add (hbackground j ⟨r, hnode⟩)
        exact hexpr.congr (fun z hz => G.realization z hz j r hnode)
  exact h (m - i.val) i rfl

end ComplexFlagDetermination
end Hilbert16.Separation

#print axioms Hilbert16.Separation.LogarithmicFlag.IsComplexRealization.ext
#print axioms Hilbert16.Separation.LogarithmicFlag.isComplexRealization_real
#print axioms Hilbert16.Separation.ComplexFlagDetermination.logarithm_real
#print axioms Hilbert16.Separation.ComplexFlagDetermination.logarithm_eqOn
#print axioms Hilbert16.Separation.ComplexFlagDetermination.contDiffOn_logarithm
