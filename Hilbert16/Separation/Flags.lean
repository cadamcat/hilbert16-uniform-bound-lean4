import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-!
Finite triangular logarithmic flags and their selected real realizations.
The hierarchy, exact relations, height comparability and saturation follow
the definitions in §2, lines 15–77. Leading-term asymptotics are derived
from the hierarchy rather than included among the data.
-/

open Set Filter
open scoped Topology BigOperators Asymptotics

namespace Hilbert16.Separation

universe u

/-- A finite ordered family of positive divergent scales. The filter can describe
a selected sequence, a real path, or uniform escape in a controlled family. -/
structure OrderedScaleFamily {ι : Type u} (l : Filter ι) (m : ℕ) where
  value : Fin m → ι → ℝ
  positive : ∀ i t, 0 < value i t
  divergent : ∀ i, Tendsto (value i) l atTop
  separated : ∀ i j, i < j → Tendsto (fun t => value j t / value i t) l (𝓝 0)

/-- The coefficients of one exact dependent logarithm. Its leading child occurs
strictly later and has positive coefficient; all earlier coefficients vanish. -/
structure TriangularRelation (m : ℕ) (i : Fin m) where
  coefficient : Fin m → ℝ
  leading : Fin m
  later : i < leading
  leading_pos : 0 < coefficient leading
  before_leading : ∀ j, j < leading → coefficient j = 0

/-- A selected real realization of a logarithmic flag. A missing dependent
relation marks a free input. Its values are not constrained by an affine relation. -/
structure LogarithmicFlag {ι : Type u} (l : Filter ι) (m : ℕ) where
  scales : OrderedScaleFamily l m
  node : (i : Fin m) → Option (TriangularRelation m i)
  background : Fin m → ι → ℝ
  background_bound : ∀ i, ∃ M : ℝ, ∀ᶠ t in l, |background i t| ≤ M
  equation : ∀ i r, node i = some r → ∀ t,
    Real.log (scales.value i t) =
      (∑ j, r.coefficient j * scales.value j t) + background i t

variable {ι : Type u} {l : Filter ι} {m : ℕ}

namespace LogarithmicFlag

/-- Free inputs have no dependent relation. -/
def IsFree (F : LogarithmicFlag l m) (i : Fin m) : Prop := F.node i = none

/-- Dependent inputs carry an exact triangular relation. -/
def IsDependent (F : LogarithmicFlag l m) (i : Fin m) : Prop :=
  ∃ r, F.node i = some r

/-- Two scales have the same height when each is eventually bounded by some
fixed finite exponential iterate of the other. -/
def SameHeight (F : LogarithmicFlag l m) (i j : Fin m) : Prop :=
  (∃ N : ℕ, ∀ᶠ t in l, F.scales.value i t ≤ (Real.exp^[N]) (F.scales.value j t)) ∧
  (∃ N : ℕ, ∀ᶠ t in l, F.scales.value j t ≤ (Real.exp^[N]) (F.scales.value i t))

/-- The last dependent node of its height block. -/
def IsLastDependent (F : LogarithmicFlag l m) (i : Fin m) : Prop :=
  F.IsDependent i ∧ ∀ j, F.SameHeight i j → F.IsDependent j → j ≤ i

/-- The first free node of its height block. -/
def IsFirstFree (F : LogarithmicFlag l m) (i : Fin m) : Prop :=
  F.IsFree i ∧ ∀ j, F.SameHeight i j → F.IsFree j → i ≤ j

/-- Within every block containing dependent nodes, they precede the free nodes;
the first free logarithm is negligible relative to the last dependent logarithm. -/
def IsSaturated (F : LogarithmicFlag l m) : Prop :=
  (∀ i j, F.SameHeight i j → F.IsDependent i → F.IsFree j → i < j) ∧
  ∀ i j, F.SameHeight i j → F.IsLastDependent i → F.IsFirstFree j →
    (fun t => Real.log (F.scales.value j t)) =o[l]
      (fun t => Real.log (F.scales.value i t))

/-- The smallest scale of a nonempty triangular flag is a free input. -/
theorem last_isFree {n : ℕ} (F : LogarithmicFlag l (n + 1)) : F.IsFree (Fin.last n) := by
  unfold IsFree
  cases h : F.node (Fin.last n) with
  | none => rfl
  | some r => exact False.elim ((not_lt_of_ge (Fin.le_last r.leading)) r.later)

end LogarithmicFlag

/-- A fixed affine combination of ordered scales has the asymptotic value of
its first nonzero term, even with an eventually bounded background. -/
theorem OrderedScaleFamily.tendsto_affine_div_leading (S : OrderedScaleFamily l m)
    {c : Fin m → ℝ} {k : Fin m} {b : ι → ℝ}
    (hc : c k ≠ 0) (hzero : ∀ j, j < k → c j = 0)
    (hbound : ∃ M : ℝ, ∀ᶠ t in l, |b t| ≤ M) :
    Tendsto (fun t => ((∑ j, c j * S.value j t) + b t) / (c k * S.value k t))
      l (𝓝 1) := by
  have hterm : ∀ j : Fin m, Tendsto (fun t => c j * S.value j t / S.value k t)
      l (𝓝 (if j = k then c k else 0)) := by
    intro j
    rcases lt_trichotomy j k with hj | hj | hj
    · simpa [hzero j hj, ne_of_lt hj] using
        (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ)) l (𝓝 0))
    · subst j
      have hfun : (fun t => c k * S.value k t / S.value k t) = fun _ : ι => c k := by
        funext t
        simp [(S.positive k t).ne']
      simpa [hfun] using
        (tendsto_const_nhds : Tendsto (fun _ : ι => c k) l (𝓝 (c k)))
    · simpa [ne_of_gt hj, mul_div_assoc] using
        (S.separated k j hj).const_mul (c j)
  have hsum : Tendsto (fun t => (∑ j, c j * S.value j t) / S.value k t)
      l (𝓝 (c k)) := by
    simpa [Finset.sum_div] using tendsto_finsetSum Finset.univ (fun j _ => hterm j)
  have hbone : b =O[l] (fun _ : ι => (1 : ℝ)) := by
    obtain ⟨M, hM⟩ := hbound
    rw [Asymptotics.isBigO_iff]
    exact ⟨M, by simpa only [Real.norm_eq_abs, norm_one, mul_one] using hM⟩
  have hone : (fun _ : ι => (1 : ℝ)) =o[l] S.value k := by
    apply (Asymptotics.isLittleO_one_left_iff ℝ).mpr
    have hnorm : (fun t => ‖S.value k t‖) = S.value k := by
      funext t
      exact Real.norm_of_nonneg (S.positive k t).le
    simpa only [hnorm] using S.divergent k
  have hbzero : Tendsto (fun t => b t / S.value k t) l (𝓝 0) :=
    (hbone.trans_isLittleO hone).tendsto_div_nhds_zero
  have htotal : Tendsto (fun t => ((∑ j, c j * S.value j t) + b t) / S.value k t)
      l (𝓝 (c k)) := by
    simpa only [add_div, add_zero] using hsum.add hbzero
  have hfun : (fun t => ((∑ j, c j * S.value j t) + b t) / (c k * S.value k t)) =
      fun t => (((∑ j, c j * S.value j t) + b t) / S.value k t) / c k := by
    funext t
    rw [div_div, mul_comm (S.value k t) (c k)]
  rw [hfun]
  simpa only [div_self hc] using htotal.div_const (c k)

/-- The lifted real logarithm of a dependent scale is asymptotic to its positive
leading child term in the exact triangular relation. -/
theorem LogarithmicFlag.tendsto_log_div_leading (F : LogarithmicFlag l m)
    {i : Fin m} {r : TriangularRelation m i} (hr : F.node i = some r) :
    Tendsto (fun t => Real.log (F.scales.value i t) /
      (r.coefficient r.leading * F.scales.value r.leading t)) l (𝓝 1) := by
  have h := F.scales.tendsto_affine_div_leading r.leading_pos.ne'
    r.before_leading (F.background_bound i)
  simpa only [F.equation i r hr] using h

end Hilbert16.Separation

#print axioms Hilbert16.Separation.LogarithmicFlag.last_isFree
#print axioms Hilbert16.Separation.OrderedScaleFamily.tendsto_affine_div_leading
#print axioms Hilbert16.Separation.LogarithmicFlag.tendsto_log_div_leading
