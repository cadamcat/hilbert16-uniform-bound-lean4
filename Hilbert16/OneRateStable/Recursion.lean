import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableComposition
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalArray
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalEquations
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableSlowBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableSlowPoint
import Hilbert16.Blueprint.Elimination.StableNormalizationWitness
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateStable.Composition
/-!
# The stable graph and fiber coefficients by recursion in slow order

The conjugacy equation `h T_s + (-1 + h b) u T_u = -T + h g(s, T)` at
`h ^ (j+1) u ^ m` reads
`(m - 1) T_{j+1,m} = ∂_s T_{j,m} + m ∑_{r ≤ j} b_r T_{j-r,m} - [h^j u^m] g(s, T)`,
whose right side involves only slow orders `≤ j`. For `m ≠ 1` the integer
diagonal `m - 1` is inverted; for `m = 1` the equation is the definition of the
slope `b = g_v (s, T(s, 0))`. The coefficient `m = 0` is the slow graph.
Source: `07-regular.tex:205–219,305–332`.
-/

noncomputable section

namespace Hilbert16.OneRateStable

open Finset
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The slope coefficient `[h ^ r] g_v (s, T (s, 0))`. -/
def slopeOf (S : StableSpec) (T : StableFormalArray S) (r : ℕ) (x : StableSlowPoint S) : ℂ :=
  stableComposition S T 1 r 0 x

/-- The coefficient of slow order `j + 1` determined by the orders `≤ j`. -/
def nextCoeff (S : StableSpec) (T : StableFormalArray S) (j m : ℕ)
    (x : StableSlowPoint S) : ℂ :=
  if m = 1 then 0 else
    (deriv (fun s => T j m (s, x.2)) x.1 +
      (m : ℂ) * ∑ r ∈ range (j + 1), slopeOf S T r x * T (j - r) m x -
        stableComposition S T 0 j m x) / ((m : ℂ) - 1)

/-- The coefficients of slow order `≤ j`, and zero above. -/
def stage (S : StableSpec) : ℕ → StableFormalArray S
  | 0 => fun k m _ => if k = 0 ∧ m = 1 then 1 else 0
  | j + 1 => fun k m x => if k ≤ j then stage S j k m x else
      if k = j + 1 then nextCoeff S (stage S j) j m x else 0

/-- The stable graph and fiber coefficients. -/
def stableTransform (S : StableSpec) : StableFormalArray S := fun k m x => stage S k k m x

/-- The slope coefficients of the stable transformation. -/
def stableSlope (S : StableSpec) (r : ℕ) (x : StableSlowPoint S) : ℂ :=
  slopeOf S (stableTransform S) r x

theorem stage_eq_of_le (S : StableSpec) : ∀ j k, k ≤ j → stage S j k = stage S k k := by
  intro j
  induction j with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    rfl
  | succ j ih =>
    intro k hk
    rcases Nat.lt_or_ge k (j + 1) with h | h
    · funext m x
      simp only [stage]
      rw [if_pos (by omega)]
      exact congrFun (congrFun (ih k (by omega)) m) x
    · obtain rfl : k = j + 1 := by omega
      rfl

theorem nextCoeff_congr {S : StableSpec} {T T' : StableFormalArray S} {j : ℕ}
    (h : ∀ a ≤ j, T a = T' a) (m : ℕ) (x : StableSlowPoint S) :
    nextCoeff S T j m x = nextCoeff S T' j m x := by
  have hx : ∀ a p, a ≤ j → p ≤ m → T a p x = T' a p x := fun a p ha _ => by rw [h a ha]
  unfold nextCoeff
  split_ifs with hm
  · rfl
  · have hd : deriv (fun s => T j m (s, x.2)) x.1 = deriv (fun s => T' j m (s, x.2)) x.1 := by
      rw [h j le_rfl]
    have hs : ∑ r ∈ range (j + 1), slopeOf S T r x * T (j - r) m x =
        ∑ r ∈ range (j + 1), slopeOf S T' r x * T' (j - r) m x := by
      refine sum_congr rfl fun r hr => ?_
      have hrj : r ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hr)
      have h1 : slopeOf S T r x = slopeOf S T' r x :=
        stableComposition_congr (fun a p ha _ => by rw [h a (ha.trans hrj)])
      rw [h1, h (j - r) (Nat.sub_le j r)]
    rw [hd, hs, stableComposition_congr hx]

@[simp] theorem stableTransform_zero (S : StableSpec) (m : ℕ) (x : StableSlowPoint S) :
    stableTransform S 0 m x = if m = 1 then 1 else 0 := by
  simp [stableTransform, stage]

theorem stableTransform_succ (S : StableSpec) (j m : ℕ) (x : StableSlowPoint S) :
    stableTransform S (j + 1) m x = nextCoeff S (stableTransform S) j m x := by
  show stage S (j + 1) (j + 1) m x = _
  simp only [stage, show ¬ (j + 1 ≤ j) from by omega, ↓reduceIte]
  exact nextCoeff_congr (fun a ha => stage_eq_of_le S j a ha) m x

theorem stableTransform_linear (S : StableSpec) (j : ℕ) (x : StableSlowPoint S) :
    stableTransform S j 1 x = if j = 0 then 1 else 0 := by
  cases j with
  | zero => simp
  | succ j => simp [stableTransform_succ, nextCoeff]

theorem stableTransform_succ_of_ne {S : StableSpec} (j : ℕ) {m : ℕ} (hm : m ≠ 1)
    (x : StableSlowPoint S) :
    stableTransform S (j + 1) m x =
      (deriv (fun s => stableTransform S j m (s, x.2)) x.1 +
        (m : ℂ) * ∑ r ∈ range (j + 1), stableSlope S r x * stableTransform S (j - r) m x -
          stableComposition S (stableTransform S) 0 j m x) / ((m : ℂ) - 1) := by
  rw [stableTransform_succ]
  simp only [nextCoeff, if_neg hm]
  rfl

theorem cast_sub_one_ne_zero {m : ℕ} (hm : m ≠ 1) : (m : ℂ) - 1 ≠ 0 :=
  sub_ne_zero.mpr (by exact_mod_cast hm)

/-- The constructed coefficients solve the coefficient equations everywhere. -/
theorem stableTransform_equations (S : StableSpec) (U : Set (StableSlowPoint S)) :
    StableFormalEquations S U (stableTransform S) (stableSlope S) where
  at_zero m x _ := stableTransform_zero S m x
  linear j x _ := stableTransform_linear S j x
  slope _ _ _ := rfl
  conjugacy j m x _ := by
    cases j with
    | zero =>
      by_cases hm : m = 1
      · subst hm
        simp
      · simp [hm]
    | succ j =>
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      by_cases hm : m = 1
      · subst hm
        have hconst : (fun s => stableTransform S j 1 (s, x.2)) =
            fun _ => if j = 0 then (1 : ℂ) else 0 := by
          funext s
          exact stableTransform_linear S j _
        have hsum : ∑ r ∈ range (j + 1), stableSlope S r x * stableTransform S (j - r) 1 x =
            stableSlope S j x := by
          rw [Finset.sum_eq_single j]
          · simp [stableTransform_linear]
          · intro r hr hrj
            have : j - r ≠ 0 := by
              have := mem_range.mp hr
              omega
            simp [stableTransform_linear, this]
          · intro h
            exact (h (mem_range.mpr (Nat.lt_succ_self j))).elim
        have hfiber := stableComposition_fiber_one (T := stableTransform S) j
          (x := x) (fun a => stableTransform_linear S a x)
        rw [hconst, deriv_const, hsum, stableTransform_linear, hfiber]
        simp [stableSlope, slopeOf]
      · rw [stableTransform_succ_of_ne j hm x]
        have hne := cast_sub_one_ne_zero hm
        field_simp
        ring

/-- The coefficient equations have no other solution on a slow box. -/
theorem stableTransform_unique (S : StableSpec) {tr pr : ℝ} (T : StableFormalArray S)
    (b : ℕ → StableSlowPoint S → ℂ)
    (hE : StableFormalEquations S (stableSlowBox S tr pr) T b) :
    ∀ j m x, x ∈ stableSlowBox S tr pr →
      T j m x = stableTransform S j m x ∧ b j x = stableSlope S j x := by
  set U := stableSlowBox S tr pr with hU
  have key : ∀ j, ∀ k ≤ j, ∀ m x, x ∈ U → T k m x = stableTransform S k m x := by
    intro j
    induction j with
    | zero =>
      intro k hk m x hx
      obtain rfl : k = 0 := by omega
      rw [hE.at_zero m x hx, stableTransform_zero]
    | succ j ih =>
      intro k hk m x hx
      rcases Nat.lt_or_ge k (j + 1) with hkj | hkj
      · exact ih k (by omega) m x hx
      obtain rfl : k = j + 1 := by omega
      by_cases hm : m = 1
      · subst hm
        rw [hE.linear _ x hx, stableTransform_linear]
      have hpt : ∀ a p, a ≤ j → p ≤ m → T a p x = stableTransform S a p x :=
        fun a p ha _ => ih a ha p x hx
      have hderiv : deriv (fun s => T j m (s, x.2)) x.1 =
          deriv (fun s => stableTransform S j m (s, x.2)) x.1 := by
        apply Filter.EventuallyEq.deriv_eq
        have hopen := stableSlowBox_timeSlice_isOpen (S := S) tr pr x.2
        filter_upwards [hopen.mem_nhds (show x.1 ∈ {s : ℂ | (s, x.2) ∈ U} from hx)] with s hs
        exact ih j le_rfl m (s, x.2) hs
      have hslope : ∀ r ≤ j, b r x = stableSlope S r x := by
        intro r hr
        rw [hE.slope r x hx]
        exact stableComposition_congr (fun a p ha _ => ih a (ha.trans hr) p x hx)
      have hsum : ∑ r ∈ range (j + 1), b r x * T (j - r) m x =
          ∑ r ∈ range (j + 1), stableSlope S r x * stableTransform S (j - r) m x := by
        refine sum_congr rfl fun r hr => ?_
        have hrj : r ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hr)
        rw [hslope r hrj, ih (j - r) (Nat.sub_le j r) m x hx]
      have hcomp : stableComposition S T 0 j m x =
          stableComposition S (stableTransform S) 0 j m x := stableComposition_congr hpt
      have hconj := hE.conjugacy (j + 1) m x hx
      have hours := (stableTransform_equations S U).conjugacy (j + 1) m x hx
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at hconj hours
      rw [hderiv, hsum, hcomp] at hconj
      have hmul : ((m : ℂ) - 1) * (T (j + 1) m x - stableTransform S (j + 1) m x) = 0 := by
        linear_combination hours - hconj
      have hne := cast_sub_one_ne_zero hm
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)
  intro j m x hx
  refine ⟨key j j le_rfl m x hx, ?_⟩
  rw [hE.slope j x hx]
  exact stableComposition_congr (fun a p ha _ => key j a ha p x hx)

end Hilbert16.OneRateStable
