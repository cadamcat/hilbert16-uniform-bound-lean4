import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorAnalytic
import Hilbert16.TerminalAnnuli.L3FactorDef
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.LogField
import Hilbert16.TerminalAnnuli.LogSpec
/-!
# Small-slope logarithmic specs of a straightening cell

In a straightening cell the clock layers are fast: they are entered from the
left when their clock power is negative and from the right otherwise, with
rates at least half the smallest clock power for every small slope. The
pure-state layers are slow: their side is selected by the sign of `β κ`,
their rates are `|β|` times the slope, and at zero slope they satisfy the
zero-limit conditions. The straightened factor is flat in the fast layers,
so its logarithmic field vanishes when the fast amplitudes vanish.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.AdditivePrimitives
open scoped Real ComplexConjugate

variable {k r : ℕ} {S0 : Finset (Fin r)}

/-- Layers entered from the left in a small-slope cell. -/
def l3LeftSet (S0 : Finset (Fin r)) (aq βq : Fin r → ℚ) (κ : ℚ) : Finset (Fin r) :=
  Finset.univ.filter fun j => if j ∈ S0 then βq j * κ < 0 else aq j < 0

theorem l3LeftSet_mem (aq βq : Fin r → ℚ) (κ : ℚ) (j : Fin r) :
    j ∈ l3LeftSet S0 aq βq κ ↔ (if j ∈ S0 then βq j * κ < 0 else aq j < 0) := by
  simp [l3LeftSet]

/-- Rate data of a small-slope cell. -/
structure L3Rates (S0 : Finset (Fin r)) (aq βq : Fin r → ℚ) (κ : ℚ) where
  am : ℝ
  am_pos : 0 < am
  βmax : ℝ
  slope : ℝ
  slope_nonneg : 0 ≤ slope
  slope_small : βmax * slope ≤ am / 4
  κ_cases : κ = 1 ∨ κ = -1
  a_slow : ∀ j ∈ S0, aq j = 0
  a_fast : ∀ j ∉ S0, am ≤ |(aq j : ℝ)|
  β_slow : ∀ j ∈ S0, βq j ≠ 0
  β_le : ∀ j, |(βq j : ℝ)| ≤ βmax

namespace L3Rates

variable {aq βq : Fin r → ℚ} {κ : ℚ} (R : L3Rates S0 aq βq κ)
include R

theorem κ_abs : |(κ : ℝ)| = 1 := by
  rcases R.κ_cases with h | h <;> simp [h]

theorem βκ_le (j : Fin r) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ R.slope) :
    |(βq j : ℝ) * ((κ : ℝ) * s)| ≤ R.am / 4 := by
  rw [abs_mul, abs_mul, R.κ_abs, one_mul, abs_of_nonneg hs]
  have hβ0 : 0 ≤ R.βmax := le_trans (abs_nonneg _) (R.β_le j)
  calc |(βq j : ℝ)| * s ≤ R.βmax * R.slope := mul_le_mul (R.β_le j) hs' hs hβ0
    _ ≤ R.am / 4 := R.slope_small

/-- Left fast rates at slopes up to the cell slope. -/
theorem left_fast_rate (j : Fin r) (hj : j ∈ l3LeftSet S0 aq βq κ) (hjf : j ∉ S0)
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ R.slope) :
    R.am / 2 ≤ -((aq j : ℝ) + (βq j : ℝ) * ((κ : ℝ) * s)) := by
  rw [l3LeftSet_mem, ite_cond_eq_false _ _ (eq_false hjf)] at hj
  have ha : (aq j : ℝ) < 0 := by exact_mod_cast hj
  have h1 := R.a_fast j hjf
  rw [abs_of_neg ha] at h1
  have h2 := abs_le.mp (R.βκ_le j s hs hs')
  linarith [h2.1, h2.2, R.am_pos]

/-- Right fast rates at slopes up to the cell slope. -/
theorem right_fast_rate (j : Fin r) (hj : j ∉ l3LeftSet S0 aq βq κ) (hjf : j ∉ S0)
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ R.slope) :
    R.am / 2 ≤ (aq j : ℝ) + (βq j : ℝ) * ((κ : ℝ) * s) := by
  rw [l3LeftSet_mem, ite_cond_eq_false _ _ (eq_false hjf)] at hj
  have h1 := R.a_fast j hjf
  have ha0 : (aq j : ℝ) ≠ 0 := by
    intro h; rw [h, abs_zero] at h1; linarith [R.am_pos]
  have ha : 0 < (aq j : ℝ) := by
    rcases lt_or_gt_of_ne ha0 with h | h
    · exact absurd (by exact_mod_cast h) hj
    · exact h
  rw [abs_of_pos ha] at h1
  have h2 := abs_le.mp (R.βκ_le j s hs hs')
  linarith [h2.1, h2.2, R.am_pos]

/-- Left slow layers have slope coefficient `|β|`. -/
theorem left_slow_rate (j : Fin r) (hj : j ∈ l3LeftSet S0 aq βq κ) (hjs : j ∈ S0) (s : ℝ) :
    -((aq j : ℝ) + (βq j : ℝ) * ((κ : ℝ) * s)) = |(βq j : ℝ)| * s ∧
      0 < -((βq j : ℝ) * (κ : ℝ)) := by
  rw [l3LeftSet_mem, ite_cond_eq_true _ _ (eq_true hjs)] at hj
  have hneg : (βq j : ℝ) * (κ : ℝ) < 0 := by exact_mod_cast hj
  rw [R.a_slow j hjs]
  constructor
  · rcases R.κ_cases with h | h
    · subst h
      have : (βq j : ℝ) < 0 := by simpa using hneg
      rw [abs_of_neg this]; push_cast; ring
    · subst h
      have : 0 < (βq j : ℝ) := by simp at hneg; exact_mod_cast hneg
      rw [abs_of_pos this]; push_cast; ring
  · linarith

/-- Right slow layers have slope coefficient `|β|`. -/
theorem right_slow_rate (j : Fin r) (hj : j ∉ l3LeftSet S0 aq βq κ) (hjs : j ∈ S0) (s : ℝ) :
    (aq j : ℝ) + (βq j : ℝ) * ((κ : ℝ) * s) = |(βq j : ℝ)| * s ∧ 0 < (βq j : ℝ) * (κ : ℝ) := by
  rw [l3LeftSet_mem, ite_cond_eq_true _ _ (eq_true hjs)] at hj
  have hβ0 : (βq j : ℝ) ≠ 0 := by exact_mod_cast R.β_slow j hjs
  have hκ0 : (κ : ℝ) ≠ 0 := by rcases R.κ_cases with h | h <;> simp [h]
  have hpos : 0 < (βq j : ℝ) * (κ : ℝ) := by
    have hnn : 0 ≤ (βq j : ℝ) * (κ : ℝ) := by
      have := not_lt.mp hj; exact_mod_cast this
    exact lt_of_le_of_ne hnn (mul_ne_zero hβ0 hκ0).symm
  rw [R.a_slow j hjs]
  constructor
  · rcases R.κ_cases with h | h
    · subst h
      have : 0 < (βq j : ℝ) := by simpa using hpos
      rw [abs_of_pos this]; push_cast; ring
    · subst h
      have : (βq j : ℝ) < 0 := by simp at hpos; exact_mod_cast hpos
      rw [abs_of_neg this]; push_cast; ring
  · exact hpos

end L3Rates

section Spec

variable (T : L3Setup k r S0) {aq βq : Fin r → ℚ} {κ : ℚ} (R : L3Rates S0 aq βq κ)

/-- Fast left layers. -/
def l3FastL (aq βq : Fin r → ℚ) (κ : ℚ) : Finset (Fin (leftCount (l3LeftSet S0 aq βq κ))) :=
  Finset.univ.filter fun i => partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i) ∉ S0

/-- Fast right layers. -/
def l3FastR (aq βq : Fin r → ℚ) (κ : ℚ) : Finset (Fin (rightCount (l3LeftSet S0 aq βq κ))) :=
  Finset.univ.filter fun i => partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i) ∉ S0

theorem l3_room (hβq : ∀ j, (βq j : ℝ) = T.β j)
    (o0r : Space k) (ho0r : ‖complexify o0r - T.o0‖ ≤ T.δ / 4) (pc : ℝ)
    (Amax : ℝ) (hA : 0 < Amax) (Rz ρη ρX : ℝ) (hρη : ρη ≤ T.δ / 4)
    (hρX : ρX * Real.exp (T.βmax * Rz) ≤ min T.r0 T.rF) (hAmax : |pc| + ρη ≤ Amax)
    (E : ComplexSpace (leftCount (l3LeftSet S0 aq βq κ)))
    (H : ComplexSpace (rightCount (l3LeftSet S0 aq βq κ))) (z : ℂ)
    (η : ComplexSpace (k + 1)) (hE : ‖E‖ < ρX) (hH : ‖H‖ < ρX) (hz : ‖z‖ < Rz)
    (hη : ‖η - complexify (Fin.snoc (α := fun _ => ℝ) o0r pc : Space (k + 1))‖ < ρη) :
    Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η ∈
      (logField (partitionEquiv (l3LeftSet S0 aq βq κ)) βq T.field Amax hA).domain := by
  have hηc : ∀ l, ‖η l - (((Fin.snoc (α := fun _ => ℝ) o0r pc : Space (k + 1)) l : ℝ) : ℂ)‖ < ρη :=
    fun l => lt_of_le_of_lt (norm_le_pi_norm
      (η - complexify (Fin.snoc (α := fun _ => ℝ) o0r pc : Space (k + 1))) l) hη
  have hβnn : 0 ≤ T.βmax := T.βmax_nonneg
  have hExp : ∀ j, ‖Complex.exp ((βq j : ℂ) * z)‖ ≤ Real.exp (T.βmax * Rz) := by
    intro j
    have h1 := norm_cexp_le (βq j : ℝ) z
    simp only [Complex.ofReal_ratCast] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    rw [hβq]
    exact mul_le_mul (T.β_le j) hz.le (norm_nonneg _) hβnn
  have hρX0 : 0 ≤ ρX := (norm_nonneg E).trans hE.le
  have hprof : ∀ j, ‖logProfiles (partitionEquiv (l3LeftSet S0 aq βq κ)) βq E H z j‖ <
      min T.r0 T.rF := by
    intro j
    simp only [logProfiles, norm_mul]
    have hEH : ‖Sum.elim E H ((partitionEquiv (l3LeftSet S0 aq βq κ)).symm j)‖ < ρX := by
      rcases (partitionEquiv (l3LeftSet S0 aq βq κ)).symm j with i | i
      · exact lt_of_le_of_lt (norm_le_pi_norm E i) hE
      · exact lt_of_le_of_lt (norm_le_pi_norm H i) hH
    calc _ ≤ ‖Sum.elim E H ((partitionEquiv (l3LeftSet S0 aq βq κ)).symm j)‖ *
          Real.exp (T.βmax * Rz) := mul_le_mul_of_nonneg_left (hExp j) (norm_nonneg _)
      _ < ρX * Real.exp (T.βmax * Rz) := mul_lt_mul_of_pos_right hEH (Real.exp_pos _)
      _ ≤ _ := hρX
  have hord : ‖(fun i => η (Fin.castSucc i)) - T.o0‖ < T.δ / 2 := by
    have hR : 0 < ρη := lt_of_le_of_lt (norm_nonneg _) hη
    have h1 : ‖(fun i => η (Fin.castSucc i)) - complexify o0r‖ < ρη := by
      refine (pi_norm_lt_iff hR).mpr fun i => ?_
      have := hηc (Fin.castSucc i)
      simpa [complexify, Fin.snoc_castSucc] using this
    calc ‖(fun i => η (Fin.castSucc i)) - T.o0‖ ≤
          ‖(fun i => η (Fin.castSucc i)) - complexify o0r‖ + ‖complexify o0r - T.o0‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < T.δ / 2 := by linarith
  have hr0 := T.r0_pos
  have hrF := T.rF_pos
  have hmem : ∀ Y : ComplexSpace r, (∀ j, ‖Y j‖ < min T.r0 T.rF) →
      Fin.append (Fin.append (fun i => η (Fin.castSucc i)) Y) (fun _ : Fin 1 => (0 : ℂ)) ∈ T.dom := by
    intro Y hY
    refine ⟨?_, ?_, ?_⟩
    · show ‖wo _ - T.o0‖ < T.δ / 2
      rw [wo_append]; exact hord
    · show ‖slowRestrict S0 (wy _)‖ < T.r0
      rw [wy_append]
      exact (pi_norm_lt_iff hr0).mpr fun i => lt_of_lt_of_le (hY _) (min_le_left _ _)
    · intro j _
      show ‖wy _ j‖ < T.rF
      rw [wy_append]
      exact lt_of_lt_of_le (hY j) (min_le_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · show ‖wAmp _ _ k (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η)‖ < Amax
    rw [wAmp_append]
    have h := hηc (Fin.last k)
    simp only [Fin.snoc_last] at h
    calc ‖η (Fin.last k)‖ ≤ ‖η (Fin.last k) - (pc : ℂ)‖ + ‖(pc : ℂ)‖ := by
          have := norm_add_le (η (Fin.last k) - (pc : ℂ)) (pc : ℂ); simpa using this
      _ < ρη + |pc| := by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact add_lt_add_of_lt_of_le h le_rfl
      _ ≤ Amax := by linarith
  · show logArgs _ βq _ ∈ T.dom
    simp only [logArgs, wOrd_append, wLeft_append, wRight_append, wState_append]
    exact hmem _ hprof
  · show logArgs0 _ ∈ T.dom
    simp only [logArgs0, wOrd_append]
    exact hmem 0 fun j => by simp; exact ⟨hr0, hrF⟩

/-- Factor arguments with an ordinary block near the center and small
profiles lie in the domain of the straightened factor. -/
theorem l3_args_mem (o : ComplexSpace k) (ho : ‖o - T.o0‖ < T.δ / 2) (Y : ComplexSpace r)
    (hY : ∀ j, ‖Y j‖ < min T.r0 T.rF) :
    Fin.append (Fin.append o Y) (fun _ : Fin 1 => (0 : ℂ)) ∈ T.dom := by
  refine ⟨?_, ?_, ?_⟩
  · show ‖wo _ - T.o0‖ < T.δ / 2
    rw [wo_append]; exact ho
  · show ‖slowRestrict S0 (wy _)‖ < T.r0
    rw [wy_append]
    exact (pi_norm_lt_iff T.r0_pos).mpr fun i => lt_of_lt_of_le (hY _) (min_le_left _ _)
  · intro j _
    show ‖wy _ j‖ < T.rF
    rw [wy_append]
    exact lt_of_lt_of_le (hY j) (min_le_right _ _)

/-- The straightened factor is one at arguments in its domain with vanishing
fast profiles. -/
theorem l3_value_one (w : ComplexSpace (k + r + 1)) (hw : w ∈ T.dom)
    (hY : ∀ j ∉ S0, wy w j = 0) : T.field.value w = 1 := by
  obtain ⟨-, -, hball, -, -, -⟩ := T.point_facts w hw
  obtain ⟨-, hne, -⟩ := T.slow_facts _ hball
  exact l3Value_fast_zero S0 T.F T.D T.Ws T.β T.Ψ w hY hne

/-- Fast-flatness of the small-slope logarithmic field. -/
theorem l3_flat (hβq : ∀ j, (βq j : ℝ) = T.β j)
    (o0r : Space k) (ho0r : ‖complexify o0r - T.o0‖ ≤ T.δ / 4) (pc : ℝ)
    (Amax : ℝ) (hA : 0 < Amax) (Rz ρη ρX : ℝ) (hρη : ρη ≤ T.δ / 4)
    (hρX : ρX * Real.exp (T.βmax * Rz) ≤ min T.r0 T.rF) (hAmax : |pc| + ρη ≤ Amax)
    (E : ComplexSpace (leftCount (l3LeftSet S0 aq βq κ)))
    (H : ComplexSpace (rightCount (l3LeftSet S0 aq βq κ))) (z : ℂ)
    (η : ComplexSpace (k + 1)) (hE : ‖E‖ < ρX) (hH : ‖H‖ < ρX) (hz : ‖z‖ < Rz)
    (hη : ‖η - complexify (Fin.snoc (α := fun _ => ℝ) o0r pc : Space (k + 1))‖ < ρη)
    (hEf : ∀ i ∈ l3FastL (S0 := S0) aq βq κ, E i = 0)
    (hHf : ∀ i ∈ l3FastR (S0 := S0) aq βq κ, H i = 0) :
    (logField (partitionEquiv (l3LeftSet S0 aq βq κ)) βq T.field Amax hA).value
      (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η) = 0 := by
  have hmemD := l3_room T hβq o0r ho0r pc Amax hA Rz ρη ρX hρη hρX hAmax E H z η hE hH hz hη
  obtain ⟨-, h1, h2⟩ := hmemD
  rw [logField_value]
  have hzero : ∀ j ∉ S0,
      logProfiles (partitionEquiv (l3LeftSet S0 aq βq κ)) βq E H z j = 0 := by
    intro j hj
    simp only [logProfiles]
    rcases hσ : (partitionEquiv (l3LeftSet S0 aq βq κ)).symm j with i | i
    · have hji : partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i) = j := by
        rw [← hσ]; simp
      have hi : i ∈ l3FastL (S0 := S0) aq βq κ := by
        simp only [l3FastL, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hji]; exact hj
      simp [hEf i hi]
    · have hji : partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i) = j := by
        rw [← hσ]; simp
      have hi : i ∈ l3FastR (S0 := S0) aq βq κ := by
        simp only [l3FastR, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hji]; exact hj
      simp [hHf i hi]
  have e1 : T.field.value (Fin.append (Fin.append (fun i => η (Fin.castSucc i))
      (logProfiles (partitionEquiv (l3LeftSet S0 aq βq κ)) βq E H z)) (fun _ : Fin 1 => (0 : ℂ))) = 1 := by
    apply l3_value_one T _ (by
      have h1' := h1
      simp only [Set.mem_preimage, logArgs, wOrd_append, wLeft_append, wRight_append,
        wState_append] at h1'
      exact h1')
    intro j hj; rw [wy_append]; exact hzero j hj
  have e2 : T.field.value (Fin.append (Fin.append (fun i => η (Fin.castSucc i)) (0 : ComplexSpace r))
      (fun _ : Fin 1 => (0 : ℂ))) = 1 := by
    apply l3_value_one T _ (by
      have h2' := h2
      simp only [Set.mem_preimage, logArgs0, wOrd_append] at h2'
      exact h2')
    intro j _; rw [wy_append]; rfl
  rw [e1, e2, sub_self, mul_zero]

/-- The logarithmic spec data of a small-slope cell. -/
def l3SpecData (hβq : ∀ j, (βq j : ℝ) = T.β j)
    (o0r : Space k) (ho0r : ‖complexify o0r - T.o0‖ ≤ T.δ / 4) (pc : ℝ)
    (Amax : ℝ) (hA : 0 < Amax) (Rz ρη ρX : ℝ) (hRz : 0 < Rz) (hρη0 : 0 < ρη) (hρX0 : 0 < ρX)
    (hρη : ρη ≤ T.δ / 4)
    (hρX : ρX * Real.exp (T.βmax * Rz) ≤ min T.r0 T.rF) (hAmax : |pc| + ρη ≤ Amax) :
    LogSpecData (leftCount (l3LeftSet S0 aq βq κ)) (rightCount (l3LeftSet S0 aq βq κ)) r k where
  σ := partitionEquiv (l3LeftSet S0 aq βq κ)
  a := aq
  β := βq
  κ := κ
  factor := T.field
  Amax := Amax
  Amax_pos := hA
  slope := R.slope
  slope_nonneg := R.slope_nonneg
  lower := R.am / 2
  lower_pos := by linarith [R.am_pos]
  fastL := l3FastL (S0 := S0) aq βq κ
  fastR := l3FastR (S0 := S0) aq βq κ
  left_fast := fun i hi => by
    rw [logLeftRates_rate]
    simp only [l3FastL, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact R.left_fast_rate _ (partitionEquiv_inl _ i) hi R.slope R.slope_nonneg le_rfl
  right_fast := fun i hi => by
    rw [logRightRates_rate]
    simp only [l3FastR, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact R.right_fast_rate _ (partitionEquiv_inr _ i) hi R.slope R.slope_nonneg le_rfl
  limit_pos := fun hs => by
    refine ⟨fun (i : Fin (leftCount (l3LeftSet S0 aq βq κ))) => ?_,
      fun (i : Fin (rightCount (l3LeftSet S0 aq βq κ))) => ?_⟩
    · rw [logLeftRates_rate]
      by_cases hj : partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i) ∈ S0
      · rw [(R.left_slow_rate _ (partitionEquiv_inl _ i) hj R.slope).1]
        have hβ0 : (βq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i)) : ℝ) ≠ 0 := by
          exact_mod_cast R.β_slow _ hj
        exact mul_pos (abs_pos.mpr hβ0) hs
      · linarith [R.left_fast_rate _ (partitionEquiv_inl _ i) hj R.slope R.slope_nonneg le_rfl,
          R.am_pos]
    · rw [logRightRates_rate]
      by_cases hj : partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i) ∈ S0
      · rw [(R.right_slow_rate _ (partitionEquiv_inr _ i) hj R.slope).1]
        have hβ0 : (βq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i)) : ℝ) ≠ 0 := by
          exact_mod_cast R.β_slow _ hj
        exact mul_pos (abs_pos.mpr hβ0) hs
      · linarith [R.right_fast_rate _ (partitionEquiv_inr _ i) hj R.slope R.slope_nonneg le_rfl,
          R.am_pos]
  zero_rates := fun _ => by
    refine ⟨fun (i : Fin (leftCount (l3LeftSet S0 aq βq κ))) => ?_,
      fun (i : Fin (rightCount (l3LeftSet S0 aq βq κ))) => ?_⟩
    · simp only [logLeftRates]
      by_cases hj : partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i) ∈ S0
      · have h := (R.left_slow_rate _ (partitionEquiv_inl _ i) hj 0).2
        rw [R.a_slow _ hj]
        refine ⟨le_refl _, fun _ => ?_⟩
        have : (0 : ℝ) < -((βq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i)) *
            κ : ℚ) : ℝ) := by push_cast; exact h
        exact_mod_cast this
      · have h := R.left_fast_rate _ (partitionEquiv_inl _ i) hj 0 le_rfl R.slope_nonneg
        simp only [mul_zero, add_zero] at h
        have hpos : (0 : ℝ) < -(aq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i)) : ℝ) := by
          linarith [R.am_pos]
        have hq : (0 : ℚ) < -aq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i)) := by
          exact_mod_cast hpos
        exact ⟨hq.le, fun h0 => absurd h0 hq.ne'⟩
    · simp only [logRightRates]
      by_cases hj : partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i) ∈ S0
      · have h := (R.right_slow_rate _ (partitionEquiv_inr _ i) hj 0).2
        rw [R.a_slow _ hj]
        refine ⟨le_refl _, fun _ => ?_⟩
        have : (0 : ℝ) < ((βq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i)) * κ : ℚ) : ℝ) := by
          push_cast; exact h
        exact_mod_cast this
      · have h := R.right_fast_rate _ (partitionEquiv_inr _ i) hj 0 le_rfl R.slope_nonneg
        simp only [mul_zero, add_zero] at h
        have hq : (0 : ℚ) < aq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i)) := by
          have : (0 : ℝ) < (aq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i)) : ℝ) := by
            linarith [R.am_pos]
          exact_mod_cast this
        exact ⟨hq.le, fun h0 => absurd h0 hq.ne'⟩
  stateRadius := Rz
  stateRadius_pos := hRz
  parameterCenter := Fin.snoc (α := fun _ => ℝ) o0r pc
  parameterRadius := ρη
  parameterRadius_pos := hρη0
  profileRadius := ρX
  profileRadius_pos := hρX0
  room := fun E H z η hE hH hz hη =>
    l3_room T hβq o0r ho0r pc Amax hA Rz ρη ρX hρη hρX hAmax E H z η hE hH hz hη
  flat := fun E H z η hE hH hz hη hEf hHf =>
    l3_flat T hβq o0r ho0r pc Amax hA Rz ρη ρX hρη hρX hAmax E H z η hE hH hz hη hEf hHf

end Spec

#print axioms L3Rates.left_fast_rate
#print axioms L3Rates.right_slow_rate
#print axioms l3SpecData

end Hilbert16.TerminalAnnuli
