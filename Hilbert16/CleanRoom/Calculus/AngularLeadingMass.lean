import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BackgroundJetComparison
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.PackageProofs.BackgroundSensitivity.LeadingDerivative
/-! # Leading derivative mass on a prepared angular column -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint
open Hilbert16.PackageProofs.BackgroundSensitivity

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Positive leading coefficients and finite gap tests dominate all remaining
terms of the real differentiated flag relation. The bound is pointwise and
uses the same numerical tests for all paths of this signature.
See `02-flags.tex:366–407,751–760` and `04-calculus.tex:798–802`. -/
theorem leadingMass_le_of_column_gaps (G : AngularGeometry P) (sign : Bool)
    (band i firstChild : Fin m) {u M : ℝ} (hu : (G.room sign band).start < u)
    (dep : i ∉ Set.range F.freeNode) (positive : 0 < F.coefficient i firstChild)
    (earlier : ∀ l, l < firstChild → F.coefficient i l = 0)
    (derivative : |deriv (fun v => P.referenceBackground v i) u| ≤ M)
    (speed : 4 * M / F.coefficient i firstChild ≤ P.rate firstChild u)
    (gaps : ∀ l, firstChild < l →
      Real.log (2 * ((∑ j, |F.coefficient i j|) + 1) / F.coefficient i firstChild) ≤
        P.referenceLog firstChild u - P.referenceLog l u) :
    (∑ l, |F.coefficient i l| * (Real.exp (P.referenceLog l u) * P.rate l u)) ≤
      (4 * (∑ j, |F.coefficient i j|) / F.coefficient i firstChild) * P.rate i u := by
  let c := F.coefficient i firstChild
  let total := ∑ j, |F.coefficient i j|
  let ε := c / (2 * (total + 1))
  let term := fun l => Real.exp (P.referenceLog l u) * P.rate l u
  have hc : 0 < c := positive
  have total_nonneg : 0 ≤ total := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have c_le : c ≤ total := by
    change F.coefficient i firstChild ≤ total
    rw [← abs_of_pos positive]
    exact Finset.single_le_sum (f := fun l => |F.coefficient i l|)
      (fun l _ => abs_nonneg _) (Finset.mem_univ firstChild)
  have ε_pos : 0 < ε := div_pos positive (by positivity)
  have ε_le : ε ≤ 1 := (div_le_one (by positivity : 0 < 2 * (total + 1))).mpr (by linarith)
  have total_ε : total * ε ≤ c / 2 := by
    calc
      _ ≤ (total + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) ε_pos.le
      _ = c / 2 := by
        have denominator : 0 < total + 1 := by linarith
        dsimp only [ε]
        field_simp [denominator.ne'] <;> ring
  have started : G.commonStart < u := (G.common_start sign band) ▸ hu
  have posRate (l : Fin m) : 0 < P.rate l u := G.rates_positive sign l u (by
    rw [G.common_start]; exact started)
  have term_nonneg (l : Fin m) : 0 ≤ term l :=
    mul_nonneg (Real.exp_pos _).le (posRate l).le
  have leading_ge : P.rate firstChild u ≤ term firstChild := by
    have log_pos := G.reference_positive sign band firstChild u hu
    exact le_mul_of_one_le_left (posRate _).le (Real.one_le_exp (by linarith))
  have term_le (l : Fin m) (hl : firstChild < l) : term l ≤ ε * term firstChild := by
    have gap := gaps l hl
    change Real.log (2 * (total + 1) / c) ≤ _ at gap
    have ratio : Real.exp (P.referenceLog l u - P.referenceLog firstChild u) ≤ ε := by
      calc
        _ ≤ Real.exp (-Real.log (2 * (total + 1) / c)) := Real.exp_le_exp.mpr (by linarith)
        _ = ε := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have moduli : Real.exp (P.referenceLog l u) ≤ ε * Real.exp (P.referenceLog firstChild u) := by
      calc
        _ = Real.exp (P.referenceLog l u - P.referenceLog firstChild u) *
              Real.exp (P.referenceLog firstChild u) := by rw [← Real.exp_add, sub_add_cancel]
        _ ≤ _ := mul_le_mul_of_nonneg_right ratio (Real.exp_pos _).le
    change Real.exp (P.referenceLog l u) * P.rate l u ≤
      ε * (Real.exp (P.referenceLog firstChild u) * P.rate firstChild u)
    rw [← mul_assoc]
    exact mul_le_mul moduli (G.real_rate_order sign band firstChild l u hu hl).le
      (posRate l).le (mul_nonneg ε_pos.le (Real.exp_pos _).le)
  have off (l : Fin m) (ne : l ≠ firstChild) :
      |F.coefficient i l| * term l ≤ |F.coefficient i l| * (ε * term firstChild) := by
    rcases lt_or_gt_of_ne ne with hl | hl
    · simp [earlier l hl]
    · exact mul_le_mul_of_nonneg_left (term_le l hl) (abs_nonneg _)
  have upper : (∑ l, |F.coefficient i l| * term l) ≤ total * term firstChild := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases ne : l = firstChild
    · rw [ne]
    exact (off l ne).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (term_nonneg _) ε_le) (abs_nonneg _))
  have remainder : -(total * (ε * term firstChild)) ≤
      ∑ l ∈ Finset.univ.erase firstChild, F.coefficient i l * term l := by
    calc
      _ ≤ -∑ l ∈ Finset.univ.erase firstChild, |F.coefficient i l| * (ε * term firstChild) := by
        rw [← Finset.sum_mul]
        exact neg_le_neg (mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => abs_nonneg _))
          (mul_nonneg ε_pos.le (term_nonneg _)))
      _ ≤ _ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun l hl => ?_
        calc
          _ ≤ -(|F.coefficient i l| * term l) := neg_le_neg (off l (Finset.ne_of_mem_erase hl))
          _ = -|F.coefficient i l| * term l := by rw [neg_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (neg_abs_le _) (term_nonneg _)
  have hpath : P.start < u := G.path_start.trans_lt started
  have eq := rate_eq_of_dependent P dep hpath
  have split := Finset.add_sum_erase Finset.univ
    (fun l => F.coefficient i l * term l) (Finset.mem_univ firstChild)
  change P.rate i u = (∑ l, F.coefficient i l * term l) +
    deriv (fun v => P.referenceBackground v i) u at eq
  rw [← split] at eq
  have pay_remainder : total * (ε * term firstChild) ≤ c * term firstChild / 2 := by
    have h := mul_le_mul_of_nonneg_right total_ε (term_nonneg firstChild)
    convert h using 1 <;> ring
  have pay_derivative : M ≤ c * term firstChild / 4 := by
    have h := (div_le_iff₀ positive).mp (speed.trans leading_ge)
    change 4 * M ≤ term firstChild * c at h
    rw [mul_comm (term firstChild) c] at h
    linarith only [h]
  have lower : c * term firstChild / 4 ≤ P.rate i u := by
    change P.rate i u = (c * term firstChild +
      ∑ l ∈ Finset.univ.erase firstChild, F.coefficient i l * term l) +
      deriv (fun v => P.referenceBackground v i) u at eq
    linarith only [eq, remainder, pay_remainder, pay_derivative, (abs_le.mp derivative).1]
  change (∑ l, |F.coefficient i l| * term l) ≤ (4 * total / c) * P.rate i u
  refine upper.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ positive]
  have h := mul_le_mul_of_nonneg_left lower total_nonneg
  nlinarith only [h]

#print axioms leadingMass_le_of_column_gaps

variable {n : ℕ} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- A single speed and logarithmic gap cutoff bounds the leading mass of
every dependent node in a controlled family. The reference supplies the
background derivative bound at each actual column.
See `02-flags.tex:366–407,751–760` and `04-calculus.tex:46–72,798–802`. -/
theorem controlledFamily_leadingMass (A : ControlledPacketTests F b R ι) :
    ∃ K : ℝ, 0 < K ∧ ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a sign band z, z ∈ ((A.test a).geometry.room sign band).domain →
        H.Ready (A.test a).path z.re →
        (∀ l, 1 ≤ (A.test a).path.rate l z.re) ∧
        ∀ i, i ∉ Set.range F.freeNode →
          (∑ l, |F.coefficient i l| *
            (Real.exp ((A.test a).path.referenceLog l z.re) * (A.test a).path.rate l z.re)) ≤
            K * (A.test a).path.rate i z.re := by
  classical
  let total := fun i : Fin m => ∑ j : Fin m, |F.coefficient i j|
  let invTotal := fun i : Fin m => ∑ j : Fin m, |F.coefficient i j|⁻¹
  let S : ℝ := 1 + ∑ i : Fin m, total i
  let C : ℝ := 1 + ∑ i : Fin m, invTotal i
  have S_pos : 0 < S := by dsimp [S, total]; positivity
  have C_pos : 0 < C := by dsimp [C, invTotal]; positivity
  let speedFloor := max 1 (4 * A.commonBound * C)
  let gapFloor := Real.log (2 * S * C)
  let speed := fun l : Fin m => (RateExpression.speed l, speedFloor)
  let gap := fun j l : Fin m =>
    (RateExpression.add (.logarithm j) (.mul (.constant (-1)) (.logarithm l)), gapFloor)
  let later := fun j : Fin m => (List.finRange m).filter fun l => decide (j < l)
  let H : RateThreshold m := ⟨(List.finRange m).map speed ++
    (List.finRange m).flatMap (fun j => (later j).map (gap j))⟩
  refine ⟨4 * S * C, by positivity, H, ?_, ?_⟩
  · intro e he
    change e ∈ (List.finRange m).map speed ++
      (List.finRange m).flatMap (fun j => (later j).map (gap j)) at he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
      exact Or.inr (Or.inl ⟨j, rfl⟩)
    · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp he
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hj
      have jl : j < l := of_decide_eq_true (List.mem_filter.mp hl).2
      exact Or.inr (Or.inr (Or.inl ⟨j, l, jl, rfl⟩))
  intro a sign band z inside ready
  let T := A.test a
  let G := T.geometry
  have speed_ready (j : Fin m) : speedFloor ≤ T.path.rate j z.re :=
    ready (speed j) (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
  have gap_ready (j l : Fin m) (jl : j < l) :
      gapFloor ≤ T.path.referenceLog j z.re - T.path.referenceLog l z.re := by
    have mem : gap j l ∈ H.comparisons := List.mem_append_right _
      (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_map.mpr
        ⟨l, List.mem_filter.mpr ⟨List.mem_finRange l, decide_eq_true jl⟩, rfl⟩⟩)
    simpa only [gap, RateExpression.eval, neg_one_mul, sub_eq_add_neg] using ready (gap j l) mem
  refine ⟨fun l => (le_max_left _ _).trans (speed_ready l), fun i dep => ?_⟩
  obtain ⟨j, _, positive, earlier⟩ := F.leading i dep
  have row : total i + 1 ≤ S := by
    have le : total i ≤ ∑ j : Fin m, total j :=
      Finset.single_le_sum (f := total) (fun l _ => by dsimp [total]; positivity) (Finset.mem_univ i)
    dsimp only [S]
    linarith
  have inv : (F.coefficient i j)⁻¹ ≤ C := by
    have entry : |F.coefficient i j|⁻¹ ≤ invTotal i :=
      Finset.single_le_sum (f := fun l : Fin m => |F.coefficient i l|⁻¹)
        (fun _ _ => by positivity) (Finset.mem_univ j)
    have rows : invTotal i ≤ ∑ j : Fin m, invTotal j :=
      Finset.single_le_sum (f := invTotal) (fun l _ => by dsimp [invTotal]; positivity) (Finset.mem_univ i)
    rw [abs_of_pos positive] at entry
    exact entry.trans (rows.trans (le_add_of_nonneg_left zero_le_one))
  have speedJ : 4 * A.commonBound / F.coefficient i j ≤ T.path.rate j z.re := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left inv (by positivity [A.commonBound_positive])).trans
      ((le_max_right _ _).trans (speed_ready j))
  have gapJ (l : Fin m) (jl : j < l) :
      Real.log (2 * (total i + 1) / F.coefficient i j) ≤
        T.path.referenceLog j z.re - T.path.referenceLog l z.re := by
    refine (Real.log_le_log (by dsimp [total]; positivity) ?_).trans (gap_ready j l jl)
    rw [div_eq_mul_inv]
    have first := mul_le_mul_of_nonneg_left row (show (0 : ℝ) ≤ 2 by norm_num)
    exact mul_le_mul first inv (by positivity) (by positivity)
  have derivative := controlledBackground_reference_derivative_le A a sign band i inside
  have mass := leadingMass_le_of_column_gaps G sign band i j inside.1 dep positive earlier
    derivative speedJ gapJ
  have total_le : total i ≤ S := (le_add_of_nonneg_right zero_le_one).trans row
  have coefficient : 4 * total i / F.coefficient i j ≤ 4 * S * C := by
    rw [div_eq_mul_inv]
    exact mul_le_mul (mul_le_mul_of_nonneg_left total_le (by norm_num)) inv (by positivity) (by positivity)
  exact mass.trans (mul_le_mul_of_nonneg_right coefficient
    (zero_le_one.trans ((le_max_left _ _).trans (speed_ready i))))

#print axioms controlledFamily_leadingMass

end Hilbert16.CleanRoom
