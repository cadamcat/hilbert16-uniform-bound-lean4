import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.FormalGraphGevrey
import Hilbert16.AdditiveA.FormalSlopeGevrey
import Hilbert16.AdditiveA.Pending.FormalGraphAnalytic
import Hilbert16.AdditiveA.Pending.SchwarzOrder
import Hilbert16.AdditiveA.Pending.SlopeResidualOrder
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
/-! # The slope truncation residual at small `h` -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Let `K` dominate the constants of `formal_graph_gevrey` and
`formal_slope_gevrey` (`‖a_j‖, ‖s_j‖ ≤ K^(j+1) j!` on `formalRoom S (ρ₀/2) η₀`), and choose
`c = min (1 / (8 K)) (S.stateRadius / (64 (K + 1) ^ 2))`. For `‖h‖ ≤ 2 c / J` (and `j! ≤ J ^ j`
for `j < J`): `‖formalGraphTrunc S J Y h‖ ≤ S.stateRadius / 16`, so
`‖formalStateSlope S Y (…)‖ ≤ 4 B / S.stateRadius` (Cauchy for the derivative of the field
on the disk of radius `stateRadius / 2` about the state), and `‖∑_{j<J} s_j h ^ j‖ ≤ 2 K`.
The difference is analytic in `h` on `ball 0 (4 c / J)` (shrink `c` if needed), bounded by
`M = 4 B / S.stateRadius + 2 K` on `closedBall 0 (2 c / J)`, and vanishes to order `J`
(`formal_slope_residual_order`); `norm_le_of_iteratedDeriv_zero` with radius `c / J` gives
the bound. -/
private lemma formal_field_analyticAt (S : AdditiveASpec) {ρ₀ η₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hρS : ρ₀ ≤ S.profileRadius) (hηS : η₀ ≤ S.parameterRadius)
    {Y : FormalPoint S} (hY : Y ∈ formalRoom S (ρ₀ / 2) η₀) {v : ℂ}
    (hv : ‖v‖ < S.stateRadius) :
    AnalyticAt ℂ (formalField S Y) v := by
  let X : ComplexSpace S.slow.count := fun i =>
    Y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))
  let X' : ComplexSpace (S.slow.count + 1) := fun i =>
    Y (Fin.castAdd S.ordinaryDimension i)
  let η : ComplexSpace S.ordinaryDimension := fun i =>
    Y (Fin.natAdd (S.slow.count + 1) i)
  have hXle : ‖X‖ ≤ ‖X'‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm X' (Fin.castAdd 1 i)
  have hX : ‖X‖ < S.profileRadius := by
    apply hXle.trans_lt
    have hρ : ρ₀ / 2 ≤ S.profileRadius := by linarith
    exact hY.1.trans_le hρ
  have hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius := hY.2.trans_le hηS
  have hargs : AnalyticAt ℂ (fun u : ℂ => formalFieldArgs S Y u) v := by
    apply AnalyticAt.pi
    intro i
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i =>
        have hcoord : AnalyticAt ℂ
            (fun _ : ℂ => Y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))) v :=
          analyticAt_const
        simpa [formalFieldArgs] using hcoord
      | right i =>
        have hid : AnalyticAt ℂ (fun u : ℂ => u) v := analyticAt_id
        simpa [formalFieldArgs] using hid
    | right i =>
      have hcoord : AnalyticAt ℂ
          (fun _ : ℂ => Y (Fin.natAdd (S.slow.count + 1) i)) v := analyticAt_const
      simpa [formalFieldArgs] using hcoord
  have hdom : formalFieldArgs S Y v ∈ S.field.domain := by
    change Fin.append (Fin.append X (fun _ : Fin 1 => v)) η ∈ S.field.domain
    exact S.larger_room X v η hX hv hη
  have hfield : AnalyticAt ℂ S.field.value (formalFieldArgs S Y v) :=
    S.field.analytic _ hdom
  change AnalyticAt ℂ (fun u : ℂ => S.field.value (formalFieldArgs S Y u)) v
  exact hfield.comp hargs

private lemma formal_state_slope_analyticAt (S : AdditiveASpec) {ρ₀ η₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hρS : ρ₀ ≤ S.profileRadius) (hηS : η₀ ≤ S.parameterRadius)
    {Y : FormalPoint S} (hY : Y ∈ formalRoom S (ρ₀ / 2) η₀) {v : ℂ}
    (hv : ‖v‖ < S.stateRadius) :
    AnalyticAt ℂ (formalStateSlope S Y) v :=
  (formal_field_analyticAt S hρ₀ hρS hηS hY hv).deriv

private lemma formal_state_slope_small_bound (S : AdditiveASpec) {ρ₀ η₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hρS : ρ₀ ≤ S.profileRadius) (hηS : η₀ ≤ S.parameterRadius)
    {Y : FormalPoint S} (hY : Y ∈ formalRoom S (ρ₀ / 2) η₀) {v : ℂ}
    (hv : ‖v‖ ≤ S.stateRadius / 16) :
    ‖formalStateSlope S Y v‖ ≤ 4 * S.field.bound / S.stateRadius := by
  let ψ : ℂ → ℂ := formalField S Y
  have hψdiff : DifferentiableOn ℂ ψ (ball (0 : ℂ) S.stateRadius) := by
    intro u hu
    rw [mem_ball_zero_iff] at hu
    exact (formal_field_analyticAt S hρ₀ hρS hηS hY hu).differentiableAt.differentiableWithinAt
  have hψbound : ∀ u ∈ ball (0 : ℂ) S.stateRadius, ‖ψ u‖ ≤ S.field.bound := by
    intro u hu
    rw [mem_ball_zero_iff] at hu
    let X : ComplexSpace S.slow.count := fun i =>
      Y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))
    let X' : ComplexSpace (S.slow.count + 1) := fun i =>
      Y (Fin.castAdd S.ordinaryDimension i)
    let η : ComplexSpace S.ordinaryDimension := fun i =>
      Y (Fin.natAdd (S.slow.count + 1) i)
    have hXle : ‖X‖ ≤ ‖X'‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm X' (Fin.castAdd 1 i)
    have hX : ‖X‖ < S.profileRadius := by
      apply hXle.trans_lt
      have hρ : ρ₀ / 2 ≤ S.profileRadius := by linarith
      exact hY.1.trans_le hρ
    have hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius := hY.2.trans_le hηS
    have hdom : formalFieldArgs S Y u ∈ S.field.domain := by
      change Fin.append (Fin.append X (fun _ : Fin 1 => u)) η ∈ S.field.domain
      exact S.larger_room X u η hX hu hη
    simpa [ψ, formalField] using S.field.bounded _ hdom
  let r : ℝ := S.stateRadius / 2
  have hr : 0 < r := by dsimp [r]; exact half_pos S.stateRadius_positive
  have hd : DifferentiableOn ℂ ψ (ball v r) := hψdiff.mono (by
    intro w hw
    rw [mem_ball] at hw
    rw [mem_ball_zero_iff]
    have hwv : ‖w - v‖ < r := by simpa [dist_eq_norm] using hw
    have hv' : ‖v‖ < S.stateRadius := by nlinarith [S.stateRadius_positive]
    calc
      ‖w‖ ≤ ‖w - v‖ + ‖v‖ := by
        calc
          ‖w‖ = ‖(w - v) + v‖ := by congr 1; abel
          _ ≤ ‖w - v‖ + ‖v‖ := norm_add_le _ _
      _ < r + S.stateRadius / 16 := add_lt_add_of_lt_of_le hwv hv
      _ < S.stateRadius := by dsimp [r]; nlinarith [S.stateRadius_positive])
  have hmaps : MapsTo ψ (ball v r) (closedBall (ψ v) (2 * S.field.bound)) := by
    intro w hw
    rw [mem_ball] at hw
    have hwv : ‖w - v‖ < r := by simpa [dist_eq_norm] using hw
    have hw0 : ‖w‖ < S.stateRadius := by
      calc
        ‖w‖ ≤ ‖w - v‖ + ‖v‖ := by
          calc
            ‖w‖ = ‖(w - v) + v‖ := by congr 1; abel
            _ ≤ ‖w - v‖ + ‖v‖ := norm_add_le _ _
        _ < r + S.stateRadius / 16 := add_lt_add_of_lt_of_le hwv hv
        _ < S.stateRadius := by dsimp [r]; nlinarith [S.stateRadius_positive]
    have hψw := hψbound w (mem_ball_zero_iff.mpr hw0)
    have hψv : ‖ψ v‖ ≤ S.field.bound :=
      hψbound v (mem_ball_zero_iff.mpr (by nlinarith [S.stateRadius_positive]))
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc
      ‖ψ w - ψ v‖ ≤ ‖ψ w‖ + ‖ψ v‖ := norm_sub_le _ _
      _ ≤ S.field.bound + S.field.bound := add_le_add hψw hψv
      _ = 2 * S.field.bound := by ring
  have hcauchy := Complex.norm_deriv_le_div_of_mapsTo_ball hd hmaps hr
  change ‖deriv ψ v‖ ≤ 4 * S.field.bound / S.stateRadius
  calc
    ‖deriv ψ v‖ ≤ (2 * S.field.bound) / r := hcauchy
    _ = 4 * S.field.bound / S.stateRadius := by dsimp [r]; field_simp; ring

private lemma factorial_real_le_pow {j J : ℕ} (hj : j < J) :
    (j.factorial : ℝ) ≤ (J : ℝ) ^ j := by
  have hnat : j.factorial ≤ J ^ j := by
    calc
      j.factorial ≤ j ^ j := Nat.factorial_le_pow j
      _ ≤ J ^ j := Nat.pow_le_pow_left (Nat.le_of_lt hj) j
  exact_mod_cast hnat

private lemma sum_half_pow_le_two (n : ℕ) :
    (∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j) ≤ 2 := by
  have hformula : ∀ n : ℕ,
      (∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j) * (1 / 2) =
        1 - (1 / 2 : ℝ) ^ n := by
    intro n
    convert geom_sum_mul_of_le_one (x := (2 : ℝ)⁻¹) (by norm_num) n using 1 <;>
      norm_num [one_div, inv_pow]
  have hsum : (∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j) =
      2 * (1 - (1 / 2 : ℝ) ^ n) := by nlinarith [hformula n]
  rw [hsum]
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  nlinarith

/-- On the half formal room, for `‖h‖ ≤ c / J`, the slope of the field along
the formal graph truncation differs from the slope truncation by at most
`M (J ‖h‖ / c) ^ J`. -/
theorem formal_slope_residual_bound (S : AdditiveASpec) {ρ₀ η₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hηS : η₀ ≤ S.parameterRadius) :
    ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ J : ℕ, 1 ≤ J → ∀ X ∈ formalRoom S (ρ₀ / 2) η₀,
      ∀ h : ℂ, ‖h‖ ≤ c / J →
        ‖formalStateSlope S X (formalGraphTrunc S J X h) -
          ∑ j ∈ Finset.range J, formalSlope S j X * h ^ j‖ ≤ M * (J * ‖h‖ / c) ^ J := by
  obtain ⟨Kg, hKg, hGraph⟩ := formal_graph_gevrey S hρ₀ hρS hρ1 hη₀ hηS
  obtain ⟨Ks, hKs, hSlope⟩ := formal_slope_gevrey S hρ₀ hρS hρ1 hη₀ hηS
  let c : ℝ := min (min (1 / (8 * Kg)) (S.stateRadius / (64 * (Kg + 1) ^ 2)))
    (1 / (2 * Ks))
  let M : ℝ := 4 * S.field.bound / S.stateRadius + 2 * Ks + 1
  have hc : 0 < c := by
    dsimp [c]
    positivity [hKg, hKs, S.stateRadius_positive]
  have hM : 0 < M := by
    dsimp [M]
    positivity [hKs, S.field.bound_positive, S.stateRadius_positive]
  have hcKg : c ≤ 1 / (8 * Kg) := by
    dsimp [c]
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hcRad : c ≤ S.stateRadius / (64 * (Kg + 1) ^ 2) := by
    dsimp [c]
    exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hcKs : c ≤ 1 / (2 * Ks) := by
    dsimp [c]
    exact min_le_right _ _
  refine ⟨M, c, hM, hc, ?_⟩
  intro J hJ X hX h hsmallInput
  have hJpos : 0 < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hGraphRatio : 2 * Kg * c ≤ 1 / 4 := by
    calc
      2 * Kg * c ≤ 2 * Kg * (1 / (8 * Kg)) :=
        mul_le_mul_of_nonneg_left hcKg (by positivity)
      _ = 1 / 4 := by field_simp; ring
  have hSlopeRatio : Ks * c ≤ 1 / 2 := by
    calc
      Ks * c ≤ Ks * (1 / (2 * Ks)) := mul_le_mul_of_nonneg_left hcKs (by positivity)
      _ = 1 / 2 := by field_simp
  have hgraphSmall : ∀ z : ℂ, ‖z‖ ≤ 2 * c / J →
      ‖formalGraphTrunc S J X z‖ ≤ S.stateRadius / 16 := by
    intro z hz
    have hJz : (J : ℝ) * ‖z‖ ≤ 2 * c := by
      calc
        (J : ℝ) * ‖z‖ ≤ (J : ℝ) * (2 * c / J) :=
          mul_le_mul_of_nonneg_left hz (le_of_lt hJpos)
        _ = 2 * c := by field_simp
    let r : ℝ := 2 * Kg * c
    have hr0 : 0 ≤ r := by dsimp [r]; positivity
    have hrle : r ≤ 1 / 4 := by dsimp [r]; exact hGraphRatio
    have hrlt : r < 1 := by dsimp [r]; linarith
    have hGeom : (∑ j ∈ Finset.Ico 1 J, r ^ j) ≤ 2 * r := by
      let T : ℝ := ∑ j ∈ Finset.Ico 1 J, r ^ j
      have hsplit : (∑ j ∈ Finset.range J, r ^ j) = 1 + T := by
        simpa [T] using Finset.sum_range_eq_add_Ico (f := fun j : ℕ => r ^ j) (by omega : 0 < J)
      have hformula : (∑ j ∈ Finset.range J, r ^ j) * (1 - r) = 1 - r ^ J :=
        geom_sum_mul_of_le_one (by linarith [hrle]) J
      have htel : T * (1 - r) = r - r ^ J := by
        calc
          T * (1 - r) = ((1 + T) * (1 - r)) - (1 - r) := by ring
          _ = (1 - r ^ J) - (1 - r) := by rw [← hsplit, hformula]
          _ = r - r ^ J := by ring
      have hTnn : 0 ≤ T := Finset.sum_nonneg fun j hj => pow_nonneg hr0 j
      have hhalf : (1 / 2 : ℝ) ≤ 1 - r := by linarith [hrle]
      have hThalf : T * (1 / 2 : ℝ) ≤ T * (1 - r) :=
        mul_le_mul_of_nonneg_left hhalf hTnn
      have hrpow : 0 ≤ r ^ J := pow_nonneg hr0 J
      have hTsmall : T * (1 / 2 : ℝ) ≤ r := by
        calc
          T * (1 / 2 : ℝ) ≤ T * (1 - r) := hThalf
          _ = r - r ^ J := htel
          _ ≤ r := sub_le_self _ hrpow
      calc
        _ = T := rfl
        _ ≤ 2 * r := by nlinarith [hTsmall]
    have htrunc : formalGraphTrunc S J X z =
        ∑ j ∈ Finset.Ico 1 J, formalGraph S j X * z ^ j := by
      unfold formalGraphTrunc
      have hmem : 0 ∈ Finset.range J := Finset.mem_range.mpr (by omega)
      have herase : (Finset.range J).erase 0 = Finset.Ico 1 J := by
        ext j
        simp [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [← Finset.sum_erase_add _ _ hmem]
      simp [formalGraph_zero, herase]
    have hterm : ∀ j ∈ Finset.Ico 1 J,
        ‖formalGraph S j X * z ^ j‖ ≤ Kg * r ^ j := by
      intro j hj
      have hjmem : j < J := (Finset.mem_Ico.mp hj).2
      have hcoeff := (hGraph j X hX).1
      have hfac := factorial_real_le_pow hjmem
      have hbase : Kg * (J : ℝ) * ‖z‖ ≤ Kg * (2 * c) := by
        calc
          Kg * (J : ℝ) * ‖z‖ = Kg * ((J : ℝ) * ‖z‖) := by ring
          _ ≤ Kg * (2 * c) := mul_le_mul_of_nonneg_left hJz (by positivity)
      have hbase' : Kg * (J : ℝ) * ‖z‖ ≤ 2 * Kg * c := by
        calc
          Kg * (J : ℝ) * ‖z‖ ≤ Kg * (2 * c) := hbase
          _ = 2 * Kg * c := by ring
      calc
        ‖formalGraph S j X * z ^ j‖ = ‖formalGraph S j X‖ * ‖z‖ ^ j := by
          rw [norm_mul, norm_pow]
        _ ≤ (Kg ^ (j + 1) * (j.factorial : ℝ)) * ‖z‖ ^ j :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ ≤ Kg ^ (j + 1) * (J : ℝ) ^ j * ‖z‖ ^ j := by gcongr
        _ = Kg * (Kg * (J : ℝ) * ‖z‖) ^ j := by
          rw [pow_succ]
          ring
        _ ≤ Kg * (2 * Kg * c) ^ j := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ (by positivity) hbase' j
        _ = Kg * r ^ j := by dsimp [r]
    have hKg2 : Kg ^ 2 ≤ (Kg + 1) ^ 2 := by nlinarith [hKg]
    have hratio : Kg ^ 2 / (Kg + 1) ^ 2 ≤ 1 :=
      div_le_one_of_le₀ hKg2 (by positivity)
    have hrad : 4 * Kg ^ 2 * c ≤ S.stateRadius / 16 := by
      calc
        4 * Kg ^ 2 * c ≤ 4 * Kg ^ 2 * (S.stateRadius / (64 * (Kg + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcRad (by positivity)
        _ = S.stateRadius / 16 * (Kg ^ 2 / (Kg + 1) ^ 2) := by
          field_simp
          ring
        _ ≤ S.stateRadius / 16 := by
          have hRnonneg : 0 ≤ S.stateRadius / 16 :=
            div_nonneg S.stateRadius_positive.le (by norm_num)
          calc
            S.stateRadius / 16 * (Kg ^ 2 / (Kg + 1) ^ 2) ≤
                S.stateRadius / 16 * 1 := mul_le_mul_of_nonneg_left hratio hRnonneg
            _ = S.stateRadius / 16 := by ring
    calc
      ‖formalGraphTrunc S J X z‖ =
          ‖∑ j ∈ Finset.Ico 1 J, formalGraph S j X * z ^ j‖ := by rw [htrunc]
      _ ≤ ∑ j ∈ Finset.Ico 1 J, ‖formalGraph S j X * z ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Ico 1 J, Kg * r ^ j := Finset.sum_le_sum hterm
      _ = Kg * ∑ j ∈ Finset.Ico 1 J, r ^ j := by rw [Finset.mul_sum]
      _ ≤ Kg * (2 * r) := mul_le_mul_of_nonneg_left hGeom (by positivity)
      _ ≤ S.stateRadius / 16 := by
        dsimp [r]
        nlinarith [hrad]
  have hSlopePoly : ∀ z : ℂ, ‖z‖ ≤ c / J →
      ‖∑ j ∈ Finset.range J, formalSlope S j X * z ^ j‖ ≤ 2 * Ks := by
    intro z hz
    have hJz : (J : ℝ) * ‖z‖ ≤ c := by
      calc
        (J : ℝ) * ‖z‖ ≤ (J : ℝ) * (c / J) :=
          mul_le_mul_of_nonneg_left hz (le_of_lt hJpos)
        _ = c := by field_simp
    have hterm : ∀ j ∈ Finset.range J,
        ‖formalSlope S j X * z ^ j‖ ≤ Ks * (1 / 2 : ℝ) ^ j := by
      intro j hj
      have hjmem : j < J := Finset.mem_range.mp hj
      have hcoeff : ‖formalSlope S j X‖ ≤ Ks ^ (j + 1) * (j.factorial : ℝ) :=
        hSlope j X hX
      have hfac := factorial_real_le_pow hjmem
      have hbase : Ks * (J : ℝ) * ‖z‖ ≤ Ks * c := by
        calc
          Ks * (J : ℝ) * ‖z‖ = Ks * ((J : ℝ) * ‖z‖) := by ring
          _ ≤ Ks * c := mul_le_mul_of_nonneg_left hJz (by positivity)
      have hbase' : Ks * (J : ℝ) * ‖z‖ ≤ 1 / 2 := hbase.trans hSlopeRatio
      calc
        ‖formalSlope S j X * z ^ j‖ = ‖formalSlope S j X‖ * ‖z‖ ^ j := by
          rw [norm_mul, norm_pow]
        _ ≤ (Ks ^ (j + 1) * (j.factorial : ℝ)) * ‖z‖ ^ j :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ ≤ Ks ^ (j + 1) * (J : ℝ) ^ j * ‖z‖ ^ j := by gcongr
        _ = Ks * (Ks * (J : ℝ) * ‖z‖) ^ j := by
          rw [pow_succ]
          ring
        _ ≤ Ks * (1 / 2 : ℝ) ^ j := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ (by positivity) hbase' j
    calc
      ‖∑ j ∈ Finset.range J, formalSlope S j X * z ^ j‖ ≤
          ∑ j ∈ Finset.range J, ‖formalSlope S j X * z ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range J, Ks * (1 / 2 : ℝ) ^ j := Finset.sum_le_sum hterm
      _ = Ks * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by rw [Finset.mul_sum]
      _ ≤ Ks * 2 := mul_le_mul_of_nonneg_left (sum_half_pow_le_two J) hKs.le
      _ = 2 * Ks := by ring
  let ρ : ℝ := c / J
  let ρ' : ℝ := 2 * c / J
  let f : ℂ → ℂ := fun z => formalStateSlope S X (formalGraphTrunc S J X z) -
      ∑ j ∈ Finset.range J, formalSlope S j X * z ^ j
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρρ' : ρ < ρ' := by
    dsimp [ρ, ρ']
    exact div_lt_div_of_pos_right (by linarith [hc]) hJpos
  have hf : DifferentiableOn ℂ f (ball (0 : ℂ) ρ') := by
    intro z hz
    have hz' : ‖z‖ ≤ ρ' := by
      rw [mem_ball_zero_iff] at hz
      exact hz.le
    have hsmall := hgraphSmall z (by simpa [ρ'] using hz')
    have hv : ‖formalGraphTrunc S J X z‖ < S.stateRadius := by
      have hsmall' : S.stateRadius / 16 < S.stateRadius := by linarith [S.stateRadius_positive]
      exact hsmall.trans_lt hsmall'
    have hslope : DifferentiableAt ℂ (formalStateSlope S X)
        (formalGraphTrunc S J X z) :=
      (formal_state_slope_analyticAt S hρ₀ hρS hηS hX hv).differentiableAt
    have hpoly : DifferentiableAt ℂ
        (fun w : ℂ => formalGraphTrunc S J X w) z := by
      unfold formalGraphTrunc
      fun_prop
    have hcomp : DifferentiableAt ℂ
        (fun w : ℂ => formalStateSlope S X (formalGraphTrunc S J X w)) z :=
      hslope.comp z hpoly
    have hsum : DifferentiableAt ℂ
        (fun w : ℂ => ∑ j ∈ Finset.range J, formalSlope S j X * w ^ j) z := by
      fun_prop
    change DifferentiableWithinAt ℂ f (ball (0 : ℂ) ρ') z
    have hdiffAt : DifferentiableAt ℂ f z := by
      change DifferentiableAt ℂ
        ((fun w : ℂ => formalStateSlope S X (formalGraphTrunc S J X w)) -
          (fun w : ℂ => ∑ j ∈ Finset.range J, formalSlope S j X * w ^ j)) z
      exact hcomp.sub hsum
    exact hdiffAt.differentiableWithinAt
  have hXfull : X ∈ formalRoom S ρ₀ η₀ :=
    formalRoom_mono S (by linarith) hX
  have hOrder0 := formal_slope_residual_order S hρ₀ hρS hρ1 hη₀ hηS J hXfull
  have hOrder : ∀ k < J, iteratedDeriv k f 0 = 0 := by
    intro k hk
    simpa [f] using hOrder0 k hk
  have hMbound : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖f z‖ ≤ M := by
    intro z hz
    have hz' : ‖z‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm, ρ] using hz
    have hzGraph : ‖z‖ ≤ 2 * c / J := by
      calc
        ‖z‖ ≤ c / J := by simpa [ρ] using hz'
        _ ≤ 2 * c / J := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hJpos)
          linarith
    have hsmall := hgraphSmall z hzGraph
    have hslope := formal_state_slope_small_bound S hρ₀ hρS hηS hX hsmall
    have hpoly := hSlopePoly z (by simpa [ρ] using hz')
    calc
      ‖f z‖ ≤ ‖formalStateSlope S X (formalGraphTrunc S J X z)‖ +
          ‖∑ j ∈ Finset.range J, formalSlope S j X * z ^ j‖ := norm_sub_le _ _
      _ ≤ 4 * S.field.bound / S.stateRadius + 2 * Ks := add_le_add hslope hpoly
      _ ≤ M := by dsimp [M]; linarith
  have hz' : ‖h‖ ≤ ρ := by simpa [ρ] using hsmallInput
  have hSchwarz := norm_le_of_iteratedDeriv_zero (f := f) (ρ := ρ) (ρ' := ρ')
    (M := M) (J := J) hρ hρρ' hf hOrder hMbound hz'
  have hratio : ‖h‖ / ρ = (J : ℝ) * ‖h‖ / c := by
    dsimp [ρ]
    field_simp [ne_of_gt hc, ne_of_gt hJpos]
  calc
    ‖formalStateSlope S X (formalGraphTrunc S J X h) -
        ∑ j ∈ Finset.range J, formalSlope S j X * h ^ j‖ = ‖f h‖ := by rfl
    _ ≤ M * (‖h‖ / ρ) ^ J := hSchwarz
    _ = M * (J * ‖h‖ / c) ^ J := by rw [hratio]

end Hilbert16.AdditiveA
