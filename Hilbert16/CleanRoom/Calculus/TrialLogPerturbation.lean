import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularLeadingMass
import Hilbert16.CleanRoom.Calculus.AngularLogStability
import Hilbert16.CleanRoom.Calculus.Targets
/-! # The logarithms of a trial and of its reference member

The order of the common real jets is an explicit number, fixed by the wanted powers alone, before
the family. The numerical threshold depends on the family and on the constants.
Source: `02-flags.tex:735–774`; `04-calculus.tex:795–812,827–831,927–939`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- Finitely many common thresholds combine into one. -/
theorem CommonFar.flat {A : ControlledPacketTests F b R ι} {κ : Type} (l : List κ) (H : κ → RateThreshold m)
    (each : ∀ a ∈ l, CommonFar A (H a)) : CommonFar A ⟨l.flatMap fun a => (H a).comparisons⟩ := by
  intro e he
  obtain ⟨a, mem, used⟩ := List.mem_flatMap.mp he
  exact each a mem e used

theorem RateThreshold.ready_flat {P : FreePath F} {u : ℝ} {κ : Type} (l : List κ) (H : κ → RateThreshold m)
    (ready : RateThreshold.Ready ⟨l.flatMap fun a => (H a).comparisons⟩ P u) {a : κ} (mem : a ∈ l) :
    (H a).Ready P u :=
  fun e he => ready e (List.mem_flatMap.mpr ⟨a, mem, he⟩)

/-- One common threshold makes the family error small and all logarithms, gaps and rates large.
Source: `02-flags.tex:409–419`; `04-calculus.tex:46–72`. -/
theorem controlledFamily_lateFloors (A : ControlledPacketTests F b R ι) (floor : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ a u, (A.test a).path.start < u → H.Ready (A.test a).path u →
      A.geometry_error.value u ≤ ε ∧
        (∀ i, floor ≤ (A.test a).path.referenceLog i u ∧ floor ≤ (A.test a).path.rate i u) ∧
        ∀ i j, i < j → floor ≤ (A.test a).path.referenceLog i u - (A.test a).path.referenceLog j u := by
  obtain ⟨U, small⟩ := eventually_atTop.mp (A.geometry_error.tends_zero.eventually (Iio_mem_nhds hε))
  let gap := fun i j : Fin m =>
    (RateExpression.add (.logarithm i) (.mul (.constant (-1)) (.logarithm j)), floor)
  let later := fun i : Fin m => (List.finRange m).filter fun j => decide (i < j)
  let H : RateThreshold m := ⟨(List.finRange m).map (fun j => (.logarithm j, max floor (Real.exp U))) ++
    ((List.finRange m).map (fun j => (.speed j, floor)) ++
      (List.finRange m).flatMap fun i => (later i).map (gap i))⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
      exact Or.inl ⟨j, rfl⟩
    rcases List.mem_append.mp he with he | he
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
      exact Or.inr (Or.inl ⟨j, rfl⟩)
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp he
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      exact Or.inr (Or.inr (Or.inl ⟨i, j, of_decide_eq_true (List.mem_filter.mp hj).2, rfl⟩))
  intro a u started ready
  have logs (i : Fin m) : max floor (Real.exp U) ≤ (A.test a).path.referenceLog i u :=
    ready (.logarithm i, max floor (Real.exp U))
      (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
  have speeds (i : Fin m) : floor ≤ (A.test a).path.rate i u :=
    ready (.speed i, floor) (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))
  refine ⟨?_, fun i => ⟨(le_max_left _ _).trans (logs i), speeds i⟩, fun i j ij => ?_⟩
  swap
  · have mem : gap i j ∈ H.comparisons := List.mem_append_right _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr
        ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true ij⟩, rfl⟩⟩))
    simpa only [gap, RateExpression.eval, neg_one_mul, sub_eq_add_neg] using ready (gap i j) mem
  have clock := (le_max_right floor _).trans (logs (A.test a).path.smallestNode)
  rw [(A.test a).path.smallest_log u started] at clock
  exact (small u (Real.exp_le_exp.mp clock)).le

/-- Backgrounds which agree at a column to an explicit order, up to a factor below one, have logarithms which agree up
to the prescribed powers of the logarithm and of the speed of the band and up to the same factor.
Source: `02-flags.tex:735–774`; `04-calculus.tex:795–812,827–831`. -/
theorem controlledFamily_logPerturbation_scaled (A : ControlledPacketTests F b R ι) (band : Fin m)
    (margin speedMargin : ℕ) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a sign z, z ∈ ((A.test a).geometry.room sign band).domain → H.Ready (A.test a).path z.re →
        ∀ (Q : FreePath F) (D : BandDetermination Q), z ∈ D.domain →
        Q.freeLog z = (A.test a).path.freeLog z → ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
        (∀ l, band ≤ l → ‖D.background z l - ((A.test a).geometry.determination sign band).background z l‖ ≤
          τ * (L * |z.im| ^ (margin + speedMargin + 2))) →
        ∀ l, band ≤ l → ‖D.logarithm l z - ((A.test a).geometry.determination sign band).logarithm l z‖ ≤
          τ * (ε / ((1 + (A.test a).path.referenceLog band z.re) ^ margin *
            ((A.test a).path.rate band z.re) ^ speedMargin)) := by
  obtain ⟨K, hK, Hmass, commonMass, leading⟩ := controlledFamily_leadingMass A
  let base : ℝ := 1 + Real.exp 2 * K
  have base_ge : 1 ≤ base := le_add_of_nonneg_right (by positivity)
  have base_pos : 0 < base := zero_lt_one.trans_le base_ge
  let allowed := min 1 ε
  have allowed_pos : 0 < allowed := lt_min zero_lt_one hε
  let W := A.commonBound
  have W0 : 0 < W := A.commonBound_positive
  let degree := margin + speedMargin + 2
  let budget := base ^ m * L * W ^ degree * (2 * W) ^ margin
  obtain ⟨Hlate, commonLate, floors⟩ := controlledFamily_lateFloors A (max 1 (budget / allowed)) one_pos
  refine ⟨⟨Hmass.comparisons ++ Hlate.comparisons⟩, commonMass.append commonLate, ?_⟩
  intro a sign z inside ready Q D hD freeAt τ τ0 τ1 background l retained
  obtain ⟨massReady, lateReady⟩ := (RateThreshold.ready_append _ _).mp ready
  let T := A.test a
  let G := T.geometry
  let r := T.path.rate band z.re
  let f := T.path.referenceLog band z.re
  let δ₁ := L * |z.im| ^ degree
  let δ := τ * δ₁
  let divisor := (1 + f) ^ margin * r ^ speedMargin
  have hδ₁ : 0 ≤ δ₁ := mul_nonneg hL (pow_nonneg (abs_nonneg _) _)
  have hδ : 0 ≤ δ := mul_nonneg τ0 hδ₁
  have pathStarted : T.path.start < z.re := G.path_start.trans_lt ((G.common_start sign band) ▸ inside.1)
  obtain ⟨error, large, -⟩ := floors a z.re pathStarted lateReady
  have angularError : G.error.value z.re ≤ 1 := (A.geometry_error_le_of_mem_room inside).trans error
  have referenceRe (i : Fin m) (hi : band ≤ i) :
      ((G.determination sign band).logarithm i z).re ≤ T.path.referenceLog i z.re + 1 := by
    have reError := (abs_le.mp (G.angular_real sign band i z hi inside)).2
    linarith
  obtain ⟨rate_ge, mass⟩ := leading a sign band z inside massReady
  have rate_le (i : Fin m) (hi : band ≤ i) : T.path.rate i z.re ≤ r := by
    rcases lt_or_eq_of_le hi with later | same
    · exact (G.real_rate_order sign band band i z.re inside.1 later).le
    · simp [r, same]
  have r1 : 1 ≤ r := rate_ge band
  have r0 : 0 < r := zero_lt_one.trans_le r1
  have fgt : 1 < f := G.reference_positive sign band band z.re inside.1
  have fMargin : 1 + f ≤ 2 * W * r := by
    have rate : f / G.constant ≤ r := (G.real_rate_bounds sign band band z.re inside.1).1
    have h : f ≤ W * r := calc
      f ≤ G.constant * r := by simpa only [mul_comm] using (div_le_iff₀ G.constant_positive).mp rate
      _ ≤ W * r := mul_le_mul_of_nonneg_right (A.geometry_bound a) r0.le
    linarith
  have height : |z.im| ≤ W / r := (G.angular_width sign band z inside).trans
    (div_le_div_of_nonneg_right (A.geometry_bound a) r0.le)
  have divisor_ge : 1 ≤ divisor := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith)) (one_le_pow₀ r1)
  have divisor_pos : 0 < divisor := zero_lt_one.trans_le divisor_ge
  have pay : budget / r ≤ allowed := (div_le_iff₀ r0).mpr
    (by simpa only [mul_comm] using (div_le_iff₀ allowed_pos).mp ((le_max_right _ _).trans (large band).2))
  have angle₁ : base ^ m * r * δ₁ ≤ allowed / divisor := by
    apply (le_div_iff₀ divisor_pos).mpr
    calc base ^ m * r * δ₁ * divisor
        ≤ base ^ m * r * (L * (W / r) ^ degree) * ((2 * W * r) ^ margin * r ^ speedMargin) := by
          apply mul_le_mul _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) fMargin _)
            (pow_nonneg r0.le _)) (zero_le_one.trans divisor_ge) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) height _) hL) (by positivity)
      _ = budget / r := by
          dsimp only [budget, degree]
          simp only [mul_pow, div_pow, pow_add, pow_two]
          field_simp
      _ ≤ allowed := pay
  have angle : base ^ m * r * δ ≤ τ * (allowed / divisor) := by
    calc base ^ m * r * δ = τ * (base ^ m * r * δ₁) := by dsimp only [δ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left angle₁ τ0
  have small : base ^ m * r * δ ≤ 1 := angle.trans
    (mul_le_one₀ τ1 (div_nonneg allowed_pos.le divisor_pos.le)
      ((div_le_self allowed_pos.le divisor_ge).trans (min_le_left _ _)))
  have comparison := bandLog_perturbation_of_leading_bound
    (G.domain_inside sign band inside) hD freeAt hK.le hδ
    (fun i hi => ⟨rate_ge i, rate_le i hi⟩) (fun i _ dep => mass i dep) referenceRe background small l retained
  refine comparison.trans (le_trans ?_ (angle.trans ?_))
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_right₀ base_ge (Nat.sub_le _ _)) (rate_le l retained)
        (zero_le_one.trans (rate_ge l)) (pow_nonneg base_pos.le _)) hδ
  · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (min_le_right _ _) divisor_pos.le) τ0

/-- Backgrounds which agree at a column to an explicit order have logarithms which agree up to the
prescribed powers of the logarithm and of the speed of the band.
Source: `02-flags.tex:735–774`; `04-calculus.tex:795–812,827–831`. -/
theorem controlledFamily_logPerturbation_of_order (A : ControlledPacketTests F b R ι) (band : Fin m)
    (margin speedMargin : ℕ) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a sign z, z ∈ ((A.test a).geometry.room sign band).domain → H.Ready (A.test a).path z.re →
        ∀ (Q : FreePath F) (D : BandDetermination Q), z ∈ D.domain →
        Q.freeLog z = (A.test a).path.freeLog z →
        (∀ l, band ≤ l → ‖D.background z l - ((A.test a).geometry.determination sign band).background z l‖ ≤
          L * |z.im| ^ (margin + speedMargin + 2)) →
        ∀ l, band ≤ l → ‖D.logarithm l z - ((A.test a).geometry.determination sign band).logarithm l z‖ ≤
          ε / ((1 + (A.test a).path.referenceLog band z.re) ^ margin *
            ((A.test a).path.rate band z.re) ^ speedMargin) := by
  obtain ⟨H, common, close⟩ := controlledFamily_logPerturbation_scaled A band margin speedMargin hL hε
  refine ⟨H, common, fun a sign z inside ready Q D hD freeAt background l retained => ?_⟩
  have h := close a sign z inside ready Q D hD freeAt 1 zero_le_one le_rfl
    (fun l hl => by rw [one_mul]; exact background l hl) l retained
  rwa [one_mul] at h

#print axioms controlledFamily_lateFloors
#print axioms controlledFamily_logPerturbation_of_order

end Hilbert16.CleanRoom
