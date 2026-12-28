import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.FormalGraphGevrey
import Hilbert16.AdditiveA.Pending.FormalGraphOrder
import Hilbert16.AdditiveA.Pending.SchwarzOrder
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
/-! # The truncation residual of the formal graph at small `h` -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma factorial_le_real_pow_of_le {n J : ℕ} (hn : n ≤ J) :
    (n.factorial : ℝ) ≤ (J : ℝ) ^ n := by
  calc
    (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    _ ≤ (J : ℝ) ^ n := by
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) _

private lemma sum_nonzero_powers_eq (q : ℝ) :
    ∀ n : ℕ, (∑ i ∈ Finset.range (n + 1), (if i = 0 then 0 else q ^ i)) =
      q * ∑ i ∈ Finset.range n, q ^ i := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        (∑ i ∈ Finset.range (n + 1 + 1), (if i = 0 then 0 else q ^ i)) =
            (∑ i ∈ Finset.range (n + 1), (if i = 0 then 0 else q ^ i)) + q ^ (n + 1) := by
              rw [Finset.sum_range_succ]
              simp
        _ = q * (∑ i ∈ Finset.range n, q ^ i) + q ^ (n + 1) := by rw [ih]
        _ = q * ((∑ i ∈ Finset.range n, q ^ i) + q ^ n) := by rw [pow_succ]; ring
        _ = q * (∑ i ∈ Finset.range (n + 1), q ^ i) := by rw [Finset.sum_range_succ]

private lemma sum_pow_le_two_of_le_half (q : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2)
    (n : ℕ) :
    (∑ i ∈ Finset.range n, q ^ i) ≤ 2 := by
  calc
    (∑ i ∈ Finset.range n, q ^ i) ≤ ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ hq0 hq i
    _ ≤ 2 := sum_geometric_two_le n

private lemma sum_nonzero_powers_le (q : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2)
    (n : ℕ) :
    (∑ i ∈ Finset.range n, (if i = 0 then 0 else q ^ i)) ≤ 2 * q := by
  cases n with
  | zero => simpa using hq0
  | succ n =>
      rw [sum_nonzero_powers_eq q n]
      calc
        q * ∑ i ∈ Finset.range n, q ^ i ≤ q * 2 :=
          mul_le_mul_of_nonneg_left (sum_pow_le_two_of_le_half q hq0 hq n) hq0
        _ = 2 * q := by ring

private lemma formalFieldArgs_mem_of_room_state (S : AdditiveASpec) {ρ η : ℝ}
    (hρS : ρ ≤ S.profileRadius) (hηS : η ≤ S.parameterRadius)
    {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ η) {v : ℂ}
    (hv : ‖v‖ < S.stateRadius) : formalFieldArgs S Y v ∈ S.field.domain := by
  let X : ComplexSpace S.slow.count := fun i =>
    Y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))
  let X' : ComplexSpace (S.slow.count + 1) := fun i =>
    Y (Fin.castAdd S.ordinaryDimension i)
  let η' : ComplexSpace S.ordinaryDimension := fun i =>
    Y (Fin.natAdd (S.slow.count + 1) i)
  have hXle : ‖X‖ ≤ ‖X'‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm X' (Fin.castAdd 1 i)
  have hX : ‖X‖ < S.profileRadius := hXle.trans_lt (hY.1.trans_le hρS)
  have hη : ‖η' - complexify S.parameterCenter‖ < S.parameterRadius := hY.2.trans_le hηS
  change Fin.append (Fin.append X (fun _ : Fin 1 => v)) η' ∈ S.field.domain
  exact S.larger_room X v η' hX hv hη

private lemma formalFieldArgs_analyticAt (S : AdditiveASpec) (Y : FormalPoint S) {v : ℂ} :
    AnalyticAt ℂ (fun z : ℂ => formalFieldArgs S Y z) v := by
  apply AnalyticAt.pi
  intro i
  induction i using Fin.addCases with
  | left i =>
      induction i using Fin.addCases with
      | left i =>
          have hc : AnalyticAt ℂ (fun _ : ℂ =>
              Y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))) v := analyticAt_const
          simpa [formalFieldArgs] using hc
      | right i =>
          have hid : AnalyticAt ℂ (fun z : ℂ => z) v := analyticAt_id
          simpa [formalFieldArgs] using hid
  | right i =>
      have hc : AnalyticAt ℂ (fun _ : ℂ =>
          Y (Fin.natAdd (S.slow.count + 1) i)) v := analyticAt_const
      simpa [formalFieldArgs] using hc

private lemma formal_graph_trunc_small (S : AdditiveASpec) (J : ℕ)
    (K c : ℝ) (hK : 1 ≤ K) (hc : 0 < c) (hc₁ : c ≤ 1 / (16 * K))
    (hc₂ : c ≤ S.stateRadius / (128 * K ^ 2)) (hJ : 1 ≤ J)
    {Y : FormalPoint S}
    (hG : ∀ j : ℕ, ‖formalGraph S j Y‖ ≤ K ^ (j + 1) * (j.factorial : ℝ))
    {h : ℂ} (hh : ‖h‖ ≤ 2 * c / J) :
    ‖formalGraphTrunc S J Y h‖ ≤ S.stateRadius / 16 := by
  have hJpos : 0 < (J : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hJ)
  have hscale : (J : ℝ) * ‖h‖ ≤ 2 * c := by
    have h' := (le_div_iff₀ hJpos).mp hh
    nlinarith [h']
  let q : ℝ := 2 * K * c
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hqhalf : q ≤ 1 / 2 := by
    have hq : 2 * K * c ≤ 1 / 8 := by
      calc
        2 * K * c ≤ 2 * K * (1 / (16 * K)) :=
          mul_le_mul_of_nonneg_left hc₁ (by positivity)
        _ = 1 / 8 := by field_simp; ring
    dsimp [q]
    linarith
  have hterm : ∀ i ∈ Finset.range J,
      ‖formalGraph S i Y * h ^ i‖ ≤ K * q ^ i := by
    intro i hi
    have hiJ : i ≤ J := Nat.le_of_lt (Finset.mem_range.mp hi)
    have hfact := factorial_le_real_pow_of_le hiJ
    have hpow : (K * ((J : ℝ) * ‖h‖)) ^ i ≤ q ^ i := by
      apply pow_le_pow_left₀ (by positivity)
      dsimp [q]
      nlinarith [hscale]
    calc
      ‖formalGraph S i Y * h ^ i‖ = ‖formalGraph S i Y‖ * ‖h‖ ^ i := by
        rw [norm_mul, norm_pow]
      _ ≤ (K ^ (i + 1) * (i.factorial : ℝ)) * ‖h‖ ^ i :=
        mul_le_mul_of_nonneg_right (hG i) (pow_nonneg (norm_nonneg h) i)
      _ ≤ K ^ (i + 1) * (J : ℝ) ^ i * ‖h‖ ^ i := by
        gcongr
      _ = K * (K * ((J : ℝ) * ‖h‖)) ^ i := by
        rw [pow_succ, mul_pow, mul_pow]
        ring
      _ ≤ K * q ^ i := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hsum :
      (∑ i ∈ Finset.range J, ‖formalGraph S i Y * h ^ i‖) ≤
        K * ∑ i ∈ Finset.range J, (if i = 0 then 0 else q ^ i) := by
    calc
      _ ≤ ∑ i ∈ Finset.range J, (if i = 0 then 0 else K * q ^ i) :=
        Finset.sum_le_sum fun i hi => by
          by_cases hi0 : i = 0
          · subst i
            simp [formalGraph_zero]
          · simpa [hi0, norm_mul, norm_pow] using hterm i hi
      _ = K * ∑ i ∈ Finset.range J, (if i = 0 then 0 else q ^ i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i hi
        by_cases hi0 : i = 0 <;> simp [hi0]
  calc
    ‖formalGraphTrunc S J Y h‖ ≤
        ∑ i ∈ Finset.range J, ‖formalGraph S i Y * h ^ i‖ := by
          unfold formalGraphTrunc
          exact norm_sum_le _ _
    _ ≤ K * ∑ i ∈ Finset.range J, (if i = 0 then 0 else q ^ i) := hsum
    _ ≤ K * (2 * q) := mul_le_mul_of_nonneg_left
          (sum_nonzero_powers_le q hq0 hqhalf J) (by positivity)
    _ = 4 * K ^ 2 * c := by dsimp [q]; ring
    _ ≤ S.stateRadius / 32 := by
          calc
            4 * K ^ 2 * c ≤ 4 * K ^ 2 * (S.stateRadius / (128 * K ^ 2)) :=
              mul_le_mul_of_nonneg_left hc₂ (by positivity)
            _ = S.stateRadius / 32 := by field_simp; ring
    _ ≤ S.stateRadius / 16 := by nlinarith [S.stateRadius_positive]

/- Proof sketch. Take the Gevrey constant at least one and write `K` for it. Choose
`c = min (1 / (16 K)) (S.stateRadius / (128 K ^ 2))`, so `2 K c ≤ 1 / 8`. For
`‖h‖ ≤ 2 c / J` and `j < J`, the factorial bounds `j! ≤ J ^ j` and `(j+1)! ≤ J ^ (j+1)`
give geometric estimates for the truncation and the Euler sum. The truncation has norm at most
`4 K ^ 2 c ≤ S.stateRadius / 32`; the Euler sum has norm at most `K`. Thus the residual is
bounded by `M = K + S.stateRadius / 8 + S.field.bound`: the diagonal has norm at most two and
the field is in its bounded analytic domain. The residual is analytic on the open disk of radius
`2 c / J`, and its derivatives of order below `J` vanish at zero. Applying
`norm_le_of_iteratedDeriv_zero` on radius `c / J` yields the stated power bound. -/
set_option maxHeartbeats 4000000 in
/-- On the half formal room, for `‖h‖ ≤ c / J` the truncation of order `J` is
small and its residual is at most `M (J ‖h‖ / c) ^ J`. -/
theorem formal_graph_residual_bound (S : AdditiveASpec) {ρ₀ η₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hηS : η₀ ≤ S.parameterRadius) :
    ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ J : ℕ, 1 ≤ J → ∀ X ∈ formalRoom S (ρ₀ / 2) η₀,
      ∀ h : ℂ, ‖h‖ ≤ c / J →
        ‖formalGraphTrunc S J X h‖ ≤ S.stateRadius / 16 ∧
        ‖formalGraphResidual S J X h‖ ≤ M * (J * ‖h‖ / c) ^ J := by
  obtain ⟨K₀, hK₀, hG₀⟩ := formal_graph_gevrey S hρ₀ hρS hρ1 hη₀ hηS
  have hSR : 0 < S.stateRadius := S.stateRadius_positive
  let K : ℝ := K₀ + 1
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hKpos : 0 < K := by linarith
  have hK₀K : K₀ ≤ K := by dsimp [K]; linarith
  have hG : ∀ j : ℕ, ∀ Y ∈ formalRoom S (ρ₀ / 2) η₀,
      ‖formalGraph S j Y‖ ≤ K ^ (j + 1) * (j.factorial : ℝ) ∧
      ‖formalEuler S (formalGraph S j) Y‖ ≤ K ^ (j + 2) * ((j + 1).factorial : ℝ) := by
    intro j Y hY
    obtain ⟨hgj, hDj⟩ := hG₀ j Y hY
    constructor
    · exact hgj.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hK₀.le hK₀K _) (Nat.cast_nonneg _))
    · exact hDj.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hK₀.le hK₀K _) (Nat.cast_nonneg _))
  let c : ℝ := min (1 / (16 * K)) (S.stateRadius / (128 * K ^ 2))
  let M : ℝ := K + S.stateRadius / 8 + S.field.bound
  have hc : 0 < c := by
    dsimp [c]
    apply lt_min
    · positivity
    · positivity
  have hc₁ : c ≤ 1 / (16 * K) := min_le_left _ _
  have hc₂ : c ≤ S.stateRadius / (128 * K ^ 2) := min_le_right _ _
  have hB : 0 < S.field.bound := S.field.bound_positive
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M, c, hM, hc, ?_⟩
  intro J hJ X hX h hsmall
  have hY : X ∈ formalRoom S (ρ₀ / 2) η₀ := hX
  have hfull : X ∈ formalRoom S ρ₀ η₀ :=
    formalRoom_mono S (by linarith) hY
  have hlarge : ∀ z : ℂ, ‖z‖ ≤ 2 * c / J →
      ‖formalGraphTrunc S J X z‖ ≤ S.stateRadius / 16 := by
    intro z hz
    exact formal_graph_trunc_small S J K c hK hc hc₁ hc₂ hJ
      (fun j => (hG j X hY).1) hz
  have hreslarge : ∀ z : ℂ, ‖z‖ ≤ 2 * c / J →
      ‖formalGraphResidual S J X z‖ ≤ M := by
    intro z hz
    have hP := hlarge z hz
    have hstate : ‖formalGraphTrunc S J X z‖ < S.stateRadius := by
      have := S.stateRadius_positive
      linarith
    have hdom := formalFieldArgs_mem_of_room_state S hρS hηS hfull hstate
    have hfield : ‖formalField S X (formalGraphTrunc S J X z)‖ ≤ S.field.bound := by
      exact S.field.bounded _ hdom
    have hsign : ‖(S.sign : ℂ)‖ = 1 := by
      rcases S.sign_choice with hs | hs <;> simp [hs]
    have hcoord : ‖X (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))‖ ≤
        ‖fun i : Fin (S.slow.count + 1) => X (Fin.castAdd S.ordinaryDimension i)‖ :=
      norm_le_pi_norm
        (fun i : Fin (S.slow.count + 1) => X (Fin.castAdd S.ordinaryDimension i))
        (Fin.last S.slow.count)
    have hcoordsmall :
        ‖X (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))‖ < 1 / 4 := by
      have hr := hY.1
      have hrho : ρ₀ / 2 ≤ 1 / 4 := by linarith
      linarith
    have hdiag : ‖formalDiagonal S X‖ ≤ 2 := by
      rw [formalDiagonal, norm_mul, hsign, one_mul]
      calc
        ‖1 + X (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))‖ ≤
            ‖(1 : ℂ)‖ + ‖X (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))‖ :=
              norm_add_le _ _
        _ = 1 + ‖X (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))‖ := by simp
        _ ≤ 2 := by linarith
    have hsmallfield : ‖z‖ ≤ 1 := by
      have hJpos : 1 ≤ (J : ℝ) := by exact_mod_cast hJ
      have hcsmall : c ≤ 1 / 16 := by
        have h := hc₁
        have : 1 ≤ 16 * K := by nlinarith
        rw [le_div_iff₀ (by positivity)] at h
        nlinarith
      have hz' : ‖z‖ ≤ 2 * c := by
        have := (le_div_iff₀ (by exact_mod_cast (Nat.zero_lt_one.trans_le hJ))).mp hz
        nlinarith
      nlinarith
    have hA : ∀ i ∈ Finset.range J,
        ‖z ^ (i + 1) * (formalEuler S (formalGraph S i) X -
          (i : ℂ) * formalGraph S i X)‖ ≤ 2 * K * (2 * K * c) ^ (i + 1) := by
      intro i hi
      have hiJ : i < J := Finset.mem_range.mp hi
      have hi1J : i + 1 ≤ J := Nat.succ_le_of_lt hiJ
      have hfact := factorial_le_real_pow_of_le hi1J
      have hgj := hG i X hY
      have hfactor : (i : ℝ) ≤ K * ((i : ℝ) + 1) := by
        have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
        nlinarith [hK]
      have hmul : ‖(i : ℂ) * formalGraph S i X‖ ≤
          K ^ (i + 2) * ((i + 1).factorial : ℝ) := by
        rw [norm_mul, Complex.norm_natCast]
        calc
          (i : ℝ) * ‖formalGraph S i X‖ ≤
              (i : ℝ) * (K ^ (i + 1) * (i.factorial : ℝ)) :=
                mul_le_mul_of_nonneg_left hgj.1 (Nat.cast_nonneg _)
          _ = K ^ (i + 1) * ((i : ℝ) * (i.factorial : ℝ)) := by ring
          _ ≤ K ^ (i + 1) * (K * ((i : ℝ) + 1) * (i.factorial : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hfactor (by positivity)) (by positivity)
          _ = K ^ (i + 2) * ((i + 1).factorial : ℝ) := by
                rw [pow_succ, Nat.factorial_succ]
                push_cast
                ring
      have hcoeff : ‖formalEuler S (formalGraph S i) X -
          (i : ℂ) * formalGraph S i X‖ ≤
            2 * K ^ (i + 2) * ((i + 1).factorial : ℝ) := by
        calc
          _ ≤ ‖formalEuler S (formalGraph S i) X‖ +
              ‖(i : ℂ) * formalGraph S i X‖ := norm_sub_le _ _
          _ ≤ K ^ (i + 2) * ((i + 1).factorial : ℝ) +
              K ^ (i + 2) * ((i + 1).factorial : ℝ) := add_le_add hgj.2 hmul
          _ = _ := by ring
      have hbase : K * ((J : ℝ) * ‖z‖) ≤ 2 * K * c := by
        have hzscale : (J : ℝ) * ‖z‖ ≤ 2 * c := by
          have hJpos : 0 < (J : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hJ)
          have hz' := (le_div_iff₀ hJpos).mp hz
          nlinarith [hz']
        nlinarith [hKpos, hzscale]
      have hpow : (K * ((J : ℝ) * ‖z‖)) ^ (i + 1) ≤ (2 * K * c) ^ (i + 1) :=
        pow_le_pow_left₀ (by positivity) hbase _
      calc
        ‖z ^ (i + 1) * (formalEuler S (formalGraph S i) X -
            (i : ℂ) * formalGraph S i X)‖ =
            ‖z‖ ^ (i + 1) *
              ‖formalEuler S (formalGraph S i) X -
                (i : ℂ) * formalGraph S i X‖ := by rw [norm_mul, norm_pow]
        _ ≤ ‖z‖ ^ (i + 1) *
              (2 * K ^ (i + 2) * ((i + 1).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hcoeff (pow_nonneg (norm_nonneg z) _)
        _ ≤ ‖z‖ ^ (i + 1) * (2 * K ^ (i + 2) * (J : ℝ) ^ (i + 1)) := by
            gcongr
        _ = 2 * K * (K * ((J : ℝ) * ‖z‖)) ^ (i + 1) := by
            rw [pow_succ, mul_pow, mul_pow]
            ring
        _ ≤ 2 * K * (2 * K * c) ^ (i + 1) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    have hgeomq : 0 ≤ 2 * K * c ∧ 2 * K * c ≤ 1 / 2 := by
      constructor
      · positivity
      · have := hc₁
        have hKpos' : 0 < 16 * K := by positivity
        rw [le_div_iff₀ hKpos'] at this
        nlinarith [hK]
    have hgeom : ∑ i ∈ Finset.range J, (2 * K * c) ^ (i + 1) ≤ 2 * (2 * K * c) := by
      have hsum := sum_pow_le_two_of_le_half (2 * K * c) hgeomq.1 hgeomq.2 J
      calc
        ∑ i ∈ Finset.range J, (2 * K * c) ^ (i + 1) =
            (2 * K * c) * ∑ i ∈ Finset.range J, (2 * K * c) ^ i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro i hi
              rw [pow_succ]
              ring
        _ ≤ (2 * K * c) * 2 := mul_le_mul_of_nonneg_left hsum hgeomq.1
        _ = 2 * (2 * K * c) := by ring
    have hA_sum :
        (∑ i ∈ Finset.range J, ‖z ^ (i + 1) *
          (formalEuler S (formalGraph S i) X - (i : ℂ) * formalGraph S i X)‖) ≤ K := by
      calc
        _ ≤ ∑ i ∈ Finset.range J, 2 * K * (2 * K * c) ^ (i + 1) :=
          Finset.sum_le_sum fun i hi => hA i hi
        _ = 2 * K * ∑ i ∈ Finset.range J, (2 * K * c) ^ (i + 1) := by rw [Finset.mul_sum]
        _ ≤ 2 * K * (2 * (2 * K * c)) := mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 8 * K ^ 2 * c := by ring
        _ ≤ K := by
          have hc' := hc₁
          have hden : 0 < 16 * K := by positivity
          rw [le_div_iff₀ hden] at hc'
          nlinarith [hK]
    have hfirst :
        ‖∑ i ∈ Finset.range J, z ^ (i + 1) *
          (formalEuler S (formalGraph S i) X - (i : ℂ) * formalGraph S i X)‖ ≤ K := by
      calc
        _ ≤ ∑ i ∈ Finset.range J, ‖z ^ (i + 1) *
            (formalEuler S (formalGraph S i) X - (i : ℂ) * formalGraph S i X)‖ := norm_sum_le _ _
        _ ≤ K := hA_sum
    have hdiagP : ‖formalDiagonal S X * formalGraphTrunc S J X z‖ ≤
        S.stateRadius / 8 := by
      rw [norm_mul]
      calc
        ‖formalDiagonal S X‖ * ‖formalGraphTrunc S J X z‖ ≤
            2 * (S.stateRadius / 16) :=
              mul_le_mul hdiag hP (norm_nonneg _) (by norm_num)
        _ = S.stateRadius / 8 := by ring
    have hfieldterm : ‖z * formalField S X (formalGraphTrunc S J X z)‖ ≤ S.field.bound := by
      rw [norm_mul]
      calc
        ‖z‖ * ‖formalField S X (formalGraphTrunc S J X z)‖ ≤
            1 * S.field.bound := mul_le_mul hsmallfield hfield (norm_nonneg _) (by positivity)
        _ = S.field.bound := by ring
    rw [formalGraphResidual]
    calc
      ‖(∑ i ∈ Finset.range J, z ^ (i + 1) *
          (formalEuler S (formalGraph S i) X - (i : ℂ) * formalGraph S i X)) -
          formalDiagonal S X * formalGraphTrunc S J X z -
          z * formalField S X (formalGraphTrunc S J X z)‖ ≤
        ‖∑ i ∈ Finset.range J, z ^ (i + 1) *
          (formalEuler S (formalGraph S i) X - (i : ℂ) * formalGraph S i X)‖ +
          ‖formalDiagonal S X * formalGraphTrunc S J X z‖ +
          ‖z * formalField S X (formalGraphTrunc S J X z)‖ := by
            calc
              _ ≤ ‖(∑ i ∈ Finset.range J, z ^ (i + 1) *
                  (formalEuler S (formalGraph S i) X - (i : ℂ) * formalGraph S i X)) -
                    formalDiagonal S X * formalGraphTrunc S J X z‖ +
                    ‖z * formalField S X (formalGraphTrunc S J X z)‖ := norm_sub_le _ _
              _ ≤ _ := by
                gcongr
                exact norm_sub_le _ _
      _ ≤ M := by dsimp [M]; linarith
  have hdiff : DifferentiableOn ℂ (formalGraphResidual S J X) (Metric.ball 0 (2 * c / J)) := by
    intro z hz
    have hz' : ‖z‖ < 2 * c / J := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have htrunc : ‖formalGraphTrunc S J X z‖ ≤ S.stateRadius / 16 :=
      hlarge z hz'.le
    have hstate : ‖formalGraphTrunc S J X z‖ < S.stateRadius := by
      have := S.stateRadius_positive
      linarith
    have hdom := formalFieldArgs_mem_of_room_state S hρS hηS hfull hstate
    have hP : AnalyticAt ℂ (formalGraphTrunc S J X) z := by
      have hfun : formalGraphTrunc S J X =
          ∑ i ∈ Finset.range J, (fun w : ℂ => formalGraph S i X * w ^ i) := by
        funext w
        simp [formalGraphTrunc]
      rw [hfun]
      apply Finset.analyticAt_sum (Finset.range J)
      intro i hi
      exact (analyticAt_const (v := formalGraph S i X)).mul (analyticAt_id.pow _)
    have hfieldAt : AnalyticAt ℂ S.field.value
        (formalFieldArgs S X (formalGraphTrunc S J X z)) := S.field.analytic _ hdom
    have hfieldAtState : AnalyticAt ℂ (fun v : ℂ => formalField S X v)
        (formalGraphTrunc S J X z) := by
      change AnalyticAt ℂ (S.field.value ∘ formalFieldArgs S X)
        (formalGraphTrunc S J X z)
      exact hfieldAt.comp (formalFieldArgs_analyticAt S X)
    have hfield : AnalyticAt ℂ
        (fun w : ℂ => formalField S X (formalGraphTrunc S J X w)) z := by
      exact hfieldAtState.comp hP
    have hsum : AnalyticAt ℂ
        (fun w : ℂ => ∑ i ∈ Finset.range J, w ^ (i + 1) *
          (formalEuler S (formalGraph S i) X - (i : ℂ) * formalGraph S i X)) z := by
      have hfun : (fun w : ℂ => ∑ i ∈ Finset.range J, w ^ (i + 1) *
            (formalEuler S (formalGraph S i) X - (i : ℂ) * formalGraph S i X)) =
          ∑ i ∈ Finset.range J, (fun w : ℂ => w ^ (i + 1) *
            (formalEuler S (formalGraph S i) X - (i : ℂ) * formalGraph S i X)) := by
        funext w
        simp
      rw [hfun]
      apply Finset.analyticAt_sum (Finset.range J)
      intro i hi
      exact (analyticAt_id.pow _).mul
        (analyticAt_const (v := formalEuler S (formalGraph S i) X -
          (i : ℂ) * formalGraph S i X))
    have hdiagP : AnalyticAt ℂ
        (fun w : ℂ => formalDiagonal S X * formalGraphTrunc S J X w) z :=
      analyticAt_const.mul hP
    have hfieldmul : AnalyticAt ℂ
        (fun w : ℂ => w * formalField S X (formalGraphTrunc S J X w)) z :=
      analyticAt_id.mul hfield
    have hresfun : formalGraphResidual S J X = fun w : ℂ =>
        (∑ i ∈ Finset.range J, w ^ (i + 1) *
          (formalEuler S (formalGraph S i) X - (i : ℂ) * formalGraph S i X)) -
          formalDiagonal S X * formalGraphTrunc S J X w -
          w * formalField S X (formalGraphTrunc S J X w) := by
      funext w
      rfl
    rw [hresfun]
    exact (hsum.sub hdiagP).sub hfieldmul |>.differentiableAt.differentiableWithinAt
  have horderFull : X ∈ formalRoom S ρ₀ η₀ := hfull
  have horder := formal_graph_residual_order S hρ₀ hρS hρ1 hη₀ hηS J horderFull
  have hMsmall : ∀ z ∈ Metric.closedBall (0 : ℂ) (c / J),
      ‖formalGraphResidual S J X z‖ ≤ M := by
    intro z hz
    have hz' : ‖z‖ ≤ c / J := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hzlarge : ‖z‖ ≤ 2 * c / J := by
      have hJpos : 0 < (J : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hJ)
      have hz'' := (le_div_iff₀ hJpos).mp hz'
      apply (le_div_iff₀ hJpos).mpr
      nlinarith [hz'', hc.le]
    exact hreslarge z hzlarge
  have hcJ : 0 < c / J := by positivity
  have hJpos : 0 < (J : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hJ)
  have hltR : c / J < 2 * c / J := by
    apply div_lt_div_of_pos_right _ hJpos
    nlinarith [hc]
  have hSchwarz := norm_le_of_iteratedDeriv_zero (ρ := c / J) (ρ' := 2 * c / J)
    (M := M) (J := J) hcJ hltR hdiff horder hMsmall (h₀ := h) hsmall
  have hratio : ‖h‖ / (c / J) = J * ‖h‖ / c := by
    field_simp [ne_of_gt hc, ne_of_gt (by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hJ))]
  have hsmallLarge : ‖h‖ ≤ 2 * c / J := by
    calc
      ‖h‖ ≤ c / J := hsmall
      _ ≤ 2 * c / J := div_le_div_of_nonneg_right (by nlinarith [hc.le]) hJpos.le
  constructor
  · exact hlarge h hsmallLarge
  · simpa [hratio] using hSchwarz

end Hilbert16.AdditiveA
