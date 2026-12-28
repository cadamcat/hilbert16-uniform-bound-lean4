import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Room growth through a comparison of ordinary derivatives -/

noncomputable section

namespace Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private lemma exceptional_nonnegative_local {P : FreePath F} (i : Fin m) :
    0 ≤ P.exceptional i := by
  cases h : P.uncappedAnchor i with
  | none => simp [FreePath.exceptional, h]
  | some x =>
      simp only [FreePath.exceptional, h]
      apply Real.log_nonneg
      have hx := P.uncapped_positive i x h
      linarith

private lemma enteringExceptional_nonnegative_local {P : FreePath F} (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · exact exceptional_nonnegative_local ⟨j.val - 1, by omega⟩
  · exact le_rfl

private lemma room_scale_positive_local {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) :
    0 < ((T.geometry.determination sign j).scale j z).re := by
  rcases hz with ⟨hstart, hrest⟩
  have hlog : 1 < T.path.referenceLog j z.re :=
    T.geometry.reference_positive sign j j z.re hstart
  have hden : 0 < 1 + T.path.referenceLog j z.re := by linarith
  have hratio : 0 < T.path.scale j z.re /
      (1 + T.path.referenceLog j z.re) ^ T.geometry.bufferPower := by
    apply div_pos
    · exact Real.exp_pos _
    · exact pow_pos hden _
  have hbuffer := T.geometry.retained_buffer sign j j z le_rfl ⟨hstart, hrest⟩
  exact hratio.trans_le hbuffer

private lemma room_scale_floor_local {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (p : ℕ) (hp : T.geometry.bufferPower ≤ p)
    {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) :
    1 / ((2 : ℝ) ^ p * (p.factorial : ℝ)) ≤
      ((T.geometry.determination sign j).scale j z).re := by
  rcases hz with ⟨hstart, hrest⟩
  let L : ℝ := T.path.referenceLog j z.re
  let M : ℝ := (2 : ℝ) ^ p * (p.factorial : ℝ)
  have hL : 1 < L := by
    dsimp [L]
    exact T.geometry.reference_positive sign j j z.re hstart
  have hL0 : 0 ≤ L := by linarith
  have hLbase : 1 ≤ 2 * L := by nlinarith
  have hpower₁ : (1 + L) ^ T.geometry.bufferPower ≤ (2 * L) ^ T.geometry.bufferPower :=
    pow_le_pow_left₀ (by linarith) (by nlinarith) _
  have hpower₂ : (2 * L) ^ T.geometry.bufferPower ≤ (2 * L) ^ p :=
    pow_le_pow_right₀ hLbase hp
  have hfact : L ^ p ≤ Real.exp L * (p.factorial : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (x := L) hL0 p
    exact (div_le_iff₀ (by positivity : 0 < (p.factorial : ℝ))).mp h
  have hden : (1 + L) ^ T.geometry.bufferPower ≤ M * Real.exp L := by
    calc
      (1 + L) ^ T.geometry.bufferPower ≤ (2 * L) ^ p := hpower₁.trans hpower₂
      _ = (2 : ℝ) ^ p * L ^ p := by rw [mul_pow]
      _ ≤ (2 : ℝ) ^ p * (Real.exp L * (p.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hfact (by positivity)
      _ = M * Real.exp L := by dsimp [M]; ring
  have hM : 0 < M := by dsimp [M]; positivity
  have hc : 0 ≤ 1 / M := by positivity
  have hdenpos : 0 < (1 + L) ^ T.geometry.bufferPower := by
    have hbase : 0 < 1 + L := by linarith
    positivity
  have hfrac : 1 / M ≤ Real.exp L / (1 + L) ^ T.geometry.bufferPower := by
    rw [le_div_iff₀ hdenpos]
    calc
      (1 / M) * (1 + L) ^ T.geometry.bufferPower ≤ (1 / M) * (M * Real.exp L) :=
        mul_le_mul_of_nonneg_left hden hc
      _ = Real.exp L := by field_simp [ne_of_gt hM]
  have hbuffer := T.geometry.retained_buffer sign j j z le_rfl ⟨hstart, hrest⟩
  simpa [L, M, FreePath.scale] using hfrac.trans hbuffer

private lemma log_max_affine_le_local {A B x : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (_hx : 0 ≤ x) :
    Real.log (max 1 (A * x + B)) ≤
      (Real.log (max 1 A) + Real.log 2 + Real.log (max 1 B)) + Real.log (max 1 x) := by
  let U := max 1 A
  let V := max 1 x
  let W := max 1 B
  have hU : 1 ≤ U := le_max_left _ _
  have hV : 1 ≤ V := le_max_left _ _
  have hW : 1 ≤ W := le_max_left _ _
  have hUV : 1 ≤ U * V := one_le_mul_of_one_le_of_one_le hU hV
  have hUVW : 1 ≤ U * V * W := one_le_mul_of_one_le_of_one_le hUV hW
  have hAx : A * x ≤ U * V := by
    calc
      A * x ≤ A * V := mul_le_mul_of_nonneg_left (le_max_right _ _) hA
      _ ≤ U * V := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hsum : U * V + W ≤ U * V * W + U * V * W := by
    apply add_le_add
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ U * V)
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hUV (by positivity : 0 ≤ W)
  have hval : A * x + B ≤ 2 * (U * V * W) := by
    calc
      A * x + B ≤ U * V + W := add_le_add hAx (le_max_right _ _)
      _ ≤ U * V * W + U * V * W := hsum
      _ = 2 * (U * V * W) := by ring
  have hone : (1 : ℝ) ≤ 2 * (U * V * W) := by nlinarith [hUVW]
  have hmax : max 1 (A * x + B) ≤ 2 * (U * V * W) := max_le hone hval
  have hargpos : 0 < max 1 (A * x + B) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlog := Real.log_le_log hargpos hmax
  have hUpos : U ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hU)
  have hVpos : V ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hV)
  have hWpos : W ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hW)
  calc
    Real.log (max 1 (A * x + B)) ≤ Real.log (2 * (U * V * W)) := hlog
    _ = Real.log 2 + Real.log (U * V * W) :=
      Real.log_mul (by norm_num) (by positivity)
    _ = Real.log 2 + (Real.log (U * V) + Real.log W) := by
      rw [Real.log_mul (by positivity) hWpos]
    _ = Real.log 2 + ((Real.log U + Real.log V) + Real.log W) := by
      rw [Real.log_mul hUpos hVpos]
    _ = (Real.log U + Real.log 2 + Real.log W) + Real.log V := by ring
    _ = (Real.log (max 1 A) + Real.log 2 + Real.log (max 1 B)) +
        Real.log (max 1 x) := by rfl

/- Proof sketch. Obtain `⟨K, hK⟩ := h`. Let `c := 1 / (2 ^ p * p.factorial)`; as in
`OrdinaryRoomGrowth.of_deriv_bound` (Pending/OrdinaryRoomGrowthBound.lean), `c ≤ (scale j z).re` on
every room point of `test' i` (`reference_positive`, `retained_buffer` with `bufferPower ≤ p`), and
`enteringExceptional ≥ 0`. At a room point of `test' i` past `threshold'`: `hroom`, `hready` give a room
point of `test (index i)` past `threshold`, and `hscale` compares the two scale terms. Then
`log (max 1 ‖d'‖) ≤ log (max 1 (A * ‖d‖ + B)) ≤ log (max 1 A) + log 2 + log (max 1 B) + log (max 1 ‖d‖)`
(`max 1 (x + y) ≤ 2 * max 1 x * max 1 y` for `x, y ≥ 0`, `Real.log_mul`), and the last term is at most
`K * (scale term of test (index i))` by `hK`. With `K' := max K 0 + (log (max 1 A) + log 2 + log (max 1 B)) / c`
the sum is at most `K' * (scale term of test' i)` (use `hscale` and `c ≤` the scale term).
source: 04-calculus.tex:46–62.
constants: K' = max K 0 + (log (max 1 A) + log 2 + log (max 1 B)) / c, c = 1 / (2 ^ p * p!). -/
/-- Room growth passes to a family whose ordinary derivatives are bounded, at each room point past
its threshold, by an affine function of those of another family at a room point past that family's
threshold, the scale terms of the second being at most those of the first; the buffer exponents of
the new family are at most `p`. This serves the families obtained by an affine or linear change of
the ordinary values (also into another dimension or about another base point), by restriction,
re-indexing or a stronger threshold, when each new cut is at or after the old one.
Source: 04-calculus.tex:46–62. -/
theorem OrdinaryRoomGrowth.of_deriv_le {R : PacketRequest m n k b} {n' : ℕ} {b' : Space n'}
    {R' : PacketRequest m n' k b'} {ι ι' : Type}
    {test : ι → PacketTest F n b R} {threshold : RateThreshold m}
    (h : OrdinaryRoomGrowth test threshold)
    (test' : ι' → PacketTest F n' b' R') (threshold' : RateThreshold m) (index : ι' → ι)
    (p : ℕ) (hp : ∀ i, (test' i).geometry.bufferPower ≤ p) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hroom : ∀ i sign (j : Fin m) z, z ∈ ((test' i).geometry.room sign j).domain →
      threshold'.Ready (test' i).path z.re → z ∈ ((test (index i)).geometry.room sign j).domain)
    (hready : ∀ i sign (j : Fin m) z, z ∈ ((test' i).geometry.room sign j).domain →
      threshold'.Ready (test' i).path z.re → threshold.Ready (test (index i)).path z.re)
    (hderiv : ∀ i sign (j : Fin m) z, z ∈ ((test' i).geometry.room sign j).domain →
      (test' i).workingAnchor - R'.backstep ≤ z.re → threshold'.Ready (test' i).path z.re →
        ‖deriv (test' i).ordinary.value z‖ ≤ A * ‖deriv (test (index i)).ordinary.value z‖ + B)
    (hscale : ∀ i sign (j : Fin m) z, z ∈ ((test' i).geometry.room sign j).domain →
      threshold'.Ready (test' i).path z.re →
        (((test (index i)).geometry.determination sign j).scale j z).re +
            (test (index i)).path.enteringExceptional j ≤
          (((test' i).geometry.determination sign j).scale j z).re +
            (test' i).path.enteringExceptional j)
    (hcut : ∀ i, (test (index i)).workingAnchor - R.backstep ≤
      (test' i).workingAnchor - R'.backstep) :
    OrdinaryRoomGrowth test' threshold' := by
  rcases h with ⟨K, hK⟩
  let c : ℝ := 1 / ((2 : ℝ) ^ p * (p.factorial : ℝ))
  let C : ℝ := Real.log (max 1 A) + Real.log 2 + Real.log (max 1 B)
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg (add_nonneg (Real.log_nonneg (le_max_left 1 A))
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))
      (Real.log_nonneg (le_max_left 1 B))
  unfold OrdinaryRoomGrowth
  refine ⟨max K 0 + C / c, ?_⟩
  intro i sign j z hz hf hready'
  have hreadyOld := hready i sign j z hz hready'
  have hzOld := hroom i sign j z hz hready'
  have hsourceE : 0 ≤ (test (index i)).path.enteringExceptional j :=
    enteringExceptional_nonnegative_local _
  have htargetE : 0 ≤ (test' i).path.enteringExceptional j :=
    enteringExceptional_nonnegative_local _
  have hsourceScale : 0 <
      (((test (index i)).geometry.determination sign j).scale j z).re :=
    room_scale_positive_local hzOld
  have htargetScaleFloor : c ≤
      (((test' i).geometry.determination sign j).scale j z).re := by
    simpa [c] using room_scale_floor_local (T := test' i) p (hp i) hz
  have hsourceCost_nonneg : 0 ≤
      (((test (index i)).geometry.determination sign j).scale j z).re +
        (test (index i)).path.enteringExceptional j :=
    add_nonneg hsourceScale.le hsourceE
  have htargetCost_floor : c ≤
      (((test' i).geometry.determination sign j).scale j z).re +
        (test' i).path.enteringExceptional j := by
    calc
      c ≤ (((test' i).geometry.determination sign j).scale j z).re := htargetScaleFloor
      _ ≤ (((test' i).geometry.determination sign j).scale j z).re +
          (test' i).path.enteringExceptional j := le_add_of_nonneg_right htargetE
  have hKnonneg : 0 ≤ max K 0 := le_max_right _ _
  have hgrowth : Real.log (max 1 ‖deriv (test (index i)).ordinary.value z‖) ≤
      max K 0 * ((((test (index i)).geometry.determination sign j).scale j z).re +
        (test (index i)).path.enteringExceptional j) := by
    calc
      Real.log (max 1 ‖deriv (test (index i)).ordinary.value z‖) ≤
          K * ((((test (index i)).geometry.determination sign j).scale j z).re +
            (test (index i)).path.enteringExceptional j) := hK _ _ _ _ hzOld ((hcut i).trans hf) hreadyOld
      _ ≤ max K 0 * ((((test (index i)).geometry.determination sign j).scale j z).re +
            (test (index i)).path.enteringExceptional j) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hsourceCost_nonneg
  have hcomp := hscale i sign j z hz hready'
  have hgrowth' : Real.log (max 1 ‖deriv (test (index i)).ordinary.value z‖) ≤
      max K 0 * ((((test' i).geometry.determination sign j).scale j z).re +
        (test' i).path.enteringExceptional j) :=
    hgrowth.trans (mul_le_mul_of_nonneg_left hcomp hKnonneg)
  have hlogmono : Real.log (max 1 ‖deriv (test' i).ordinary.value z‖) ≤
      Real.log (max 1 (A * ‖deriv (test (index i)).ordinary.value z‖ + B)) := by
    apply Real.log_le_log
    · positivity
    · exact max_le_max le_rfl (hderiv i sign j z hz hf hready')
  have hsourceNorm_nonneg :
      0 ≤ ‖deriv (test (index i)).ordinary.value z‖ := norm_nonneg _
  have hlogaff := log_max_affine_le_local hA hB hsourceNorm_nonneg
  have hlog : Real.log (max 1 ‖deriv (test' i).ordinary.value z‖) ≤
      C + Real.log (max 1 ‖deriv (test (index i)).ordinary.value z‖) := by
    calc
      _ ≤ Real.log (max 1 (A * ‖deriv (test (index i)).ordinary.value z‖ + B)) := hlogmono
      _ ≤ C + Real.log (max 1 ‖deriv (test (index i)).ordinary.value z‖) := by
        simpa [C] using hlogaff
  have habsorb : C ≤ C / c *
      ((((test' i).geometry.determination sign j).scale j z).re +
        (test' i).path.enteringExceptional j) := by
    calc
      C = C / c * c := by field_simp [ne_of_gt hc]
      _ ≤ C / c * ((((test' i).geometry.determination sign j).scale j z).re +
            (test' i).path.enteringExceptional j) :=
        mul_le_mul_of_nonneg_left htargetCost_floor (div_nonneg hC hc.le)
  calc
    Real.log (max 1 ‖deriv (test' i).ordinary.value z‖) ≤
        C + max K 0 * ((((test' i).geometry.determination sign j).scale j z).re +
          (test' i).path.enteringExceptional j) :=
      hlog.trans (add_le_add le_rfl hgrowth')
    _ ≤ (max K 0 + C / c) *
        ((((test' i).geometry.determination sign j).scale j z).re +
          (test' i).path.enteringExceptional j) := by
      calc
        _ ≤ C / c * ((((test' i).geometry.determination sign j).scale j z).re +
              (test' i).path.enteringExceptional j) +
            max K 0 * ((((test' i).geometry.determination sign j).scale j z).re +
              (test' i).path.enteringExceptional j) :=
          add_le_add habsorb le_rfl
        _ = _ := by ring

end Hilbert16.Blueprint
