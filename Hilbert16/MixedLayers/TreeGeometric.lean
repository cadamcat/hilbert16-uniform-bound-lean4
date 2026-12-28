import Mathlib.Analysis.Complex.Exponential
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedTrees.InputCount
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.ListTsumProd
import Hilbert16.MixedLayers.Pending.MajorantDouble
import Hilbert16.MixedLayers.Pending.OptionCount
import Hilbert16.MixedLayers.Pending.OptionWeightProd
import Hilbert16.MixedLayers.Pending.PiTsumProd
import Hilbert16.MixedLayers.Pending.TreeSomeCount
import Hilbert16.MixedLayers.RoomPos
import Hilbert16.MixedLayers.TreeMajorant
/-!
# Geometric bounds for ordered-tree majorants

An ordered tree is encoded by its event count, its event indices and its
children lists. Since every nonroot event is a child exactly once, the
`some` entries number one less than the events; weighting each of them by
`1 / (2r)` instead of the state Cauchy factor costs `(4r / stateRadius)^(r-1)`,
which the factorial pays up to `e^r`. The children lists and the event
indices then sum independently, and every event carries a fast factor. For
small amplitude and input rooms the total is at most one; doubling both
rooms multiplies a tree by two to its mass, which gives the geometric bound
at every mass.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators ENNReal

/-- The code of an ordered tree: event count, event indices and children lists. -/
def OrderedMixedTree.code {S : MixedSpec} (T : OrderedMixedTree S) :
    Σ r : ℕ, (Fin r → MixedFastIndex S) × (Fin r → List (Option (Fin r))) :=
  ⟨T.eventCount, T.index, T.children⟩

theorem OrderedMixedTree.code_injective (S : MixedSpec) :
    Function.Injective (@OrderedMixedTree.code S) := by
  rintro ⟨r, hr, i, c, h1, h2, h3, h4⟩ ⟨r', hr', i', c', h1', h2', h3', h4'⟩ h
  simp only [OrderedMixedTree.code, Sigma.mk.inj_iff] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- The weight of one event index: zero without a fast factor, otherwise the
field bound with the compensated profile factor and the amplitude power. -/
def treeIndexWeight (S : MixedSpec) (x : ℝ) (μ : MixedFastIndex S) : ℝ≥0∞ :=
  if μ = 0 then 0 else
    ENNReal.ofReal ((1 + 4 / S.fastLower) * S.field.bound * x ^ additiveFastDegree μ)

/-- The weight of one children entry: `y` for an input leaf, `1 / (2r)` for an event. -/
def treeEntryWeight (r : ℕ) (y : ℝ) (o : Option (Fin r)) : ℝ≥0∞ :=
  Option.elim o (ENNReal.ofReal y) (fun _ => ENNReal.ofReal (1 / (2 * r)))

/-- The weight of a code; a code with no event weighs zero. -/
def treeCodeWeight (S : MixedSpec) (x y : ℝ)
    (z : Σ r : ℕ, (Fin r → MixedFastIndex S) × (Fin r → List (Option (Fin r)))) : ℝ≥0∞ :=
  if 1 ≤ z.1 then
    ENNReal.ofReal ((4 * z.1 / S.stateRadius) ^ (z.1 - 1) / (z.1.factorial : ℝ)) *
      (∏ e, treeIndexWeight S x (z.2.1 e)) *
        ∏ e, ((z.2.2 e).map (treeEntryWeight z.1 y)).prod
  else 0

/-- Entries of a children list that are events. -/
theorem OrderedMixedTree.sum_some_entries {S : MixedSpec} (T : OrderedMixedTree S) :
    ∑ e, ((T.children e).length - (T.children e).count none) = T.eventCount - 1 := by
  rw [← OrderedMixedTree.sum_count_some T]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [list_length_eq_count_none_add_sum (T.children e), Nat.add_sub_cancel_left]

theorem OrderedMixedTree.index_ne_zero {S : MixedSpec} (T : OrderedMixedTree S)
    (e : Fin T.eventCount) : T.index e ≠ 0 := by
  intro h
  rcases T.fast_event e with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ <;> simp [h] at hj

/-- The majorant splits into one event factor and one children-list factor per event. -/
theorem mixedTreeMajorant_eq_prod (S : MixedSpec) (amplitude inputRadius : ℝ)
    (T : OrderedMixedTree S) :
    mixedTreeMajorant S amplitude inputRadius T =
      (∏ e, ((1 + 4 / S.fastLower) * S.field.bound *
        (8 * amplitude / S.profileRadius) ^ additiveFastDegree (T.index e))) *
      ∏ e, ((4 * inputRadius * (2 / S.stateRadius)) ^ (T.children e).count none *
        (2 / S.stateRadius) ^ ((T.children e).length - (T.children e).count none)) := by
  unfold mixedTreeMajorant OrderedMixedTree.inputCount
  rw [← Finset.prod_pow_eq_pow_sum]
  have hκ : (1 + 4 / S.fastLower) ^ T.eventCount =
      ∏ _e : Fin T.eventCount, (1 + 4 / S.fastLower) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hκ, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  have hlen : (T.children e).length = (T.children e).count none +
      ((T.children e).length - (T.children e).count none) :=
    (Nat.add_sub_cancel' (List.count_le_length)).symm
  set cn := (T.children e).count none
  set cs := (T.children e).length - cn
  rw [hlen, pow_add, mul_pow (4 * inputRadius)]
  ring

theorem treeEntryWeight_prod (r : ℕ) (y : ℝ) (L : List (Option (Fin r))) :
    (L.map (treeEntryWeight r y)).prod =
      ENNReal.ofReal y ^ L.count none * ENNReal.ofReal (1 / (2 * r)) ^ (L.length - L.count none) :=
  list_prod_map_option_elim L _ _

/-- One tree's majorant over its factorial is the weight of its code. -/
theorem ofReal_majorant_div_eq (S : MixedSpec) {amplitude inputRadius : ℝ}
    (ha : 0 ≤ amplitude) (hi : 0 ≤ inputRadius) (T : OrderedMixedTree S) :
    ENNReal.ofReal (mixedTreeMajorant S amplitude inputRadius T / (T.eventCount.factorial : ℝ)) =
      treeCodeWeight S (8 * amplitude / S.profileRadius) (4 * inputRadius * (2 / S.stateRadius))
        (OrderedMixedTree.code T) := by
  have hr : 1 ≤ T.eventCount := T.event_positive
  have hrs := S.stateRadius_positive
  have hR := S.profileRadius_positive
  have hfl := S.fastLower_positive
  have hB := S.field.bound_positive
  have hx : 0 ≤ 8 * amplitude / S.profileRadius := by positivity
  have hy : 0 ≤ 4 * inputRadius * (2 / S.stateRadius) := by positivity
  have hrpos : (0 : ℝ) < T.eventCount := by exact_mod_cast hr
  set x := 8 * amplitude / S.profileRadius
  set y := 4 * inputRadius * (2 / S.stateRadius)
  set κ := 1 + 4 / S.fastLower
  have hκ : 0 < κ := by positivity
  unfold treeCodeWeight
  rw [if_pos (show 1 ≤ (OrderedMixedTree.code T).1 from hr)]
  change _ = ENNReal.ofReal ((4 * (T.eventCount : ℝ) / S.stateRadius) ^ (T.eventCount - 1) /
      (T.eventCount.factorial : ℝ)) * (∏ e, treeIndexWeight S x (T.index e)) *
        ∏ e, ((T.children e).map (treeEntryWeight T.eventCount y)).prod
  rw [mixedTreeMajorant_eq_prod]
  -- the event lists: `2 / stateRadius` on events becomes `(4r / stateRadius) * (1 / (2r))`
  have hsplit : ∀ w : ℝ, (∏ e, (y ^ (T.children e).count none *
      w ^ ((T.children e).length - (T.children e).count none))) =
      (∏ e, y ^ (T.children e).count none) * w ^ (T.eventCount - 1) := by
    intro w
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum Finset.univ
      (fun e => (T.children e).length - (T.children e).count none) w,
      OrderedMixedTree.sum_some_entries T]
  have hw : (2 / S.stateRadius) ^ (T.eventCount - 1) =
      (4 * (T.eventCount : ℝ) / S.stateRadius) ^ (T.eventCount - 1) * (1 / (2 * (T.eventCount : ℝ))) ^ (T.eventCount - 1) := by
    rw [← mul_pow]
    congr 1
    field_simp
    ring
  have hreal : (∏ e, (κ * S.field.bound * x ^ additiveFastDegree (T.index e))) *
      (∏ e, (y ^ (T.children e).count none *
        (2 / S.stateRadius) ^ ((T.children e).length - (T.children e).count none))) /
        (T.eventCount.factorial : ℝ) =
      ((4 * (T.eventCount : ℝ) / S.stateRadius) ^ (T.eventCount - 1) / (T.eventCount.factorial : ℝ)) *
        (∏ e, (κ * S.field.bound * x ^ additiveFastDegree (T.index e))) *
        ∏ e, (y ^ (T.children e).count none *
          (1 / (2 * (T.eventCount : ℝ))) ^ ((T.children e).length - (T.children e).count none)) := by
    rw [hsplit, hsplit, hw]
    ring
  rw [hreal]
  have h1 : 0 ≤ (4 * (T.eventCount : ℝ) / S.stateRadius) ^ (T.eventCount - 1) / (T.eventCount.factorial : ℝ) := by positivity
  have h2 : 0 ≤ ∏ e, (κ * S.field.bound * x ^ additiveFastDegree (T.index e)) :=
    Finset.prod_nonneg fun e _ => by positivity
  rw [ENNReal.ofReal_mul (mul_nonneg h1 h2), ENNReal.ofReal_mul h1,
    ENNReal.ofReal_prod_of_nonneg (fun e _ => by positivity),
    ENNReal.ofReal_prod_of_nonneg (fun e _ => by positivity)]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) ?_
  · refine Finset.prod_congr rfl fun e _ => ?_
    unfold treeIndexWeight
    rw [if_neg (OrderedMixedTree.index_ne_zero T e)]
  · refine Finset.prod_congr rfl fun e _ => ?_
    rw [treeEntryWeight_prod, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hy,
      ENNReal.ofReal_pow (by positivity)]

/-- The codes with `r ≥ 1` events sum to a product of independent index and
list sums. -/
theorem tsum_treeCodeWeight_level (S : MixedSpec) (x y : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    ∑' p : (Fin r → MixedFastIndex S) × (Fin r → List (Option (Fin r))),
      treeCodeWeight S x y ⟨r, p⟩ =
      ENNReal.ofReal ((4 * r / S.stateRadius) ^ (r - 1) / (r.factorial : ℝ)) *
        (∑' μ, treeIndexWeight S x μ) ^ r *
          (∑' L : List (Option (Fin r)), (L.map (treeEntryWeight r y)).prod) ^ r := by
  simp only [treeCodeWeight, if_pos hr]
  rw [ENNReal.tsum_prod']
  have hin : ∀ a : Fin r → MixedFastIndex S,
      ∑' b : Fin r → List (Option (Fin r)),
        (ENNReal.ofReal ((4 * r / S.stateRadius) ^ (r - 1) / (r.factorial : ℝ)) *
          ∏ e, treeIndexWeight S x (a e)) * ∏ e, ((b e).map (treeEntryWeight r y)).prod =
      (ENNReal.ofReal ((4 * r / S.stateRadius) ^ (r - 1) / (r.factorial : ℝ)) *
          ∏ e, treeIndexWeight S x (a e)) *
        ∑' b : Fin r → List (Option (Fin r)), ∏ e, ((b e).map (treeEntryWeight r y)).prod :=
    fun a => ENNReal.tsum_mul_left
  simp only [hin]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ennreal_tsum_pi_prod,
    ennreal_tsum_pi_prod r (fun L : List (Option (Fin r)) => (L.map (treeEntryWeight r y)).prod)]

/-- Every event index carries a fast factor, so the index sum is linear in
the amplitude factor. -/
theorem tsum_treeIndexWeight_le (S : MixedSpec) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    ∑' μ, treeIndexWeight S x μ ≤
      ENNReal.ofReal (2 * ((1 + 4 / S.fastLower) * S.field.bound) * x) *
        2 ^ (S.left.count + S.right.count) := by
  have hfl := S.fastLower_positive
  have hB := S.field.bound_positive
  have hκ : 0 ≤ (1 + 4 / S.fastLower) * S.field.bound := by positivity
  have hterm : ∀ μ : MixedFastIndex S, treeIndexWeight S x μ ≤
      ENNReal.ofReal (2 * ((1 + 4 / S.fastLower) * S.field.bound) * x) *
        ∏ i, (2⁻¹ : ℝ≥0∞) ^ μ i := by
    intro μ
    unfold treeIndexWeight
    split_ifs with hμ
    · exact zero_le'
    have hd : 1 ≤ additiveFastDegree μ := by
      by_contra hd
      push_neg at hd
      apply hμ
      funext i
      have hle : μ i ≤ additiveFastDegree μ :=
        Finset.single_le_sum (f := μ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [Pi.zero_apply]
      omega
    rw [Finset.prod_pow_eq_pow_sum]
    change _ ≤ _ * (2⁻¹ : ℝ≥0∞) ^ additiveFastDegree μ
    have hhalf : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [hhalf, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨d, hd'⟩ : ∃ d, additiveFastDegree μ = d + 1 := ⟨_, (Nat.sub_add_cancel hd).symm⟩
    rw [hd', pow_succ, pow_succ]
    have hxd : x ^ d ≤ (1 / 2) ^ d := pow_le_pow_left₀ hx hx' d
    nlinarith [mul_le_mul_of_nonneg_left hxd (mul_nonneg hκ hx), pow_nonneg hx d]
  calc ∑' μ, treeIndexWeight S x μ
      ≤ ∑' μ : MixedFastIndex S, ENNReal.ofReal (2 * ((1 + 4 / S.fastLower) * S.field.bound) * x) *
          ∏ i, (2⁻¹ : ℝ≥0∞) ^ μ i := ENNReal.tsum_le_tsum hterm
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ennreal_tsum_pi_prod, ENNReal.tsum_geometric_two]

/-- The children lists of codes with `r ≥ 1` events sum to at most four. -/
theorem tsum_treeEntryWeight_le (r : ℕ) (hr : 1 ≤ r) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    ∑' L : List (Option (Fin r)), (L.map (treeEntryWeight r y)).prod ≤ 4 := by
  rw [ennreal_tsum_list_prod, Fintype.sum_option]
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hsum : treeEntryWeight r y none + ∑ c : Fin r, treeEntryWeight r y (some c) =
      ENNReal.ofReal (y + 1 / 2) := by
    simp only [treeEntryWeight, Option.elim, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add hy (by positivity)]
    congr 1
    field_simp
  rw [hsum, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
    ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_ofNat 4]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- The factorial pays the event-entry reweighting up to `e ^ r`. -/
theorem levelConstant_le (S : MixedSpec) {r : ℕ} (hr : 1 ≤ r) :
    (4 * r / S.stateRadius) ^ (r - 1) / (r.factorial : ℝ) ≤
      S.stateRadius / 4 * (4 * Real.exp 1 / S.stateRadius) ^ r := by
  have hrs := S.stateRadius_positive
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hfac : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hkey : (r : ℝ) ^ (r - 1) / (r.factorial : ℝ) ≤ Real.exp 1 ^ r := by
    calc (r : ℝ) ^ (r - 1) / (r.factorial : ℝ) ≤ (r : ℝ) ^ r / (r.factorial : ℝ) := by
          gcongr
          exact Nat.sub_le r 1
      _ ≤ Real.exp r := Real.pow_div_factorial_le_exp (x := (r : ℝ)) (hx := by positivity) (n := r)
      _ = Real.exp 1 ^ r := by rw [← Real.exp_nat_mul, mul_one]
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  simp only [Nat.add_sub_cancel] at hkey ⊢
  have h4 : (4 * ((s + 1 : ℕ) : ℝ) / S.stateRadius) ^ s =
      (4 / S.stateRadius) ^ s * ((s + 1 : ℕ) : ℝ) ^ s := by
    rw [← mul_pow]; congr 1; ring
  rw [h4, mul_div_assoc]
  calc (4 / S.stateRadius) ^ s * (((s + 1 : ℕ) : ℝ) ^ s / ((s + 1).factorial : ℝ))
      ≤ (4 / S.stateRadius) ^ s * Real.exp 1 ^ (s + 1) := by gcongr
    _ = S.stateRadius / 4 * (4 * Real.exp 1 / S.stateRadius) ^ (s + 1) := by
      rw [show 4 * Real.exp 1 / S.stateRadius = (4 / S.stateRadius) * Real.exp 1 by ring,
        mul_pow, pow_succ (4 / S.stateRadius)]
      field_simp

/-- For small amplitude and input rooms all ordered-tree majorants over their
factorials sum to at most one. -/
theorem tsum_ofReal_mixedTreeMajorant_le_one :
    ∃ amplitude₁ inputRadius₁ : MixedRoomData → ℝ,
      (∀ D, 0 < amplitude₁ D ∧ 0 < inputRadius₁ D) ∧ ∀ S : MixedSpec,
      ∀ amplitude inputRadius : ℝ, 0 ≤ amplitude → amplitude ≤ amplitude₁ (mixedRoomData S) →
        0 ≤ inputRadius → inputRadius ≤ inputRadius₁ (mixedRoomData S) →
        ∑' T : OrderedMixedTree S, ENNReal.ofReal
          (mixedTreeMajorant S amplitude inputRadius T / (T.eventCount.factorial : ℝ)) ≤ 1 := by
  let x1f : MixedRoomData → ℝ := fun D =>
    let Θ := 4 * Real.exp 1 / D.stateRadius *
      (2 * ((1 + 4 / D.fastLower) * D.fieldBound) * 2 ^ (D.left.count + D.right.count)) * 4
    min (1 / 2) (min (1 / (2 * Θ)) (2 / (D.stateRadius * Θ)))
  refine ⟨fun D => roomPos (D.profileRadius * x1f D / 8), fun D => roomPos (D.stateRadius / 32),
    fun D => ⟨roomPos_pos _, roomPos_pos _⟩, fun S => ?_⟩
  have hrs := S.stateRadius_positive
  have hR := S.profileRadius_positive
  have hfl := S.fastLower_positive
  have hB := S.field.bound_positive
  set c := S.left.count + S.right.count
  set κB := (1 + 4 / S.fastLower) * S.field.bound with hκB_def
  have hκB : 0 < κB := by positivity
  set Θ := 4 * Real.exp 1 / S.stateRadius * (2 * κB * 2 ^ c) * 4 with hΘ_def
  have hΘ : 0 < Θ := by positivity
  set x₁ := min (1 / 2) (min (1 / (2 * Θ)) (2 / (S.stateRadius * Θ))) with hx₁_def
  have hx₁ : 0 < x₁ := by positivity
  have hA1 : roomPos ((mixedRoomData S).profileRadius * x1f (mixedRoomData S) / 8) =
      S.profileRadius * x₁ / 8 := by
    show roomPos (S.profileRadius * x₁ / 8) = _
    exact roomPos_of_pos (by positivity)
  have hI1 : roomPos ((mixedRoomData S).stateRadius / 32) = S.stateRadius / 32 := by
    show roomPos (S.stateRadius / 32) = _
    exact roomPos_of_pos (by positivity)
  intro amplitude inputRadius ha ha' hi hi'
  simp only [hA1, hI1] at ha' hi'
  set x := 8 * amplitude / S.profileRadius with hx_def
  set y := 4 * inputRadius * (2 / S.stateRadius) with hy_def
  have hx : 0 ≤ x := by positivity
  have hxx₁ : x ≤ x₁ := by
    rw [hx_def, div_le_iff₀ hR]
    linarith
  have hx2 : x ≤ 1 / 2 := hxx₁.trans (min_le_left _ _)
  have hy : 0 ≤ y := by positivity
  have hy4 : y ≤ 1 / 4 := by
    rw [hy_def]
    have : 4 * inputRadius * (2 / S.stateRadius) = 8 * inputRadius / S.stateRadius := by ring
    rw [this, div_le_iff₀ hrs]
    linarith
  set t := Θ * x with ht_def
  have ht0 : 0 ≤ t := by positivity
  have ht2 : t ≤ 1 / 2 := by
    have h := hxx₁.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc t = Θ * x := rfl
      _ ≤ Θ * (1 / (2 * Θ)) := by gcongr
      _ = 1 / 2 := by field_simp
  have htr : t ≤ 2 / S.stateRadius := by
    have h := hxx₁.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc t = Θ * x := rfl
      _ ≤ Θ * (2 / (S.stateRadius * Θ)) := by gcongr
      _ = 2 / S.stateRadius := by field_simp
  -- the level bound
  have hlevel : ∀ r : ℕ, ∑' p : (Fin (r + 1) → MixedFastIndex S) ×
      (Fin (r + 1) → List (Option (Fin (r + 1)))), treeCodeWeight S x y ⟨r + 1, p⟩ ≤
        ENNReal.ofReal (S.stateRadius / 4) * ENNReal.ofReal t ^ (r + 1) := by
    intro r
    rw [tsum_treeCodeWeight_level S x y (Nat.succ_pos r)]
    have hc := ENNReal.ofReal_le_ofReal (levelConstant_le S (Nat.succ_pos r))
    have hi1 := tsum_treeIndexWeight_le S hx hx2
    have hl1 := tsum_treeEntryWeight_le (r + 1) (Nat.succ_pos r) hy hy4
    calc _ ≤ ENNReal.ofReal (S.stateRadius / 4 * (4 * Real.exp 1 / S.stateRadius) ^ (r + 1)) *
          (ENNReal.ofReal (2 * κB * x) * 2 ^ c) ^ (r + 1) * 4 ^ (r + 1) := by
          gcongr
      _ = ENNReal.ofReal (S.stateRadius / 4) * ENNReal.ofReal t ^ (r + 1) := by
          have e1 : ENNReal.ofReal t = ENNReal.ofReal (4 * Real.exp 1 / S.stateRadius) *
              (ENNReal.ofReal (2 * κB * x) * 2 ^ c) * 4 := by
            have : t = 4 * Real.exp 1 / S.stateRadius * (2 * κB * x * 2 ^ c) * 4 := by
              rw [ht_def, hΘ_def]; ring
            rw [this, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
              ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
          rw [e1, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
          ring
  have hzero : ∑' p : (Fin 0 → MixedFastIndex S) × (Fin 0 → List (Option (Fin 0))),
      treeCodeWeight S x y ⟨0, p⟩ = 0 := by
    simp [treeCodeWeight]
  calc ∑' T : OrderedMixedTree S, ENNReal.ofReal
        (mixedTreeMajorant S amplitude inputRadius T / (T.eventCount.factorial : ℝ))
      = ∑' T : OrderedMixedTree S, treeCodeWeight S x y (OrderedMixedTree.code T) :=
        tsum_congr fun T => ofReal_majorant_div_eq S ha hi T
    _ ≤ ∑' z, treeCodeWeight S x y z :=
        ENNReal.tsum_comp_le_tsum_of_injective (OrderedMixedTree.code_injective S) _
    _ = ∑' r, ∑' p, treeCodeWeight S x y ⟨r, p⟩ := ENNReal.tsum_sigma' _
    _ = ∑' r : ℕ, ∑' p, treeCodeWeight S x y ⟨r + 1, p⟩ := by
        rw [tsum_eq_zero_add' ENNReal.summable, hzero, zero_add]
    _ ≤ ∑' r : ℕ, ENNReal.ofReal (S.stateRadius / 4) * ENNReal.ofReal t ^ (r + 1) :=
        ENNReal.tsum_le_tsum hlevel
    _ = ENNReal.ofReal (S.stateRadius / 4) * (ENNReal.ofReal t * (1 - ENNReal.ofReal t)⁻¹) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one]
    _ ≤ 1 := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ ht0,
          ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_mul ht0,
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h1t : (1 - t)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        have h0t : 0 ≤ (1 - t)⁻¹ := inv_nonneg.mpr (by linarith)
        calc S.stateRadius / 4 * (t * (1 - t)⁻¹) ≤ S.stateRadius / 4 * (2 / S.stateRadius * 2) := by
              gcongr
          _ = 1 := by field_simp; ring

/-- On small rooms the majorants over their factorials are summable with sum at most one. -/
theorem exists_summable_mixedTreeMajorant :
    ∃ amplitude₁ inputRadius₁ : MixedRoomData → ℝ,
      (∀ D, 0 < amplitude₁ D ∧ 0 < inputRadius₁ D) ∧ ∀ S : MixedSpec,
      ∀ amplitude inputRadius : ℝ, 0 ≤ amplitude → amplitude ≤ amplitude₁ (mixedRoomData S) →
        0 ≤ inputRadius → inputRadius ≤ inputRadius₁ (mixedRoomData S) →
        Summable (fun T : OrderedMixedTree S =>
          mixedTreeMajorant S amplitude inputRadius T / (T.eventCount.factorial : ℝ)) ∧
        (∑' T : OrderedMixedTree S,
          mixedTreeMajorant S amplitude inputRadius T / (T.eventCount.factorial : ℝ)) ≤ 1 := by
  obtain ⟨a₁, ρ₁, hpos, hbound'⟩ := tsum_ofReal_mixedTreeMajorant_le_one
  refine ⟨a₁, ρ₁, hpos, fun S a ρ ha ha' hρ hρ' => ?_⟩
  have hbound := hbound' S
  have hnonneg : ∀ T : OrderedMixedTree S,
      0 ≤ mixedTreeMajorant S a ρ T / (T.eventCount.factorial : ℝ) := fun T =>
    div_nonneg (mixedTreeMajorant_nonneg S ha hρ T) (Nat.cast_nonneg _)
  have h := hbound a ρ ha ha' hρ hρ'
  have hne : ∑' T : OrderedMixedTree S, ENNReal.ofReal
      (mixedTreeMajorant S a ρ T / (T.eventCount.factorial : ℝ)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top h
  have hs : Summable (fun T : OrderedMixedTree S =>
      mixedTreeMajorant S a ρ T / (T.eventCount.factorial : ℝ)) :=
    (ENNReal.summable_toReal hne).congr fun T => ENNReal.toReal_ofReal (hnonneg T)
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hs] at h
  exact ENNReal.ofReal_le_one.mp h

end Hilbert16.MixedLayers
