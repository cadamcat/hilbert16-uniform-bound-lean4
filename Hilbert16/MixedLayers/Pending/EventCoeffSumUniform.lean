import Hilbert16.AdditivePrimitives.JetCauchy
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedEventCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Forests
/-!
# Weighted sums of event coefficients on explicit rooms
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private theorem mixedEventWord_length {n : ℕ} {β : Type*} (α : Fin n → ℕ)
    (g : Fin n → β) :
    ((List.finRange n).flatMap (fun i => List.replicate (α i) (g i))).length =
      ∑ i : Fin n, α i := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [List.finRange_succ, List.flatMap_cons, List.length_append,
        List.length_replicate, List.flatMap_map,
        Fin.sum_univ_succ]
      exact congrArg (fun z => α 0 + z)
        (ih (fun i => α i.succ) (fun i => g i.succ))

private def mixedEventArgument (S : MixedSpec) (x : MixedCoefficientPoint S)
    (y : ComplexSpace (S.left.count + S.right.count + 1)) :
    ComplexSpace (S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append
    (Fin.append
      (Fin.append
        (fun i => y (Fin.castAdd 1 (Fin.castAdd S.right.count i)))
        (fun i => y (Fin.castAdd 1 (Fin.natAdd S.left.count i))))
      (fun _ : Fin 1 => (if S.damped then 0 else x.2.2.1) +
        y (Fin.last (S.left.count + S.right.count))))
    x.2.2.2

private theorem mixedEventArgument_analyticAt (S : MixedSpec) (x : MixedCoefficientPoint S)
    (y₀ : ComplexSpace (S.left.count + S.right.count + 1)) :
    AnalyticAt ℂ (mixedEventArgument S x) y₀ := by
  apply AnalyticAt.pi
  intro i
  let n := S.left.count + S.right.count + 1
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) k
      · have hcoord : AnalyticAt ℂ (fun y : ComplexSpace n =>
            y (Fin.castAdd 1 (Fin.castAdd S.right.count l))) y₀ :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ)
            (Fin.castAdd 1 (Fin.castAdd S.right.count l))).analyticAt y₀
        simpa [mixedEventArgument, Fin.append_left, Fin.append_right] using hcoord
      · have hcoord : AnalyticAt ℂ (fun y : ComplexSpace n =>
            y (Fin.castAdd 1 (Fin.natAdd S.left.count l))) y₀ :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ)
            (Fin.castAdd 1 (Fin.natAdd S.left.count l))).analyticAt y₀
        simpa [mixedEventArgument, Fin.append_left, Fin.append_right] using hcoord
    · have hcoord : AnalyticAt ℂ (fun y : ComplexSpace n =>
          (if S.damped then 0 else x.2.2.1) + y (Fin.last (S.left.count + S.right.count))) y₀ :=
        analyticAt_const.add ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ)
          (Fin.last (S.left.count + S.right.count))).analyticAt y₀)
      simpa [mixedEventArgument, Fin.append_left, Fin.append_right] using hcoord
  · simpa [mixedEventArgument, Fin.append_right] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ComplexSpace n => x.2.2.2 j) y₀)

private theorem mixedEventArgument_mapsTo_domain (S : MixedSpec)
    (x : MixedCoefficientPoint S)
    (hx : x ∈ mixedCoefficientBox S S.profileRadius (S.stateRadius / 4)
      (S.parameterRadius / 4))
    (y : ComplexSpace (S.left.count + S.right.count + 1))
    (hy : y ∈ Metric.ball 0 (3 * min S.profileRadius S.stateRadius / 4)) :
    mixedEventArgument S x y ∈ S.field.domain := by
  simp only [mixedCoefficientBox, Set.mem_setOf_eq] at hx
  rcases hx with ⟨_, _, hxstate, hxparameter⟩
  rw [Metric.mem_ball, dist_eq_norm, sub_zero] at hy
  have hleft : ‖fun i : Fin S.left.count =>
      y (Fin.castAdd 1 (Fin.castAdd S.right.count i))‖ ≤ ‖y‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2
    intro i
    exact norm_le_pi_norm y _
  have hright : ‖fun i : Fin S.right.count =>
      y (Fin.castAdd 1 (Fin.natAdd S.left.count i))‖ ≤ ‖y‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2
    intro i
    exact norm_le_pi_norm y _
  have hprofile : 3 * min S.profileRadius S.stateRadius / 4 < S.profileRadius := by
    calc
      3 * min S.profileRadius S.stateRadius / 4 ≤ 3 * S.profileRadius / 4 := by
        gcongr
        exact min_le_left _ _
      _ < S.profileRadius := by linarith [S.profileRadius_positive]
  have hstatebase : ‖(if S.damped then 0 else x.2.2.1) -
      (S.stateCenter : ℂ)‖ ≤ S.stateRadius / 4 := by
    by_cases hd : S.damped
    · simp only [if_pos hd]
      rw [S.damped_center hd]
      simp
      exact div_nonneg (le_of_lt S.stateRadius_positive) (by norm_num)
    · simp only [if_neg hd]
      exact hxstate.le
  have hstate : ‖(if S.damped then 0 else x.2.2.1) +
      y (Fin.last (S.left.count + S.right.count)) - (S.stateCenter : ℂ)‖ <
        S.stateRadius := by
    have hmove : ‖(if S.damped then 0 else x.2.2.1) +
        y (Fin.last (S.left.count + S.right.count)) - (S.stateCenter : ℂ)‖ ≤
          ‖(if S.damped then 0 else x.2.2.1) - (S.stateCenter : ℂ)‖ +
            ‖y (Fin.last (S.left.count + S.right.count))‖ := by
      have heq : (if S.damped then 0 else x.2.2.1) +
          y (Fin.last (S.left.count + S.right.count)) - (S.stateCenter : ℂ) =
          ((if S.damped then 0 else x.2.2.1) - (S.stateCenter : ℂ)) +
            y (Fin.last (S.left.count + S.right.count)) := by abel
      rw [heq]
      exact norm_add_le _ _
    calc
      _ ≤ S.stateRadius / 4 + ‖y (Fin.last (S.left.count + S.right.count))‖ :=
        hmove.trans (add_le_add hstatebase le_rfl)
      _ ≤ S.stateRadius / 4 + ‖y‖ := by gcongr; exact norm_le_pi_norm y _
      _ < S.stateRadius / 4 + 3 * min S.profileRadius S.stateRadius / 4 := by linarith
      _ ≤ S.stateRadius := by
        have hm : min S.profileRadius S.stateRadius ≤ S.stateRadius := min_le_right _ _
        nlinarith
  have hparameter : ‖x.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius := by
    linarith [hxparameter, S.parameterRadius_positive]
  apply S.larger_room
  · calc
      ‖fun i : Fin S.left.count => y (Fin.castAdd 1 (Fin.castAdd S.right.count i))‖ ≤ ‖y‖ := hleft
      _ < 3 * min S.profileRadius S.stateRadius / 4 := hy
      _ < S.profileRadius := hprofile
  · calc
      ‖fun i : Fin S.right.count => y (Fin.castAdd 1 (Fin.natAdd S.left.count i))‖ ≤ ‖y‖ := hright
      _ < 3 * min S.profileRadius S.stateRadius / 4 := hy
      _ < S.profileRadius := hprofile
  · exact hstate
  · exact hparameter

private theorem mixedEventCoefficient_cauchy (S : MixedSpec) {x : MixedCoefficientPoint S}
    (hx : x ∈ mixedCoefficientBox S S.profileRadius (S.stateRadius / 4)
      (S.parameterRadius / 4)) (μ : MixedFastIndex S) (j : ℕ) :
    ‖mixedEventCoefficient S μ j x‖ ≤ S.field.bound *
      (((additiveFastDegree μ + j : ℕ) : ℝ) /
        (min S.profileRadius S.stateRadius / 2)) ^ (additiveFastDegree μ + j) /
      ∏ i : Fin (S.left.count + S.right.count + 1),
        ((Fin.append μ (fun _ : Fin 1 => j) i).factorial : ℝ) := by
  let n := S.left.count + S.right.count
  let α : Fin (n + 1) → ℕ := Fin.append μ (fun _ : Fin 1 => j)
  let word := (List.finRange (n + 1)).flatMap
    (fun i => List.replicate (α i) i)
  let δ := min S.profileRadius S.stateRadius / 2
  let R := 3 * min S.profileRadius S.stateRadius / 4
  have hmin : 0 < min S.profileRadius S.stateRadius :=
    lt_min S.profileRadius_positive S.stateRadius_positive
  have hδ : 0 < δ := by positivity
  have hδR : δ < R := by dsimp [δ, R]; nlinarith
  have hball : Metric.closedBall (0 : ComplexSpace (n + 1)) δ ⊆ Metric.ball 0 R := by
    intro y hy
    have hy' : dist y 0 ≤ δ := Metric.mem_closedBall.mp hy
    rw [Metric.mem_ball, dist_eq_norm, sub_zero]
    have hyNorm : ‖y‖ ≤ δ := by simpa [dist_eq_norm] using hy'
    exact lt_of_le_of_lt hyNorm hδR
  have hargAnalytic : AnalyticOnNhd ℂ (mixedEventArgument S x) Set.univ := by
    intro y _
    exact mixedEventArgument_analyticAt S x y
  have hargAnalytic' : AnalyticOnNhd ℂ (mixedEventArgument S x) (Metric.ball 0 R) :=
    hargAnalytic.mono (Set.subset_univ _)
  have hargMaps : MapsTo (mixedEventArgument S x) (Metric.ball 0 R) S.field.domain := by
    intro y hy
    simpa [R] using mixedEventArgument_mapsTo_domain S x hx y hy
  let G : ComplexSpace (n + 1) → ℂ := fun y => S.field.value (mixedEventArgument S x y)
  have hGanalytic : AnalyticOnNhd ℂ G (Metric.ball 0 R) := by
    exact S.field.analytic.comp hargAnalytic' hargMaps
  have hGbound : ∀ y ∈ Metric.closedBall (0 : ComplexSpace (n + 1)) δ, ‖G y‖ ≤ S.field.bound := by
    intro y hy
    exact S.field.bounded (mixedEventArgument S x y) (hargMaps (hball hy))
  have hsumα : ∑ i : Fin (n + 1), α i = additiveFastDegree μ + j := by
    rw [Fin.sum_univ_add]
    simp [α, Fin.append_left, Fin.append_right, additiveFastDegree]
    rfl
  have hlen : word.length = additiveFastDegree μ + j := by
    dsimp [word]
    calc
      _ = ∑ i : Fin (n + 1), α i := mixedEventWord_length α id
      _ = additiveFastDegree μ + j := hsumα
  have hjet := Hilbert16.AdditivePrimitives.norm_complexProfileJet_le hGanalytic hδ hball
    hGbound word
  have hden : ‖∏ i : Fin (n + 1), ((α i).factorial : ℂ)‖ =
      ∏ i : Fin (n + 1), ((α i).factorial : ℝ) := by
    rw [norm_prod]
    simp
  have hprodpos : 0 < ∏ i : Fin (n + 1), ((α i).factorial : ℝ) :=
    Finset.prod_pos fun i _ => by positivity
  change ‖profileTaylorCoefficient (p := 0) (Fin.append μ (fun _ : Fin 1 => j))
    (fun y => S.field.value (mixedEventArgument S x y)) 0‖ ≤ _
  rw [profileTaylorCoefficient]
  have hzero0 : (0 : ComplexSpace 0) = Fin.elim0 := Subsingleton.elim _ _
  simp only [hzero0, Fin.append_elim0]
  rw [norm_div, hden]
  calc
    ‖complexProfileJet word G 0‖ / (∏ i : Fin (n + 1), ((α i).factorial : ℝ)) ≤
        (S.field.bound * (((word.length : ℝ) / δ) ^ word.length)) /
          (∏ i : Fin (n + 1), ((α i).factorial : ℝ)) := by
          exact div_le_div_of_nonneg_right hjet (le_of_lt hprodpos)
    _ = S.field.bound * (((additiveFastDegree μ + j : ℕ) : ℝ) / δ) ^
          (additiveFastDegree μ + j) /
          ∏ i : Fin (n + 1), ((α i).factorial : ℝ) := by rw [hlen]

private theorem factorial_sum_le_pow_mul_product {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) :
    Nat.factorial (∑ i ∈ s, f i) ≤
      2 ^ ((∑ i ∈ s, f i) * s.card) * ∏ i ∈ s, Nat.factorial (f i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      simp only [Finset.sum_cons, Finset.card_cons, Finset.prod_cons]
      let m := ∑ i ∈ s, f i
      have hfact : Nat.factorial (f a + m) =
          (f a + m).choose (f a) * Nat.factorial (f a) * Nat.factorial m := by
        simpa [m, Nat.add_sub_cancel_left] using
          (Nat.choose_mul_factorial_mul_factorial
            (n := f a + m) (k := f a) (Nat.le_add_right _ _)).symm
      have hchoose : (f a + m).choose (f a) ≤ 2 ^ (f a + m) :=
        Nat.choose_le_two_pow _ _
      have hrest : Nat.factorial m ≤
          2 ^ (m * s.card) * ∏ i ∈ s, Nat.factorial (f i) := by
        simpa [m] using ih
      have hexp : (f a + m) + m * s.card ≤ (f a + m) * (s.card + 1) := by
        have hm : m ≤ f a + m := Nat.le_add_left _ _
        calc
          (f a + m) + m * s.card ≤ (f a + m) + (f a + m) * s.card :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hm) _
          _ = (f a + m) * (s.card + 1) := by rw [Nat.mul_add]; ring
      calc
        Nat.factorial (f a + m) =
            (f a + m).choose (f a) * Nat.factorial (f a) * Nat.factorial m := hfact
        _ ≤ 2 ^ (f a + m) * Nat.factorial (f a) *
            (2 ^ (m * s.card) * ∏ i ∈ s, Nat.factorial (f i)) := by
          gcongr
        _ = 2 ^ ((f a + m) + m * s.card) *
            (Nat.factorial (f a) * ∏ i ∈ s, Nat.factorial (f i)) := by
          rw [pow_add]
          ring
        _ ≤ 2 ^ ((f a + m) * (s.card + 1)) *
            (Nat.factorial (f a) * ∏ i ∈ s, Nat.factorial (f i)) := by
          gcongr
        _ = 2 ^ ((f a + m) * (s.card + 1)) *
            (Nat.factorial (f a) * ∏ i ∈ s, Nat.factorial (f i)) := rfl

private theorem factorial_product_bound_fin {m : ℕ} (α : Fin m → ℕ) :
    ((∑ i : Fin m, α i).factorial : ℝ) ≤
      (2 : ℝ) ^ ((∑ i : Fin m, α i) * m) *
        ∏ i : Fin m, ((α i).factorial : ℝ) := by
  have h := factorial_sum_le_pow_mul_product (Finset.univ : Finset (Fin m)) α
  have hnat : (∑ i : Fin m, α i).factorial ≤
      2 ^ ((∑ i : Fin m, α i) * m) * ∏ i : Fin m, (α i).factorial := by
    simpa [Fintype.card_fin] using h
  exact_mod_cast hnat

private theorem succ_le_two_pow (N : ℕ) : N + 1 ≤ 2 ^ N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      calc
        N + 1 + 1 ≤ 2 * (N + 1) := by omega
        _ ≤ 2 * 2 ^ N := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (N + 1) := by rw [pow_succ]; omega

private def mixedEventDegree (S : MixedSpec) (p : MixedEventLabel S) : ℕ :=
  additiveFastDegree p.1.1 + p.2

private def mixedEventDegreeFiber (S : MixedSpec) (N : ℕ) :=
  {p : MixedEventLabel S // mixedEventDegree S p = N}

private def mixedEventDegreeCode (S : MixedSpec) (N : ℕ)
    (p : mixedEventDegreeFiber S N) :
    (Fin (S.left.count + S.right.count) → Fin (N + 1)) × Fin (N + 1) :=
  ((fun i => ⟨p.1.1.1 i, by
      have htot : additiveFastDegree p.1.1.1 + p.1.2 = N := by
        simpa [mixedEventDegree] using p.2
      have hcoord : p.1.1.1 i ≤ additiveFastDegree p.1.1.1 :=
        Finset.single_le_sum (f := p.1.1.1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega⟩),
    ⟨p.1.2, by
      have htot : additiveFastDegree p.1.1.1 + p.1.2 = N := by
        simpa [mixedEventDegree] using p.2
      omega⟩)

private theorem mixedEventDegreeCode_injective (S : MixedSpec) (N : ℕ) :
    Function.Injective (mixedEventDegreeCode S N) := by
  intro p q h
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    funext i
    exact congrArg Fin.val
      (congrArg (fun f : Fin (S.left.count + S.right.count) → Fin (N + 1) => f i)
        (congrArg Prod.fst h))
  · exact congrArg Fin.val (congrArg Prod.snd h)

private theorem mixedEventDegreeFiber_finite (S : MixedSpec) (N : ℕ) :
    Finite (mixedEventDegreeFiber S N) := by
  exact Finite.of_injective (mixedEventDegreeCode S N)
    (mixedEventDegreeCode_injective S N)

private noncomputable instance mixedEventDegreeFiber_finite_inst (S : MixedSpec) (N : ℕ) :
    Finite (mixedEventDegreeFiber S N) :=
  mixedEventDegreeFiber_finite S N

private noncomputable instance mixedEventDegreeFiber_fintype (S : MixedSpec) (N : ℕ) :
    Fintype (mixedEventDegreeFiber S N) :=
  Fintype.ofFinite (mixedEventDegreeFiber S N)

private theorem mixedEventDegreeFiber_card_le (S : MixedSpec) (N : ℕ) :
    Fintype.card (mixedEventDegreeFiber S N) ≤
      2 ^ (N * (S.left.count + S.right.count + 1)) := by
  classical
  calc
    Fintype.card (mixedEventDegreeFiber S N) ≤
        Fintype.card ((Fin (S.left.count + S.right.count) → Fin (N + 1)) × Fin (N + 1)) :=
      Fintype.card_le_of_injective (mixedEventDegreeCode S N)
        (mixedEventDegreeCode_injective S N)
    _ = (N + 1) ^ (S.left.count + S.right.count) * (N + 1) := by simp
    _ = (N + 1) ^ (S.left.count + S.right.count + 1) := by rw [pow_succ]
    _ ≤ (2 ^ N) ^ (S.left.count + S.right.count + 1) :=
      Nat.pow_le_pow_left (succ_le_two_pow N) _
    _ = 2 ^ (N * (S.left.count + S.right.count + 1)) := by rw [pow_mul]

private def mixedEventDegreeFiber_preimage_equiv (S : MixedSpec) (N : ℕ) :
    mixedEventDegreeFiber S N ≃ mixedEventDegree S ⁻¹' {N} where
  toFun p := ⟨p.1, by
    change mixedEventDegree S p.1 ∈ ({N} : Set ℕ)
    simpa only [Set.mem_singleton_iff] using p.2⟩
  invFun p := ⟨p.1, by
    have hmem := p.2
    change mixedEventDegree S p.1 ∈ ({N} : Set ℕ) at hmem
    have hp : mixedEventDegree S p.1 = N := by
      simpa only [Set.mem_singleton_iff] using hmem
    exact hp⟩
  left_inv p := by apply Subtype.ext; rfl
  right_inv p := by apply Subtype.ext; rfl

private noncomputable instance mixedEventDegreePreimage_fintype (S : MixedSpec) (N : ℕ) :
    Fintype (mixedEventDegree S ⁻¹' {N}) :=
  Fintype.ofEquiv (mixedEventDegreeFiber S N) (mixedEventDegreeFiber_preimage_equiv S N)

private theorem mixedEventCoefficient_exp_bound (S : MixedSpec)
    {x : MixedCoefficientPoint S}
    (hx : x ∈ mixedCoefficientBox S S.profileRadius (S.stateRadius / 4)
      (S.parameterRadius / 4)) (μ : MixedFastIndex S) (j : ℕ) :
    let N := additiveFastDegree μ + j
    ‖mixedEventCoefficient S μ j x‖ ≤ S.field.bound *
      ((Real.exp 1 * (2 : ℝ) ^ (S.left.count + S.right.count + 1)) /
        (min S.profileRadius S.stateRadius / 2)) ^ N := by
  let m := S.left.count + S.right.count
  let D := m + 1
  let N := additiveFastDegree μ + j
  let α : Fin D → ℕ := Fin.append μ (fun _ : Fin 1 => j)
  let P : ℝ := ∏ i : Fin D, ((α i).factorial : ℝ)
  let δ : ℝ := min S.profileRadius S.stateRadius / 2
  have hmin : 0 < min S.profileRadius S.stateRadius :=
    lt_min S.profileRadius_positive S.stateRadius_positive
  have hδ : 0 < δ := by dsimp [δ]; exact div_pos hmin (by norm_num)
  have hsumα : ∑ i : Fin D, α i = N := by
    rw [Fin.sum_univ_add]
    simp [α, Fin.append_left, Fin.append_right, additiveFastDegree, N]
    rfl
  have hPpos : 0 < P := by
    dsimp [P]
    exact Finset.prod_pos fun i _ => by positivity
  have hfactorial : (N.factorial : ℝ) ≤ (2 : ℝ) ^ (N * D) * P := by
    simpa [P, N, D, hsumα] using factorial_product_bound_fin α
  have hNfacpos : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hratio : (1 : ℝ) / P ≤ (2 : ℝ) ^ (N * D) / (N.factorial : ℝ) := by
    exact (div_le_div_iff₀ hPpos hNfacpos).2 (by simpa [mul_comm] using hfactorial)
  have hNexp : ((N : ℝ) ^ N) / (N.factorial : ℝ) ≤ Real.exp 1 ^ N := by
    calc
      ((N : ℝ) ^ N) / (N.factorial : ℝ) ≤ Real.exp N :=
        Real.pow_div_factorial_le_exp (x := (N : ℝ)) (hx := by positivity) (n := N)
      _ = Real.exp 1 ^ N := by rw [← Real.exp_nat_mul, mul_one]
  have hExpD : (2 : ℝ) ^ (N * D) = ((2 : ℝ) ^ D) ^ N := by
    rw [Nat.mul_comm N D, pow_mul]
  have hpow : (((N : ℝ) / δ) ^ N) * (1 / P) ≤
      ((Real.exp 1 * (2 : ℝ) ^ D) / δ) ^ N := by
    calc
      (((N : ℝ) / δ) ^ N) * (1 / P) ≤
          (((N : ℝ) / δ) ^ N) * ((2 : ℝ) ^ (N * D) / (N.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = ((((N : ℝ) ^ N) / (N.factorial : ℝ)) *
          (2 : ℝ) ^ (N * D)) / δ ^ N := by rw [div_pow]; ring
      _ ≤ (Real.exp 1 ^ N * ((2 : ℝ) ^ D) ^ N) / δ ^ N := by
        rw [hExpD]
        apply div_le_div_of_nonneg_right _ (pow_nonneg hδ.le N)
        exact mul_le_mul_of_nonneg_right hNexp (by positivity)
      _ = ((Real.exp 1 * (2 : ℝ) ^ D) / δ) ^ N := by
        rw [← mul_pow, ← div_pow]
  have hcoef := mixedEventCoefficient_cauchy S hx μ j
  have hcoef' : ‖mixedEventCoefficient S μ j x‖ ≤
      S.field.bound * (((N : ℝ) / δ) ^ N) / P := by
    change ‖mixedEventCoefficient S μ j x‖ ≤ S.field.bound *
      (((additiveFastDegree μ + j : ℕ) : ℝ) /
        (min S.profileRadius S.stateRadius / 2)) ^ (additiveFastDegree μ + j) /
      ∏ i : Fin D, ((α i).factorial : ℝ)
    exact hcoef
  change ‖mixedEventCoefficient S μ j x‖ ≤ _
  calc
    ‖mixedEventCoefficient S μ j x‖ ≤
        S.field.bound * (((N : ℝ) / δ) ^ N) / P := hcoef'
    _ = S.field.bound * ((((N : ℝ) / δ) ^ N) * (1 / P)) := by ring
    _ ≤ S.field.bound * ((Real.exp 1 * (2 : ℝ) ^ D) / δ) ^ N :=
      mul_le_mul_of_nonneg_left hpow (le_of_lt S.field.bound_positive)

private theorem additiveFastDegree_pos_of_mixedFast (S : MixedSpec)
    (μ : MixedFastIndex S) (hμ : IsMixedFast S μ) :
    0 < additiveFastDegree μ := by
  rcases hμ with ⟨i, _, hi⟩ | ⟨i, _, hi⟩
  · have hle : μ (Fin.castAdd S.right.count i) ≤ additiveFastDegree μ :=
      Finset.single_le_sum (f := μ) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (Fin.castAdd S.right.count i))
    exact lt_of_lt_of_le hi hle
  · have hle : μ (Fin.natAdd S.left.count i) ≤ additiveFastDegree μ :=
      Finset.single_le_sum (f := μ) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (Fin.natAdd S.left.count i))
    exact lt_of_lt_of_le hi hle

/-- Weighted sums of the event coefficients, with explicit radii and constant.
Source: `08-mixed.tex:306–325`. -/
theorem exists_mixedEventCoefficient_sum_uniform : ∃ A₀ ρ' K₀ : MixedRoomData → ℝ,
    (∀ D, 0 < A₀ D ∧ 0 < ρ' D ∧ 0 ≤ K₀ D) ∧ ∀ S : MixedSpec,
    ∀ x ∈ mixedCoefficientBox S S.profileRadius (S.stateRadius / 4) (S.parameterRadius / 4),
    ∀ a : ℝ, 0 ≤ a → a ≤ A₀ (mixedRoomData S) →
      Summable (fun p : MixedEventLabel S =>
        ‖mixedEventCoefficient S p.1.1 p.2 x‖ * a ^ additiveFastDegree p.1.1 *
          ρ' (mixedRoomData S) ^ p.2) ∧
      ∑' p : MixedEventLabel S,
        ‖mixedEventCoefficient S p.1.1 p.2 x‖ * a ^ additiveFastDegree p.1.1 *
          ρ' (mixedRoomData S) ^ p.2 ≤ K₀ (mixedRoomData S) * a := by
  let δData : MixedRoomData → ℝ := fun D => min D.profileRadius D.stateRadius / 2
  let good : MixedRoomData → Prop := fun D => 0 < δData D ∧ 0 < D.fieldBound
  let A₀fun : MixedRoomData → ℝ := fun D =>
    if good D then δData D / (32 * Real.exp 1 *
      (2 : ℝ) ^ (D.left.count + D.right.count + 1) *
      (2 : ℝ) ^ (D.left.count + D.right.count + 1)) else 1
  let ρfun : MixedRoomData → ℝ := A₀fun
  let Kfun : MixedRoomData → ℝ := fun D =>
    if good D then (32 / 31) * (D.fieldBound / A₀fun D) else 1
  have hfunctions : ∀ D, 0 < A₀fun D ∧ 0 < ρfun D ∧ 0 ≤ Kfun D := by
    intro D
    have hA : 0 < A₀fun D := by
      dsimp [A₀fun]
      split_ifs with hg
      · exact div_pos hg.1 (by positivity)
      · norm_num
    have hρ : 0 < ρfun D := by simpa [ρfun] using hA
    have hK : 0 ≤ Kfun D := by
      dsimp [Kfun]
      split_ifs with hg
      · exact mul_nonneg (by norm_num) (div_nonneg hg.2.le hA.le)
      · norm_num
    exact ⟨hA, hρ, hK⟩
  refine ⟨A₀fun, ρfun, Kfun, hfunctions, ?_⟩
  intro S
  let m := S.left.count + S.right.count
  let D := m + 1
  let δ := min S.profileRadius S.stateRadius / 2
  let A₀ : ℝ := δ / (32 * Real.exp 1 * (2 : ℝ) ^ D * (2 : ℝ) ^ D)
  let ρ' : ℝ := A₀
  let C : ℝ := S.field.bound / A₀
  let K₀ : ℝ := (32 / 31) * C
  have hmin : 0 < min S.profileRadius S.stateRadius :=
    lt_min S.profileRadius_positive S.stateRadius_positive
  have hδ : 0 < δ := by dsimp [δ]; exact div_pos hmin (by norm_num)
  have hGood : good (mixedRoomData S) := by
    dsimp [good, δData, mixedRoomData]
    exact ⟨hδ, S.field.bound_positive⟩
  have hA₀eval : A₀fun (mixedRoomData S) = A₀ := by
    dsimp [A₀fun]
    rw [if_pos hGood]
    simp [δData, mixedRoomData, A₀, δ, D, m]
  have hρ'eval : ρfun (mixedRoomData S) = ρ' := by
    simpa [ρfun, ρ'] using hA₀eval
  have hK₀eval : Kfun (mixedRoomData S) = K₀ := by
    dsimp [Kfun]
    rw [if_pos hGood]
    change (32 / 31) * (S.field.bound / A₀fun (mixedRoomData S)) = K₀
    rw [hA₀eval]
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  have hρ' : 0 < ρ' := by dsimp [ρ']; exact hA₀
  have hC : 0 ≤ C := by dsimp [C]; exact div_nonneg (le_of_lt S.field.bound_positive) hA₀.le
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  intro x hx a ha haA₀
  have haA₀local : a ≤ A₀ := by
    rw [← hA₀eval]
    exact haA₀
  let q : ℝ := 1 / (32 * (2 : ℝ) ^ D)
  let r₀ : ℝ := Real.exp 1 * (2 : ℝ) ^ D / δ
  have hr₀A₀ : r₀ * A₀ = q := by
    dsimp [r₀, A₀, q]
    field_simp [hδ.ne', (Real.exp_pos 1).ne', show (2 : ℝ) ^ D ≠ 0 by positivity]
  let f : MixedEventLabel S → ℝ := fun p =>
    ‖mixedEventCoefficient S p.1.1 p.2 x‖ * a ^ additiveFastDegree p.1.1 * ρ' ^ p.2
  have hf_nonneg : ∀ p, 0 ≤ f p := by
    intro p
    simp only [f]
    positivity
  have hterm : ∀ p : MixedEventLabel S,
      f p ≤ (C * a) * q ^ mixedEventDegree S p := by
    intro p
    let k := additiveFastDegree p.1.1
    let j := p.2
    let N := k + j
    have hk : 0 < k := additiveFastDegree_pos_of_mixedFast S p.1.1 p.1.2
    obtain ⟨s, hs⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
    have hN : mixedEventDegree S p = N := by rfl
    have hNpos : 0 < N := by dsimp [N, k, j]; omega
    have hNsplit : N - 1 = s + j := by dsimp [N, k, j]; omega
    have hweight : a ^ k * A₀ ^ j ≤ a * A₀ ^ (N - 1) := by
      rw [hs]
      calc
        a ^ (s + 1) * A₀ ^ j = (a ^ s * a) * A₀ ^ j := by rw [pow_succ]
        _ ≤ (A₀ ^ s * a) * A₀ ^ j := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha haA₀local s) ha)
            (pow_nonneg hA₀.le j)
        _ = a * (A₀ ^ s * A₀ ^ j) := by ring
        _ = a * A₀ ^ (s + j) := by rw [← pow_add]
        _ = a * A₀ ^ (N - 1) := by rw [← hNsplit]
    have hcoeff := mixedEventCoefficient_exp_bound S hx p.1.1 p.2
    have hcoeff' : ‖mixedEventCoefficient S p.1.1 p.2 x‖ ≤ S.field.bound * r₀ ^ N := by
      simpa [N, k, j, r₀, D, m, δ] using hcoeff
    have hfactor : r₀ ^ N * (a * A₀ ^ (N - 1)) =
        (a / A₀) * (r₀ * A₀) ^ N := by
      have hA₀pow : A₀ ^ N = A₀ ^ (N - 1) * A₀ := by
        calc
          A₀ ^ N = A₀ ^ ((N - 1) + 1) := by congr 1 <;> omega
          _ = A₀ ^ (N - 1) * A₀ := by rw [pow_succ]
      calc
        r₀ ^ N * (a * A₀ ^ (N - 1)) = (a / A₀) * (r₀ ^ N * A₀ ^ N) := by
          rw [hA₀pow]
          field_simp [hA₀.ne']
        _ = (a / A₀) * (r₀ * A₀) ^ N := by rw [mul_pow]
    calc
      f p = ‖mixedEventCoefficient S p.1.1 p.2 x‖ * a ^ k * A₀ ^ j := by
        simp [f, ρ', k, j]
      _ = ‖mixedEventCoefficient S p.1.1 p.2 x‖ * (a ^ k * A₀ ^ j) := by ring
      _ ≤ (S.field.bound * r₀ ^ N) * (a ^ k * A₀ ^ j) :=
        mul_le_mul_of_nonneg_right hcoeff' (mul_nonneg (pow_nonneg ha k) (pow_nonneg hA₀.le j))
      _ ≤ (S.field.bound * r₀ ^ N) * (a * A₀ ^ (N - 1)) :=
        mul_le_mul_of_nonneg_left hweight (mul_nonneg (le_of_lt S.field.bound_positive)
          (pow_nonneg (by positivity) N))
      _ = (C * a) * q ^ N := by
        calc
          (S.field.bound * r₀ ^ N) * (a * A₀ ^ (N - 1)) =
              (S.field.bound / A₀ * a) * (r₀ * A₀) ^ N := by
            calc
              (S.field.bound * r₀ ^ N) * (a * A₀ ^ (N - 1)) =
                  S.field.bound * (r₀ ^ N * (a * A₀ ^ (N - 1))) := by ring
              _ = S.field.bound * ((a / A₀) * (r₀ * A₀) ^ N) := by rw [hfactor]
              _ = (S.field.bound / A₀ * a) * (r₀ * A₀) ^ N := by
                field_simp [hA₀.ne']
          _ = (C * a) * q ^ N := by rw [hr₀A₀]
  let fibers : ℕ → Set (MixedEventLabel S) := fun N =>
    mixedEventDegree S ⁻¹' {N}
  have hfiber_summable : ∀ N, Summable (fun p : fibers N => f p.1) := by
    intro N
    letI : Fintype (fibers N) := by
      change Fintype (mixedEventDegree S ⁻¹' {N})
      exact mixedEventDegreePreimage_fintype S N
    exact (hasSum_fintype (fun p : fibers N => f p.1)).summable
  have hfiber_bound : ∀ N, ∑' p : fibers N, f p.1 ≤ C * a * (1 / 32) ^ N := by
    intro N
    letI : Fintype (fibers N) := by
      change Fintype (mixedEventDegree S ⁻¹' {N})
      exact mixedEventDegreePreimage_fintype S N
    rw [tsum_fintype]
    have hcardNat : Fintype.card (fibers N) ≤
        2 ^ (N * (S.left.count + S.right.count + 1)) := by
      calc
        Fintype.card (fibers N) = Fintype.card (mixedEventDegreeFiber S N) :=
          Fintype.card_congr (mixedEventDegreeFiber_preimage_equiv S N).symm
        _ ≤ 2 ^ (N * (S.left.count + S.right.count + 1)) :=
          mixedEventDegreeFiber_card_le S N
    have hcard : (Fintype.card (fibers N) : ℝ) ≤ (2 : ℝ) ^ (N * D) := by
      exact_mod_cast (by simpa [D, m] using hcardNat)
    have hscale : (2 : ℝ) ^ (N * D) * q ^ N = (1 / 32) ^ N := by
      calc
        (2 : ℝ) ^ (N * D) * q ^ N = ((2 : ℝ) ^ D) ^ N * q ^ N := by
          rw [Nat.mul_comm N D, pow_mul]
        _ = (1 / 32) ^ N := by
          rw [← mul_pow]
          congr 1
          dsimp [q]
          field_simp
    calc
      (∑ p : fibers N, f p.1) ≤
          ∑ _p : fibers N, (C * a) * q ^ N := by
            apply Finset.sum_le_sum
            intro p _
            have hmem := p.2
            change mixedEventDegree S p.1 ∈ ({N} : Set ℕ) at hmem
            have hp : mixedEventDegree S p.1 = N := by
              simpa only [Set.mem_singleton_iff] using hmem
            calc
              f p.1 ≤ (C * a) * q ^ mixedEventDegree S p.1 := hterm p.1
              _ = (C * a) * q ^ N := by rw [hp]
      _ = (Fintype.card (fibers N) : ℝ) * ((C * a) * q ^ N) := by simp
      _ ≤ (2 : ℝ) ^ (N * D) * ((C * a) * q ^ N) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C * a * (1 / 32) ^ N := by
        calc
          (2 : ℝ) ^ (N * D) * ((C * a) * q ^ N) =
              (C * a) * ((2 : ℝ) ^ (N * D) * q ^ N) := by ring
          _ = C * a * (1 / 32) ^ N := by rw [hscale]
  have hpart : ∀ p : MixedEventLabel S, ∃! N, p ∈ fibers N := by
    intro p
    refine ⟨mixedEventDegree S p, ?_, ?_⟩
    · simp [fibers]
    · intro N hN
      have hp : mixedEventDegree S p = N := by simpa [fibers] using hN
      exact hp.symm
  have hgeom : Summable (fun N : ℕ => C * a * (1 / 32) ^ N) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (C * a)
  have hsumN : Summable (fun N : ℕ => ∑' p : fibers N, f p.1) :=
    Summable.of_nonneg_of_le (fun N => tsum_nonneg (fun p => hf_nonneg p.1))
      hfiber_bound hgeom
  have htotal : Summable f :=
    (summable_partition hf_nonneg hpart).2 ⟨hfiber_summable, hsumN⟩
  have hgroup0 := htotal.hasSum.tsum_fiberwise (mixedEventDegree S)
  have hgroup : HasSum (fun N : ℕ => ∑' p : fibers N, f p.1) (∑' p, f p) := by
    simpa [fibers] using hgroup0
  have hgeomval : (∑' N : ℕ, (1 / 32 : ℝ) ^ N) = 32 / 31 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have htsum : ∑' p, f p ≤ K₀ * a := by
    calc
      ∑' p, f p = ∑' N : ℕ, ∑' p : fibers N, f p.1 := hgroup.tsum_eq.symm
      _ ≤ ∑' N : ℕ, C * a * (1 / 32) ^ N :=
        Summable.tsum_le_tsum hfiber_bound hsumN hgeom
      _ = (32 / 31) * C * a := by rw [tsum_mul_left, hgeomval]; ring
      _ = K₀ * a := by dsimp [K₀]
  exact ⟨by simpa [f, hρ'eval] using htotal,
    by simpa [f, hρ'eval, hK₀eval] using htsum⟩

end Hilbert16.MixedLayers
