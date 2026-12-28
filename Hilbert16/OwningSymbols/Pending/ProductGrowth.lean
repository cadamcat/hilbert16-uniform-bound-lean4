import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.GrowthLabels
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.FactorRequests
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.Retest.JetProduct
/-!
# Request-level growth of product tails

Source: 03-separation.tex:93–103; 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest
open Set Filter
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Threshold: the concatenation of the factors' thresholds with one from the
family's comparison expressions past which the band scales have real part at least one
(`one_le_belowSide_scale`). On the product domain a product jet is, by the local representation
(`hL`, `TailEvalOn.raw.locally_represented`), the sum over the fiber of the Leibniz sums of
factor jets at the fiber labels, which are labels of the factor requests of `L`; their
logarithmic sizes add, and the number of terms is at most `fiber card * 2 ^ (word length)`,
whose logarithm is at most `prodGrowthExtra`; off the domain the jets vanish. -/

private theorem norm_le_exp_logPlusNorm (z : ℂ) : ‖z‖ ≤ Real.exp (logPlusNorm z) := by
  have hpos : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  calc ‖z‖ ≤ max 1 ‖z‖ := le_max_right _ _
    _ = Real.exp (Real.log (max 1 ‖z‖)) := (Real.exp_log hpos).symm
    _ = Real.exp (logPlusNorm z) := rfl

private theorem logPlusNorm_zero : logPlusNorm (0 : ℂ) = 0 := by
  simp [logPlusNorm]

private theorem logPlusNorm_mul_le (a b : ℂ) :
    logPlusNorm (a * b) ≤ logPlusNorm a + logPlusNorm b := by
  have hsum : 0 ≤ logPlusNorm a + logPlusNorm b :=
    add_nonneg (logPlusNorm_nonneg a) (logPlusNorm_nonneg b)
  have hab : ‖a * b‖ ≤ Real.exp (logPlusNorm a + logPlusNorm b) := by
    rw [norm_mul, Real.exp_add]
    exact mul_le_mul (norm_le_exp_logPlusNorm a) (norm_le_exp_logPlusNorm b)
      (norm_nonneg _) (Real.exp_nonneg _)
  have hone : (1 : ℝ) ≤ Real.exp (logPlusNorm a + logPlusNorm b) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr hsum
  rw [logPlusNorm]
  have hmax : max 1 ‖a * b‖ ≤ Real.exp (logPlusNorm a + logPlusNorm b) :=
    max_le hone hab
  have hpos : (0 : ℝ) < max 1 ‖a * b‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact (Real.log_le_log hpos hmax).trans_eq (Real.log_exp _)

private theorem logPlusNorm_of_norm_le {z : ℂ} {N B : ℝ} (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hz : ‖z‖ ≤ N * Real.exp B) :
    logPlusNorm z ≤ Real.log (max (1 : ℝ) N) + B := by
  have hexp1 : (1 : ℝ) ≤ Real.exp B := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr hB
  have hNmax : (0 : ℝ) ≤ max 1 N := le_trans zero_le_one (le_max_left _ _)
  have hmax : max (1 : ℝ) ‖z‖ ≤ max 1 N * Real.exp B := by
    refine max_le ?_ ?_
    · calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ max 1 N * Real.exp B :=
          mul_le_mul (le_max_left _ _) hexp1 zero_le_one hNmax
    · exact hz.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
  have hpos : (0 : ℝ) < max (1 : ℝ) ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hden : (0 : ℝ) < max 1 N * Real.exp B :=
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (Real.exp_pos _)
  rw [logPlusNorm]
  calc Real.log (max 1 ‖z‖) ≤ Real.log (max 1 N * Real.exp B) := Real.log_le_log hpos hmax
    _ = Real.log (max 1 N) + B := by
      rw [Real.log_mul (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
        (Real.exp_ne_zero _), Real.log_exp]

private theorem norm_list_sum_le_count (L : List ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hL : ∀ z ∈ L, logPlusNorm z ≤ B) :
    ‖L.sum‖ ≤ (L.length : ℝ) * Real.exp B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : ‖a‖ ≤ Real.exp B :=
      (norm_le_exp_logPlusNorm a).trans (Real.exp_le_exp.mpr (hL a List.mem_cons_self))
    have ih' := ih (fun z hz => hL z (List.mem_cons_of_mem a hz))
    simp only [List.sum_cons, List.length_cons, Nat.cast_succ]
    calc ‖a + L.sum‖ ≤ ‖a‖ + ‖L.sum‖ := norm_add_le _ _
      _ ≤ Real.exp B + (L.length : ℝ) * Real.exp B := add_le_add ha ih'
      _ = ((L.length : ℝ) + 1) * Real.exp B := by ring

private theorem norm_multiset_listSum_le {ι : Type} (m : Multiset ι) (term : ι → List ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hterm : ∀ i ∈ m, ∀ z ∈ term i, logPlusNorm z ≤ B) :
    ‖(m.map (fun i => (term i).sum)).sum‖ ≤
      (m.map (fun i => ((term i).length : ℝ))).sum * Real.exp B := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha := norm_list_sum_le_count (term a) hB
      (fun z hz => hterm a (Multiset.mem_cons_self _ _) z hz)
    have ih' := ih (fun i hi => hterm i (Multiset.mem_cons_of_mem hi))
    simp only [Multiset.map_cons, Multiset.sum_cons]
    calc ‖(term a).sum + (s.map (fun i => (term i).sum)).sum‖ ≤
          ‖(term a).sum‖ + ‖(s.map (fun i => (term i).sum)).sum‖ := norm_add_le _ _
      _ ≤ ((term a).length : ℝ) * Real.exp B +
          (s.map (fun i => ((term i).length : ℝ))).sum * Real.exp B := add_le_add ha ih'
      _ = (((term a).length : ℝ) + (s.map (fun i => ((term i).length : ℝ))).sum) *
          Real.exp B := by ring

private theorem sum_lengths_const {ι : Type} (m : Multiset ι) (L : ι → List ℂ) (c : ℕ)
    (hL : ∀ i ∈ m, (L i).length = c) :
    (m.map (fun i => ((L i).length : ℝ))).sum = (Multiset.card m : ℝ) * (c : ℝ) := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha : (L a).length = c := hL a (Multiset.mem_cons_self _ _)
    have hs : ∀ i ∈ s, (L i).length = c := fun i hi => hL i (Multiset.mem_cons_of_mem hi)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one]
    rw [ih hs, ha]
    ring

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr h2

private theorem log_count_le (c len : ℕ) :
    Real.log (max (1 : ℝ) ((c * 2 ^ len : ℕ) : ℝ)) ≤ (c : ℝ) + (len : ℝ) := by
  by_cases hc : c = 0
  · simp only [hc, zero_mul, Nat.cast_zero, max_eq_left zero_le_one, Real.log_one, zero_add]
    exact Nat.cast_nonneg _
  · have hcpos : 0 < c := Nat.pos_of_ne_zero hc
    have hNpos : (0 : ℕ) < c * 2 ^ len := Nat.mul_pos hcpos (pow_pos (by decide : 0 < 2) _)
    have hN : (1 : ℝ) ≤ ((c * 2 ^ len : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hNpos
    have hcast : ((c * 2 ^ len : ℕ) : ℝ) = (c : ℝ) * (2 : ℝ) ^ len := by
      rw [Nat.cast_mul, Nat.cast_pow]
      rfl
    have hlog : Real.log ((c * 2 ^ len : ℕ) : ℝ) =
        Real.log (c : ℝ) + (len : ℝ) * Real.log 2 := by
      rw [hcast, Real.log_mul (Nat.cast_ne_zero.mpr hc)
        (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), Real.log_pow]
    rw [max_eq_right hN, hlog]
    have hlogc : Real.log (c : ℝ) ≤ (c : ℝ) := by
      have := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hcpos)
      linarith
    have hlen : (len : ℝ) * Real.log 2 ≤ (len : ℝ) := by
      have := mul_le_mul_of_nonneg_left log_two_le_one (Nat.cast_nonneg len)
      simpa using this
    linarith

private theorem length_add_one_le_extra (V₁ V₂ : PacketAtlas Tag F n b)
    (L : PacketRequest m n k b) {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ L.derivatives) :
    (word.length : ℝ) + 1 ≤ prodGrowthExtra V₁ V₂ L := by
  have hlen : word.length ≤ L.derivatives.sup List.length := Finset.le_sup hw
  have hlen' : (word.length : ℝ) ≤ ((L.derivatives.sup List.length : ℕ) : ℝ) := by
    exact_mod_cast hlen
  have hsum : 0 ≤ (tailGrowthLabels L).sum fun x => ((prodFiber V₁ V₂ x.1 x.2.1 x.2.2).card : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  unfold prodGrowthExtra
  linarith

private theorem card_add_length_le_extra (V₁ V₂ : PacketAtlas Tag F n b)
    (L : PacketRequest m n k b) {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (hμ : (sign, ⟨d, μ⟩) ∈ tailGrowthLabels L)
    {word : List (ComplexDerivativeSlot (n + k))} (hw : word ∈ L.derivatives) :
    ((prodFiber V₁ V₂ sign d μ).card : ℝ) + (word.length : ℝ) ≤
      prodGrowthExtra V₁ V₂ L := by
  have hproj := Finset.single_le_sum
    (f := fun x => ((prodFiber V₁ V₂ x.1 x.2.1 x.2.2).card : ℝ))
    (fun _ _ => Nat.cast_nonneg _) hμ
  have hcard : ((prodFiber V₁ V₂ sign d μ).card : ℝ) ≤
      (tailGrowthLabels L).sum fun x => ((prodFiber V₁ V₂ x.1 x.2.1 x.2.2).card : ℝ) := hproj
  have hlen : word.length ≤ L.derivatives.sup List.length := Finset.le_sup hw
  have hlen' : (word.length : ℝ) ≤ ((L.derivatives.sup List.length : ℕ) : ℝ) := by
    exact_mod_cast hlen
  unfold prodGrowthExtra
  calc ((prodFiber V₁ V₂ sign d μ).card : ℝ) + (word.length : ℝ)
      ≤ ((tailGrowthLabels L).sum fun x => ((prodFiber V₁ V₂ x.1 x.2.1 x.2.2).card : ℝ)) +
          ((L.derivatives.sup List.length : ℕ) : ℝ) := add_le_add hcard hlen'
    _ ≤ ((tailGrowthLabels L).sum fun x => ((prodFiber V₁ V₂ x.1 x.2.1 x.2.2).card : ℝ)) +
          ((L.derivatives.sup List.length : ℕ) : ℝ) + 1 :=
        le_add_of_nonneg_right zero_le_one

private theorem absorb_scale {A1 A2 extra X : ℝ} (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2)
    (hextra : 0 ≤ extra) (hX : 1 ≤ X) {B : ℝ}
    (hB : B ≤ A1 * X + A2 * X + extra) :
    B ≤ (A1 + A2 + extra) * X := by
  have hextraX : extra ≤ extra * X := by
    calc extra = extra * 1 := by ring
      _ ≤ extra * X := mul_le_mul_of_nonneg_left hX hextra
  linarith

private theorem angular_scale_re_positive {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j i : Fin m} {z : ℂ} (hji : j ≤ i)
    (hz : z ∈ (G.room sign j).domain) :
    0 < ((G.determination sign j).scale i z).re := by
  have href := G.reference_positive sign j i z.re hz.1
  have hpositive : 0 < P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact hpositive.trans_le (G.retained_buffer sign j i z hji hz)

private theorem exceptional_nonnegative (P : FreePath F) (i : Fin m) : 0 ≤ P.exceptional i := by
  cases h : P.uncappedAnchor i with
  | none =>
    simp only [FreePath.exceptional, h]
    norm_num
  | some x =>
    simp only [FreePath.exceptional, h]
    exact Real.log_nonneg (by
      have hx := P.uncapped_positive i x h
      linarith)

private theorem entering_exceptional_nonnegative (P : FreePath F) (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · exact exceptional_nonnegative P _
  · exact le_rfl

/-- Below its side and past `log scale_j ≥ 720 c + 1` with `constant ≤ c`, a band's
current scale has real part at least one. -/
private theorem one_le_belowSide_scale {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (G.room sign j).belowSide) {c : ℝ}
    (hc : G.constant ≤ c) (hf : 720 * c + 1 ≤ P.referenceLog j z.re) :
    1 ≤ ((G.determination sign j).scale j z).re := by
  have hdom : z ∈ (G.room sign j).domain := hz.1
  have hbuf := G.inward_buffer sign j z hdom hz.2
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·),
      ((G.determination sign j).scale i z).re :=
    Finset.sum_nonneg fun i hi =>
      (angular_scale_re_positive G (le_of_lt (Finset.mem_filter.mp hi).2) hdom).le
  have hW : 0 ≤ G.sideWeight * ∑ i ∈ Finset.univ.filter (j < ·),
      ((G.determination sign j).scale i z).re := mul_nonneg G.sideWeight_positive.le hsum
  set f := P.referenceLog j z.re with hfdef
  have hf1 : 1 < f := G.reference_positive sign j j z.re hdom.1
  have hf0 : 0 < f := lt_trans zero_lt_one hf1
  have hc0 := G.constant_positive
  have hcpos : 0 < c := lt_of_lt_of_le hc0 hc
  have hrpow : Real.rpow f (G.sidePower + 1) ≤ f ^ 5 := by
    have h5 : Real.rpow f (5 : ℝ) = f ^ 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num]
      exact Real.rpow_natCast f 5
    rw [← h5]
    exact Real.rpow_le_rpow_of_exponent_le hf1.le (by linarith [G.sidePower_upper])
  have hrpow_pos : 0 < Real.rpow f (G.sidePower + 1) := Real.rpow_pos_of_pos hf0 _
  have hmain : P.scale j z.re / (G.constant * Real.rpow f (G.sidePower + 1)) ≤
      ((G.determination sign j).scale j z).re := by linarith
  have hexp : f ^ 6 / 720 ≤ Real.exp f := by
    have := Real.pow_div_factorial_le_exp (x := f) hf0.le 6
    simpa [Nat.factorial] using this
  have hbig : G.constant * f ^ 5 ≤ Real.exp f := by
    have h1 : G.constant * f ^ 5 ≤ c * f ^ 5 :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    have h2 : c * f ^ 5 ≤ f ^ 6 / 720 := by
      have hf5 : 0 ≤ f ^ 5 := by positivity
      have : 720 * c ≤ f := by linarith
      calc c * f ^ 5 = (720 * c) * f ^ 5 / 720 := by ring
        _ ≤ f * f ^ 5 / 720 := by
          refine div_le_div_of_nonneg_right ?_ (by norm_num)
          exact mul_le_mul_of_nonneg_right this hf5
        _ = f ^ 6 / 720 := by ring
    linarith
  have hden : 0 < G.constant * Real.rpow f (G.sidePower + 1) := mul_pos hc0 hrpow_pos
  have hscale : P.scale j z.re = Real.exp f := rfl
  calc (1 : ℝ) ≤ P.scale j z.re / (G.constant * Real.rpow f (G.sidePower + 1)) := by
        rw [le_div_iff₀ hden, one_mul, hscale]
        exact (mul_le_mul_of_nonneg_left hrpow hc0.le).trans hbig
    _ ≤ _ := hmain

private theorem smooth_listSum {d : ℕ} {ι : Type} (L : List ι) (f : ι → ComplexSpace d → ℂ)
    (U : Set (ComplexSpace d)) (hf : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (L.map (fun i => f i x)).sum) U := by
  induction L with
  | nil => simpa using (contDiffOn_const (c := (0 : ℂ)))
  | cons i L ih =>
    have ht := ih (fun j hj => hf j (List.mem_cons_of_mem i hj))
    simpa using (hf i List.mem_cons_self).add ht

private theorem fderiv_listSum_apply {d : ℕ} {ι : Type} (L : List ι)
    (f : ι → ComplexSpace d → ℂ) {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U) {x : ComplexSpace d} (hx : x ∈ U)
    (v : ComplexSpace d) :
    fderiv ℝ (fun y => (L.map (fun i => f i y)).sum) x v =
      (L.map (fun i => fderiv ℝ (f i) x v)).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have ht : ∀ j ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (f j) U :=
      fun j hj => hf j (List.mem_cons_of_mem i hj)
    have hdi := ((hf i List.mem_cons_self).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)
    have hdt := ((smooth_listSum L f U ht).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)
    change fderiv ℝ (fun y => f i y + (L.map (fun j => f j y)).sum) x v = _
    rw [fderiv_fun_add hdi hdt, add_apply, ih ht]
    rfl

private theorem derivativePartitions_sublist {α : Type} (word : List α)
    {p : List α × List α} (hp : p ∈ derivativePartitions word) :
    p.1.Sublist word ∧ p.2.Sublist word := by
  induction word generalizing p with
  | nil =>
    have hp' : p = ([], []) := by simpa [derivativePartitions] using hp
    subst p
    exact ⟨List.Sublist.refl [], List.Sublist.refl []⟩
  | cons a word ih =>
    simp only [derivativePartitions, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact ⟨(ih hq).1.cons_cons a, (ih hq).2.cons a⟩
    · exact ⟨(ih hq).1.cons a, (ih hq).2.cons_cons a⟩

private theorem complexIndependentJet_zero {d : ℕ} (word : List (ComplexDerivativeSlot d))
    (x : ComplexSpace d) :
    complexIndependentJet word (fun _ : ComplexSpace d => (0 : ℂ)) x = 0 := by
  induction word generalizing x with
  | nil => rfl
  | cons slot word ih =>
    have hfun : complexIndependentJet word (fun _ : ComplexSpace d => (0 : ℂ)) = fun _ => 0 := by
      funext y
      exact ih y
    simp [complexIndependentJet, hfun, fderiv_const]

private theorem independentJet_add {d : ℕ} {f g : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (word : List (ComplexDerivativeSlot d))
    {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => f y + g y) x =
      complexIndependentJet word f x + complexIndependentJet word g x := by
  induction word generalizing x with
  | nil => rfl
  | cons slot word ih =>
    have he : complexIndependentJet word (fun y => f y + g y) =ᶠ[𝓝 x]
        (fun y => complexIndependentJet word f y + complexIndependentJet word g y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    have hdf := ((independentJet_smooth hU hf word).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    have hdg := ((independentJet_smooth hU hg word).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (complexIndependentJet word (fun y => f y + g y)) x _ = _
    rw [he.fderiv_eq, fderiv_fun_add hdf hdg, add_apply]
    rfl

private theorem independentJet_mul {d : ℕ} {f g : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (word : List (ComplexDerivativeSlot d))
    {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => f y * g y) x =
      ((derivativePartitions word).map
        (fun p => complexIndependentJet p.1 f x * complexIndependentJet p.2 g x)).sum := by
  induction word generalizing x with
  | nil => simp [complexIndependentJet, derivativePartitions]
  | cons slot word ih =>
    have hlocal : complexIndependentJet word (fun y => f y * g y) =ᶠ[𝓝 x]
        (fun y => ((derivativePartitions word).map
          (fun p => complexIndependentJet p.1 f y * complexIndependentJet p.2 g y)).sum) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    have hsmooth (p : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d)) :
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y => complexIndependentJet p.1 f y * complexIndependentJet p.2 g y) U :=
      (independentJet_smooth hU hf p.1).mul (independentJet_smooth hU hg p.2)
    change fderiv ℝ (complexIndependentJet word (fun y => f y * g y)) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = _
    rw [hlocal.fderiv_eq]
    rw [fderiv_listSum_apply (derivativePartitions word) _ hU (fun p _ => hsmooth p) hx]
    simp only [derivativePartitions, List.map_append, List.sum_append, List.map_map]
    rw [← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    have hdf := ((independentJet_smooth hU hf p.1).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    have hdg := ((independentJet_smooth hU hg p.2).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    rw [fderiv_fun_mul hdf hdg]
    simp only [Function.comp_def, complexIndependentJet, add_apply, smul_apply, smul_eq_mul]
    ring

private theorem smooth_multiset_sum {d : ℕ} {ι : Type} (m : Multiset ι)
    (f : ι → ComplexSpace d → ℂ) (U : Set (ComplexSpace d))
    (hf : ∀ i ∈ m, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (m.map (fun i => f i y)).sum) U := by
  induction m using Multiset.induction with
  | empty => simpa using (contDiffOn_const (c := (0 : ℂ)))
  | cons a s ih =>
    have hs := ih (fun i hi => hf i (Multiset.mem_cons_of_mem hi))
    have hfun : (fun y => ((a ::ₘ s).map (fun i => f i y)).sum) =
        fun y => f a y + (s.map (fun i => f i y)).sum := by
      funext y
      simp [Multiset.map_cons, Multiset.sum_cons]
    rw [hfun]
    exact (hf a (Multiset.mem_cons_self _ _)).add hs

private theorem complexIndependentJet_multiset_sum {d : ℕ} {ι : Type} (m : Multiset ι)
    (f : ι → ComplexSpace d → ℂ) {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ∀ i ∈ m, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => (m.map (fun i => f i y)).sum) x =
      (m.map (fun i => complexIndependentJet word (f i) x)).sum := by
  induction m using Multiset.induction with
  | empty =>
    simp [complexIndependentJet_zero]
  | cons a s ih =>
    have hsmooth := smooth_multiset_sum s f U (fun i hi => hf i (Multiset.mem_cons_of_mem hi))
    have hfun : (fun y => ((a ::ₘ s).map (fun i => f i y)).sum) =
        fun y => f a y + (s.map (fun i => f i y)).sum := by
      funext y
      simp [Multiset.map_cons, Multiset.sum_cons]
    rw [hfun, independentJet_add hU (hf a (Multiset.mem_cons_self _ _)) hsmooth word hx,
      ih (fun i hi => hf i (Multiset.mem_cons_of_mem hi))]
    simp [Multiset.map_cons, Multiset.sum_cons]

private theorem complexIndependentJet_finset_sum {d : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → ComplexSpace d → ℂ) {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, complexIndependentJet word (f i) x := by
  have hf' : ∀ i ∈ s.val, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U := fun i hi => hf i (by simpa using hi)
  exact complexIndependentJet_multiset_sum s.val f hU hf' word hx

private theorem liftedEvaluation_jet_cast {d : ℕ} {g g' : LiftedFunction Tag d} (h : g = g')
    {D : Set ℂ} {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g D input) :
    (h ▸ E).jet = E.jet := by
  cases h
  rfl

private theorem liftedEvaluation_lift_cast {d : ℕ} {g g' : LiftedFunction Tag d} (h : g = g')
    {D : Set ℂ} {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g D input) :
    (h ▸ E).lift = E.lift := by
  cases h
  rfl

private theorem normalPrefix_reachable {p : Fin m} {π : Space p.val}
    {V : PacketAtlas Tag F n b} (hN : NormalAtlas p π V) (sign : Bool) :
    reachableRawPrefix V.tree sign (Nat.le_of_lt_succ p.castSucc.isLt) π := by
  intro i
  have hd : p.val ≤ m := Nat.le_of_lt_succ p.castSucc.isLt
  let j : Fin m := ⟨i.val, lt_trans i.isLt p.isLt⟩
  let pref : Space i.val := fun l => π ⟨l.val, lt_trans l.isLt i.isLt⟩
  have hon : OnPrefixPath p π ⟨j.castSucc, pref⟩ := by
    intro l hl
    show pref l = π ⟨l.val, hl⟩
    congr 1
  have hmem := hN.2 sign j i.isLt pref hon
  have hidx : j = ⟨i.val, lt_of_lt_of_le i.isLt hd⟩ := Fin.ext rfl
  have hpt : π i = π ⟨j.val, i.isLt⟩ := congrArg π (Fin.ext rfl)
  rw [hpt]
  simpa [hidx, pref] using hmem

private theorem rootPair_mem_prodFiber {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b} (hN₁ : NormalAtlas p π V₁)
    (hN₂ : NormalAtlas p π' V₂) (sign : Bool) :
    (π, π') ∈ prodFiber V₁ V₂ sign p.castSucc (π + π') := by
  rw [prodFiber, rawProductFiberFinset]
  refine (finite_rawPrefixProductFiber _ _ sign _ _).mem_toFinset.mpr ?_
  exact ⟨normalPrefix_reachable hN₁ sign, normalPrefix_reachable hN₂ sign, rfl⟩

open Classical in
private theorem factorLabel_mem (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    (L : PacketRequest m n k b) (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val)
    (hμ : (sign, ⟨d, μ⟩) ∈ L.labels) (q : Space d.val × Space d.val)
    (hq : q ∈ prodFiber V₁ V₂ sign d μ) :
    (sign, (⟨d, if left then q.1 else q.2⟩ : PacketLabel m)) ∈
      (factorRequest V₁ V₂ left L).labels := by
  refine Finset.mem_biUnion.mpr ⟨(sign, ⟨d, μ⟩), hμ, ?_⟩
  exact Finset.mem_image.mpr ⟨q, hq, rfl⟩

/-- Each product fiber uses the parent label's own region. A child
read on the preceding fringe requests both factors there.
Source: 03-separation.tex:91–147 and 04-calculus.tex:245–313. -/
private theorem factorDemand (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    (L : PacketRequest m n k b) {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (sign : Bool) (j : Fin m) (μ : Space j.val) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).belowSide)
    (hd : T.MainDemandAt L sign ⟨j.castSucc, μ⟩ z)
    (q : Space j.val × Space j.val) (hq : q ∈ prodFiber V₁ V₂ sign j.castSucc μ) :
    T.MainDemandAt (factorRequest V₁ V₂ left L) sign
      ⟨j.castSucc, if left then q.1 else q.2⟩ z := by
  classical
  rcases hd with ⟨_, _, _, hl, _⟩ | ⟨v, hv, hb, hs, he, ho, hr⟩
  · exact Or.inl ⟨j, _, rfl, factorLabel_mem V₁ V₂ left L sign j.castSucc μ hl q hq, hz⟩
  · rcases v with ⟨sg, lab, bg, owner, region⟩
    dsimp only at hs he hb
    subst sg lab bg
    let out : PacketDomainUse m := ⟨sign, ⟨j.castSucc, if left then q.1 else q.2⟩, none, owner, region⟩
    refine Or.inr ⟨out, ?_, rfl, rfl, rfl, ho, hr⟩
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hv, ?_⟩)
    exact List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩

private theorem abs_mul_add (K S E : ℝ) (hS : 0 ≤ S) (hE : 0 ≤ E) :
    K * S + K * E ≤ |K| * S + |K| * E :=
  add_le_add (mul_le_mul_of_nonneg_right (le_abs_self K) hS)
    (mul_le_mul_of_nonneg_right (le_abs_self K) hE)

private theorem log_pow_two_le_length (len : ℕ) :
    Real.log (max (1 : ℝ) ((2 ^ len : ℕ) : ℝ)) ≤ (len : ℝ) := by
  have hpow : (1 : ℕ) ≤ 2 ^ len := Nat.one_le_pow len 2 (by decide)
  have hN : (1 : ℝ) ≤ ((2 ^ len : ℕ) : ℝ) := by exact_mod_cast hpow
  rw [max_eq_right hN, Nat.cast_pow]
  calc Real.log ((2 : ℝ) ^ len) = (len : ℝ) * Real.log 2 := Real.log_pow _ _
    _ ≤ (len : ℝ) * 1 := mul_le_mul_of_nonneg_left log_two_le_one (Nat.cast_nonneg _)
    _ = (len : ℝ) := by ring

/-- At the product root the jet is the Leibniz expansion of the two factor jets. -/
private theorem root_jet_eq
    {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b}
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {Ev : PacketEvaluation C T}
    {S₁ S₂ S : PacketRequest m n k b}
    (L₁ : TailEvalOn S₁ V₁ Ev) (L₂ : TailEvalOn S₂ V₂ Ev)
    (Lp : TailEvalOn S (productAtlas hN₁ hN₂) Ev)
    (hL : ProductEvalSpec hN₁ hN₂ L₁ L₂ Lp)
    (sign : Bool) (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ Lp.domain sign ⟨p.castSucc, π + π'⟩) :
    (Lp.raw sign ⟨p.castSucc, π + π'⟩).jet word z =
      ((derivativePartitions word).map fun s =>
        (L₁.raw sign ⟨p.castSucc, π⟩).jet s.1 z *
          (L₂.raw sign ⟨p.castSucc, π'⟩).jet s.2 z).sum := by
  let F := V₁.raw sign ⟨p.castSucc, π⟩
  let G := V₂.raw sign ⟨p.castSucc, π'⟩
  have hraw : (productAtlas hN₁ hN₂).raw sign ⟨p.castSucc, π + π'⟩ = liftedMul F G :=
    (productAtlas_spec hN₁ hN₂).2.1 sign
  let E0 := Lp.raw sign ⟨p.castSucc, π + π'⟩
  let E1 : LiftedEvaluation (liftedMul F G) (Lp.domain sign ⟨p.castSucc, π + π'⟩) T.input :=
    hraw ▸ E0
  have hjet : E1.jet = E0.jet := liftedEvaluation_jet_cast hraw E0
  have hlift : E1.lift = E0.lift := liftedEvaluation_lift_cast hraw E0
  obtain ⟨Wc, r, _hW, hWz, htag, hlocal⟩ := E1.locally_represented z hz
  have hx : T.input z ∈ (liftedMul F G).domain r := (hlocal z ⟨hWz, hz⟩).1
  have hopen : IsOpen ((liftedMul F G).domain r) := (liftedMul F G).domain_open r
  have hsmoothF : ContDiffOn ℝ (⊤ : ℕ∞) (F.value r.repF) ((liftedMul F G).domain r) :=
    (F.smooth r.repF).mono Set.inter_subset_left
  have hsmoothG : ContDiffOn ℝ (⊤ : ℕ∞) (G.value r.repG) ((liftedMul F G).domain r) :=
    (G.smooth r.repG).mono Set.inter_subset_right
  have hmul := independentJet_mul hopen hsmoothF hsmoothG word hx
  have hrise : r.lift = E1.lift := htag
  have htagF : F.tag r.repF = (L₁.raw sign ⟨p.castSucc, π⟩).lift := by
    calc F.tag r.repF = r.lift := r.coherentF
      _ = E1.lift := hrise
      _ = E0.lift := hlift
      _ = Ev.lift sign p := Lp.lift sign p (π + π')
      _ = (L₁.raw sign ⟨p.castSucc, π⟩).lift := (L₁.lift sign p π).symm
  have htagG : G.tag r.repG = (L₂.raw sign ⟨p.castSucc, π'⟩).lift := by
    calc G.tag r.repG = r.lift := r.coherentG
      _ = E1.lift := hrise
      _ = E0.lift := hlift
      _ = Ev.lift sign p := Lp.lift sign p (π + π')
      _ = (L₂.raw sign ⟨p.castSucc, π'⟩).lift := (L₂.lift sign p π').symm
  have hfac := hL.1 sign z hz
  let rF : RepresentativeAt F (L₁.raw sign ⟨p.castSucc, π⟩).lift (T.input z) :=
    ⟨r.repF, hx.1, htagF⟩
  let rG : RepresentativeAt G (L₂.raw sign ⟨p.castSucc, π'⟩).lift (T.input z) :=
    ⟨r.repG, hx.2, htagG⟩
  have h1 (s : List (ComplexDerivativeSlot (n + k))) :
      complexIndependentJet s (F.value r.repF) (T.input z) =
        (L₁.raw sign ⟨p.castSucc, π⟩).jet s z :=
    (evaluation_jet_at_representative (L₁.raw sign ⟨p.castSucc, π⟩) hfac.1 rF s).symm
  have h2 (s : List (ComplexDerivativeSlot (n + k))) :
      complexIndependentJet s (G.value r.repG) (T.input z) =
        (L₂.raw sign ⟨p.castSucc, π'⟩).jet s z :=
    (evaluation_jet_at_representative (L₂.raw sign ⟨p.castSucc, π'⟩) hfac.2 rG s).symm
  rw [← hjet]
  rw [(hlocal z ⟨hWz, hz⟩).2 word]
  have hident : (liftedMul F G).value r = fun y => F.value r.repF y * G.value r.repG y := rfl
  rw [hident, hmul]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro s _
  rw [h1 s.1, h2 s.2]

/-- Off the product root the jet is the sum, over the raw fiber, of the Leibniz
expansions of the factor jets. -/
private theorem fiber_jet_eq
    {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b}
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {Ev : PacketEvaluation C T}
    {S₁ S₂ S : PacketRequest m n k b}
    (L₁ : TailEvalOn S₁ V₁ Ev) (L₂ : TailEvalOn S₂ V₂ Ev)
    (Lp : TailEvalOn S (productAtlas hN₁ hN₂) Ev)
    (hL : ProductEvalSpec hN₁ hN₂ L₁ L₂ Lp)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hne : (⟨j.castSucc, α⟩ : PacketLabel m) ≠ ⟨p.castSucc, π + π'⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ Lp.domain sign ⟨j.castSucc, α⟩) :
    (Lp.raw sign ⟨j.castSucc, α⟩).jet word z =
      ∑ q : RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign j.castSucc α,
        ((derivativePartitions word).map fun s =>
          (L₁.raw sign ⟨j.castSucc, q.val.1⟩).jet s.1 z *
            (L₂.raw sign ⟨j.castSucc, q.val.2⟩).jet s.2 z).sum := by
  let A := V₁.coefficientFamily
  let B := V₂.coefficientFamily
  let ι := RawProductIndex A B sign j.castSucc α
  have hraw : (productAtlas hN₁ hN₂).raw sign ⟨j.castSucc, α⟩ =
      liftedRawProduct A B sign j.castSucc α :=
    (productAtlas_spec hN₁ hN₂).2.2 sign j.castSucc α hne
  let E0 := Lp.raw sign ⟨j.castSucc, α⟩
  let E1 : LiftedEvaluation (liftedRawProduct A B sign j.castSucc α)
      (Lp.domain sign ⟨j.castSucc, α⟩) T.input := hraw ▸ E0
  have hjet : E1.jet = E0.jet := liftedEvaluation_jet_cast hraw E0
  have hlift : E1.lift = E0.lift := liftedEvaluation_lift_cast hraw E0
  obtain ⟨Wc, r, _hW, hWz, htag, hlocal⟩ := E1.locally_represented z hz
  have hx : T.input z ∈ (liftedRawProduct A B sign j.castSucc α).domain r :=
    (hlocal z ⟨hWz, hz⟩).1
  have hopen : IsOpen ((liftedRawProduct A B sign j.castSucc α).domain r) :=
    (liftedRawProduct A B sign j.castSucc α).domain_open r
  have hrise : r.lift = E1.lift := htag
  let f : ι → ComplexSpace (n + k) → ℂ := fun p y =>
    (A.raw sign ⟨j.castSucc, p.val.1⟩).value (r.left p) y *
      (B.raw sign ⟨j.castSucc, p.val.2⟩).value (r.right p) y
  have hsmooth : ∀ p : ι, ContDiffOn ℝ (⊤ : ℕ∞) (f p)
      ((liftedRawProduct A B sign j.castSucc α).domain r) := by
    intro p
    exact (((A.raw sign ⟨j.castSucc, p.val.1⟩).smooth (r.left p)).mono
      (fun x hxmem => ((r.mem_domain x).mp hxmem p).1)).mul
      (((B.raw sign ⟨j.castSucc, p.val.2⟩).smooth (r.right p)).mono
        (fun x hxmem => ((r.mem_domain x).mp hxmem p).2))
  have hsumjet := complexIndependentJet_finset_sum (Finset.univ : Finset ι) f hopen
    (fun p _ => hsmooth p) word hx
  have hmul (p : ι) : complexIndependentJet word (f p) (T.input z) =
      ((derivativePartitions word).map fun s =>
        complexIndependentJet s.1 ((A.raw sign ⟨j.castSucc, p.val.1⟩).value (r.left p))
          (T.input z) *
        complexIndependentJet s.2 ((B.raw sign ⟨j.castSucc, p.val.2⟩).value (r.right p))
          (T.input z)).sum :=
    independentJet_mul hopen
      (((A.raw sign ⟨j.castSucc, p.val.1⟩).smooth (r.left p)).mono
        (fun x hxmem => ((r.mem_domain x).mp hxmem p).1))
      (((B.raw sign ⟨j.castSucc, p.val.2⟩).smooth (r.right p)).mono
        (fun x hxmem => ((r.mem_domain x).mp hxmem p).2))
      word hx
  have h1 (p : ι) (s : List (ComplexDerivativeSlot (n + k))) :
      complexIndependentJet s ((A.raw sign ⟨j.castSucc, p.val.1⟩).value (r.left p))
        (T.input z) = (L₁.raw sign ⟨j.castSucc, p.val.1⟩).jet s z := by
    have hfac := (hL.2.1 sign j.castSucc α hne z hz) p.val p.property
    have htag1 : (A.raw sign ⟨j.castSucc, p.val.1⟩).tag (r.left p) =
        (L₁.raw sign ⟨j.castSucc, p.val.1⟩).lift := by
      calc (A.raw sign ⟨j.castSucc, p.val.1⟩).tag (r.left p) = r.lift := r.left_lift p
        _ = E1.lift := hrise
        _ = E0.lift := hlift
        _ = Ev.lift sign j := Lp.lift sign j α
        _ = (L₁.raw sign ⟨j.castSucc, p.val.1⟩).lift := (L₁.lift sign j p.val.1).symm
    exact (evaluation_jet_at_representative (L₁.raw sign ⟨j.castSucc, p.val.1⟩) hfac.1
      ⟨r.left p, ((r.mem_domain (T.input z)).mp hx p).1, htag1⟩ s).symm
  have h2 (p : ι) (s : List (ComplexDerivativeSlot (n + k))) :
      complexIndependentJet s ((B.raw sign ⟨j.castSucc, p.val.2⟩).value (r.right p))
        (T.input z) = (L₂.raw sign ⟨j.castSucc, p.val.2⟩).jet s z := by
    have hfac := (hL.2.1 sign j.castSucc α hne z hz) p.val p.property
    have htag2 : (B.raw sign ⟨j.castSucc, p.val.2⟩).tag (r.right p) =
        (L₂.raw sign ⟨j.castSucc, p.val.2⟩).lift := by
      calc (B.raw sign ⟨j.castSucc, p.val.2⟩).tag (r.right p) = r.lift := r.right_lift p
        _ = E1.lift := hrise
        _ = E0.lift := hlift
        _ = Ev.lift sign j := Lp.lift sign j α
        _ = (L₂.raw sign ⟨j.castSucc, p.val.2⟩).lift := (L₂.lift sign j p.val.2).symm
    exact (evaluation_jet_at_representative (L₂.raw sign ⟨j.castSucc, p.val.2⟩) hfac.2
      ⟨r.right p, ((r.mem_domain (T.input z)).mp hx p).2, htag2⟩ s).symm
  rw [← hjet]
  rw [(hlocal z ⟨hWz, hz⟩).2 word]
  have hident : (liftedRawProduct A B sign j.castSucc α).value r =
      fun y => ∑ p : ι, f p y := rfl
  rw [hident]
  have hsumjet' : complexIndependentJet word (fun y => ∑ p : ι, f p y) (T.input z) =
      ∑ p : ι, complexIndependentJet word (f p) (T.input z) := by
    simpa using hsumjet
  rw [hsumjet']
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [hmul p]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro s _
  rw [h1 p s.1, h2 p s.2]

private theorem root_jet_log_le
    {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b}
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {Ev : PacketEvaluation C T}
    {S₁ S₂ S : PacketRequest m n k b}
    (L₁ : TailEvalOn S₁ V₁ Ev) (L₂ : TailEvalOn S₂ V₂ Ev)
    (Lp : TailEvalOn S (productAtlas hN₁ hN₂) Ev)
    (hL : ProductEvalSpec hN₁ hN₂ L₁ L₂ Lp)
    (sign : Bool) (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ Lp.domain sign ⟨p.castSucc, π + π'⟩)
    {B1 B2 : ℝ} (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (h1 : ∀ s ∈ derivativePartitions word,
      logPlusNorm ((L₁.raw sign ⟨p.castSucc, π⟩).jet s.1 z) ≤ B1)
    (h2 : ∀ s ∈ derivativePartitions word,
      logPlusNorm ((L₂.raw sign ⟨p.castSucc, π'⟩).jet s.2 z) ≤ B2) :
    logPlusNorm ((Lp.raw sign ⟨p.castSucc, π + π'⟩).jet word z) ≤
      (word.length : ℝ) + B1 + B2 := by
  rw [root_jet_eq hN₁ hN₂ L₁ L₂ Lp hL sign word hz]
  let terms : List ℂ := (derivativePartitions word).map fun s =>
    (L₁.raw sign ⟨p.castSucc, π⟩).jet s.1 z * (L₂.raw sign ⟨p.castSucc, π'⟩).jet s.2 z
  have hB : 0 ≤ B1 + B2 := add_nonneg hB1 hB2
  have hterms : ∀ w ∈ terms, logPlusNorm w ≤ B1 + B2 := by
    intro w hw
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
    exact (logPlusNorm_mul_le _ _).trans (add_le_add (h1 s hs) (h2 s hs))
  have hnorm := norm_list_sum_le_count terms hB hterms
  have hlog := logPlusNorm_of_norm_le hB (Nat.cast_nonneg _) hnorm
  have hcount : Real.log (max (1 : ℝ) (terms.length : ℝ)) ≤ (word.length : ℝ) := by
    have hlen : terms.length = 2 ^ word.length := by
      simp only [terms, List.length_map, length_derivativePartitions]
    rw [hlen]
    exact log_pow_two_le_length word.length
  refine (hlog.trans (add_le_add_left hcount (B1 + B2))).trans ?_
  apply le_of_eq
  ring

private theorem fiber_jet_log_le
    {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b}
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {Ev : PacketEvaluation C T}
    {S₁ S₂ S : PacketRequest m n k b}
    (L₁ : TailEvalOn S₁ V₁ Ev) (L₂ : TailEvalOn S₂ V₂ Ev)
    (Lp : TailEvalOn S (productAtlas hN₁ hN₂) Ev)
    (hL : ProductEvalSpec hN₁ hN₂ L₁ L₂ Lp)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hne : (⟨j.castSucc, α⟩ : PacketLabel m) ≠ ⟨p.castSucc, π + π'⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ Lp.domain sign ⟨j.castSucc, α⟩)
    {B1 B2 : ℝ} (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (h1 : ∀ q : RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign j.castSucc α,
      ∀ s ∈ derivativePartitions word,
        logPlusNorm ((L₁.raw sign ⟨j.castSucc, q.val.1⟩).jet s.1 z) ≤ B1)
    (h2 : ∀ q : RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign j.castSucc α,
      ∀ s ∈ derivativePartitions word,
        logPlusNorm ((L₂.raw sign ⟨j.castSucc, q.val.2⟩).jet s.2 z) ≤ B2) :
    logPlusNorm ((Lp.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      ((prodFiber V₁ V₂ sign j.castSucc α).card : ℝ) + (word.length : ℝ) + B1 + B2 := by
  rw [fiber_jet_eq hN₁ hN₂ L₁ L₂ Lp hL sign j α hne word hz]
  let ι := RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign j.castSucc α
  let fiber := prodFiber V₁ V₂ sign j.castSucc α
  let term : ι → List ℂ := fun q =>
    (derivativePartitions word).map fun s =>
      (L₁.raw sign ⟨j.castSucc, q.val.1⟩).jet s.1 z *
        (L₂.raw sign ⟨j.castSucc, q.val.2⟩).jet s.2 z
  let m : Multiset ι := (Finset.univ : Finset ι).val
  have hB : 0 ≤ B1 + B2 := add_nonneg hB1 hB2
  have hterm : ∀ i ∈ m, ∀ w ∈ term i, logPlusNorm w ≤ B1 + B2 := by
    intro i _ w hw
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
    exact (logPlusNorm_mul_le _ _).trans (add_le_add (h1 i s hs) (h2 i s hs))
  have hlen : ∀ i ∈ m, (term i).length = 2 ^ word.length := by
    intro i _
    simp only [term, List.length_map, length_derivativePartitions]
  have hnorm0 := norm_multiset_listSum_le m term hB hterm
  have hsumlen := sum_lengths_const m term (2 ^ word.length) hlen
  have hcard : Multiset.card m = fiber.card := by
    unfold m
    rw [Finset.card_val, Finset.card_univ]
    exact Fintype.card_coe fiber
  have hjeteq : (∑ q : ι, (term q).sum) = (m.map (fun i => (term i).sum)).sum := by
    unfold m
    rfl
  rw [hjeteq]
  have hnorm : ‖(m.map (fun i => (term i).sum)).sum‖ ≤
      ((fiber.card * 2 ^ word.length : ℕ) : ℝ) * Real.exp (B1 + B2) := by
    rw [hsumlen, hcard] at hnorm0
    have hmul : (fiber.card : ℝ) * ((2 ^ word.length : ℕ) : ℝ) =
        ((fiber.card * 2 ^ word.length : ℕ) : ℝ) := (Nat.cast_mul _ _).symm
    rw [hmul] at hnorm0
    exact hnorm0
  have hlog := logPlusNorm_of_norm_le hB (Nat.cast_nonneg _) hnorm
  refine (hlog.trans (add_le_add_left (log_count_le fiber.card word.length) (B1 + B2))).trans ?_
  apply le_of_eq
  simp only [fiber]
  ring

/-- The logarithm of a product jet is at most the factor bounds plus `prodGrowthExtra`. -/
private theorem product_jet_log_le
    {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b}
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {Ev : PacketEvaluation C T}
    {S₁ S₂ S : PacketRequest m n k b}
    (L₁ : TailEvalOn S₁ V₁ Ev) (L₂ : TailEvalOn S₂ V₂ Ev)
    (Lp : TailEvalOn S (productAtlas hN₁ hN₂) Ev)
    (hL : ProductEvalSpec hN₁ hN₂ L₁ L₂ Lp)
    (Lreq : PacketRequest m n k b)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : (sign, ⟨j.castSucc, α⟩) ∈ tailGrowthLabels Lreq)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ Lreq.derivatives)
    {z : ℂ} (hz : z ∈ Lp.domain sign ⟨j.castSucc, α⟩)
    {B1 B2 : ℝ} (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (hroot1 : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, π + π'⟩ →
      ∀ s ∈ derivativePartitions word,
        logPlusNorm ((L₁.raw sign ⟨p.castSucc, π⟩).jet s.1 z) ≤ B1 ∧
        logPlusNorm ((L₂.raw sign ⟨p.castSucc, π'⟩).jet s.2 z) ≤ B2)
    (hfiber1 : (⟨j.castSucc, α⟩ : PacketLabel m) ≠ ⟨p.castSucc, π + π'⟩ →
      ∀ q : RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign j.castSucc α,
        ∀ s ∈ derivativePartitions word,
          logPlusNorm ((L₁.raw sign ⟨j.castSucc, q.val.1⟩).jet s.1 z) ≤ B1 ∧
          logPlusNorm ((L₂.raw sign ⟨j.castSucc, q.val.2⟩).jet s.2 z) ≤ B2) :
    logPlusNorm ((Lp.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      prodGrowthExtra V₁ V₂ Lreq + B1 + B2 := by
  by_cases hroot : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, π + π'⟩
  · obtain ⟨hfst, hsnd⟩ := Sigma.ext_iff.mp hroot
    have hj : p = j := (Fin.castSucc_inj.mp hfst).symm
    subst hj
    have hαeq : α = π + π' := eq_of_heq hsnd
    subst hαeq
    have hb := hroot1 rfl
    have hlog := root_jet_log_le hN₁ hN₂ L₁ L₂ Lp hL sign word hz hB1 hB2
      (fun s hs => (hb s hs).1) (fun s hs => (hb s hs).2)
    have hlen := length_add_one_le_extra V₁ V₂ Lreq hw
    linarith
  · have hb := hfiber1 hroot
    have hlog := fiber_jet_log_le hN₁ hN₂ L₁ L₂ Lp hL sign j α hroot word hz hB1 hB2
      (fun q s hs => (hb q s hs).1) (fun q s hs => (hb q s hs).2)
    have hcard := card_add_length_le_extra V₁ V₂ Lreq hα hw
    linarith

/-- Request-level growth of a product tail from the growth of its factors.
Source: 03-separation.tex:93–103; 04-calculus.tex:245–313. -/
theorem productGrowth {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
    (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)
    (R L : PacketRequest m n k b) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (L₁ : ∀ a, TailEvalOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas (E a))
    (L₂ : ∀ a, TailEvalOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas (E a))
    (Lp : ∀ a, TailEvalOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) (E a))
    (hL : ∀ a, ProductEvalSpec hN₁ hN₂ (L₁ a) (L₂ a) (Lp a)) (K₁ K₂ : ℝ)
    (h₁ : TailLabelGrowth (factorRequest T₁.atlas T₂.atlas true L)
      (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas A L₁ K₁)
    (h₂ : TailLabelGrowth (factorRequest T₁.atlas T₂.atlas false L)
      (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas A L₂ K₂) :
    TailLabelGrowth L (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) A Lp
      (|K₁| + |K₂| + prodGrowthExtra T₁.atlas T₂.atlas L) := by
  obtain ⟨H₁, hH₁, h₁b, h₁f⟩ := h₁
  obtain ⟨H₂, hH₂, h₂b, h₂f⟩ := h₂
  let scaleOne : RateThreshold m :=
    ⟨(List.finRange m).map fun j => (RateExpression.logarithm j, 720 * A.commonBound + 1)⟩
  let H : RateThreshold m :=
    ⟨(H₁.comparisons ++ H₂.comparisons) ++ scaleOne.comparisons⟩
  have hprov : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact hH₁ e he
      · exact hH₂ e he
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
      obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons j
      exact ⟨t, ht, hte.symm⟩
  have r₁ {P : FreePath F} {u : ℝ} (hR : H.Ready P u) : H₁.Ready P u :=
    fun e he => hR e (List.mem_append_left scaleOne.comparisons
      (List.mem_append_left H₂.comparisons he))
  have r₂ {P : FreePath F} {u : ℝ} (hR : H.Ready P u) : H₂.Ready P u :=
    fun e he => hR e (List.mem_append_left scaleOne.comparisons
      (List.mem_append_right H₁.comparisons he))
  have rS {P : FreePath F} {u : ℝ} (hR : H.Ready P u) : scaleOne.Ready P u :=
    fun e he => hR e (List.mem_append_right (H₁.comparisons ++ H₂.comparisons) he)
  have hextra0 : 0 ≤ prodGrowthExtra T₁.atlas T₂.atlas L := by
    unfold prodGrowthExtra
    exact add_nonneg (add_nonneg
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one
  refine ⟨H, hprov, ?_, ?_⟩
  · intro a sign j α word hw z hp
    have hz : z ∈ ((A.test a).geometry.room sign j).belowSide :=
      (A.test a).ownerRegion_onTail_subset (Lp a).room sign j .band hp.1.1
    have hready : H.Ready (A.test a).path z.re := hp.1.2.2
    have hd : ((A.test a).onTail _ (Lp a).room).MainDemandAt L sign ⟨j.castSucc, α⟩ z := hp.2
    have hα := mem_tailGrowthLabels hd.requestedMainLabel
    let S : ℝ := (((A.test a).geometry.determination sign j).scale j z).re
    let Exc : ℝ := (A.test a).path.enteringExceptional j
    have hExc : 0 ≤ Exc := entering_exceptional_nonnegative (A.test a).path j
    have hS : 1 ≤ S := by
      have he : (RateExpression.logarithm j, 720 * A.commonBound + 1) ∈ scaleOne.comparisons :=
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
      have hcmp : 720 * A.commonBound + 1 ≤ (A.test a).path.referenceLog j z.re := by
        simpa [RateExpression.eval] using rS hready _ he
      simpa [S] using one_le_belowSide_scale (A.test a).geometry hz (A.geometry_bound a) hcmp
    have hS0 : 0 ≤ S := le_trans zero_le_one hS
    let B1 : ℝ := |K₁| * S + |K₁| * Exc
    let B2 : ℝ := |K₂| * S + |K₂| * Exc
    have hB1 : 0 ≤ B1 :=
      add_nonneg (mul_nonneg (abs_nonneg _) hS0) (mul_nonneg (abs_nonneg _) hExc)
    have hB2 : 0 ≤ B2 :=
      add_nonneg (mul_nonneg (abs_nonneg _) hS0) (mul_nonneg (abs_nonneg _) hExc)
    have hparts1 (s : List (ComplexDerivativeSlot (n + k)) × List (ComplexDerivativeSlot (n + k)))
        (hs : s ∈ derivativePartitions word) :
        s.1 ∈ (factorRequest T₁.atlas T₂.atlas true L).derivatives :=
      L.derivatives_sublist word hw s.1 (derivativePartitions_sublist word hs).1
    have hparts2 (s : List (ComplexDerivativeSlot (n + k)) × List (ComplexDerivativeSlot (n + k)))
        (hs : s ∈ derivativePartitions word) :
        s.2 ∈ (factorRequest T₁.atlas T₂.atlas false L).derivatives :=
      L.derivatives_sublist word hw s.2 (derivativePartitions_sublist word hs).2
    have hroot1 (hroot : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, π + π'⟩)
        (s : List (ComplexDerivativeSlot (n + k)) × List (ComplexDerivativeSlot (n + k)))
        (hs : s ∈ derivativePartitions word) :
        logPlusNorm (((L₁ a).raw sign ⟨p.castSucc, π⟩).jet s.1 z) ≤ B1 ∧
          logPlusNorm (((L₂ a).raw sign ⟨p.castSucc, π'⟩).jet s.2 z) ≤ B2 := by
      obtain ⟨hfst, hsnd⟩ := Sigma.ext_iff.mp hroot
      have hj : p = j := (Fin.castSucc_inj.mp hfst).symm
      subst hj
      have hαeq : α = π + π' := eq_of_heq hsnd
      subst hαeq
      have hpair := rootPair_mem_prodFiber hN₁ hN₂ sign
      have hlab1 := factorDemand T₁.atlas T₂.atlas true L
        ((A.test a).onTail _ (Lp a).room) sign p (π + π') hp.1.1 hd
        (π, π') hpair
      have hlab2 := factorDemand T₁.atlas T₂.atlas false L
        ((A.test a).onTail _ (Lp a).room) sign p (π + π') hp.1.1 hd
        (π, π') hpair
      refine ⟨?_, ?_⟩
      · exact ((h₁b a sign p π s.1 (hparts1 s hs) z
          ⟨⟨hp.1.1, hp.1.2.1, r₁ hready⟩, hlab1⟩).trans
          (abs_mul_add K₁ S Exc hS0 hExc))
      · exact ((h₂b a sign p π' s.2 (hparts2 s hs) z
          ⟨⟨hp.1.1, hp.1.2.1, r₂ hready⟩, hlab2⟩).trans
          (abs_mul_add K₂ S Exc hS0 hExc))
    have hfiber1 (hne : (⟨j.castSucc, α⟩ : PacketLabel m) ≠ ⟨p.castSucc, π + π'⟩)
        (q : RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
          sign j.castSucc α)
        (s : List (ComplexDerivativeSlot (n + k)) × List (ComplexDerivativeSlot (n + k)))
        (hs : s ∈ derivativePartitions word) :
        logPlusNorm (((L₁ a).raw sign ⟨j.castSucc, q.val.1⟩).jet s.1 z) ≤ B1 ∧
          logPlusNorm (((L₂ a).raw sign ⟨j.castSucc, q.val.2⟩).jet s.2 z) ≤ B2 := by
      have hlab1 := factorDemand T₁.atlas T₂.atlas true L
        ((A.test a).onTail _ (Lp a).room) sign j α hp.1.1 hd q.val q.property
      have hlab2 := factorDemand T₁.atlas T₂.atlas false L
        ((A.test a).onTail _ (Lp a).room) sign j α hp.1.1 hd q.val q.property
      refine ⟨?_, ?_⟩
      · exact ((h₁b a sign j q.val.1 s.1 (hparts1 s hs) z
          ⟨⟨hp.1.1, hp.1.2.1, r₁ hready⟩, hlab1⟩).trans
          (abs_mul_add K₁ S Exc hS0 hExc))
      · exact ((h₂b a sign j q.val.2 s.2 (hparts2 s hs) z
          ⟨⟨hp.1.1, hp.1.2.1, r₂ hready⟩, hlab2⟩).trans
          (abs_mul_add K₂ S Exc hS0 hExc))
    by_cases hzdom : z ∈ (Lp a).domain sign ⟨j.castSucc, α⟩
    · have hlog := product_jet_log_le hN₁ hN₂ (L₁ a) (L₂ a) (Lp a) (hL a) L sign j α hα
        word hw hzdom hB1 hB2 hroot1 hfiber1
      have hbound : logPlusNorm (((Lp a).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
          |K₁| * (S + Exc) + |K₂| * (S + Exc) + prodGrowthExtra T₁.atlas T₂.atlas L := by
        have hB1e : B1 = |K₁| * (S + Exc) := by ring
        have hB2e : B2 = |K₂| * (S + Exc) := by ring
        linarith
      have hX : 1 ≤ S + Exc := by linarith
      calc logPlusNorm (((Lp a).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
            (|K₁| + |K₂| + prodGrowthExtra T₁.atlas T₂.atlas L) * (S + Exc) :=
          absorb_scale (abs_nonneg K₁) (abs_nonneg K₂) hextra0 hX hbound
        _ = (|K₁| + |K₂| + prodGrowthExtra T₁.atlas T₂.atlas L) * S +
            (|K₁| + |K₂| + prodGrowthExtra T₁.atlas T₂.atlas L) * Exc := by ring
    · have hzero := (hL a).2.2 sign ⟨j.castSucc, α⟩ word z hzdom
      rw [hzero, logPlusNorm_zero]
      have hK : 0 ≤ |K₁| + |K₂| + prodGrowthExtra T₁.atlas T₂.atlas L :=
        add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hextra0
      exact add_nonneg (mul_nonneg hK hS0) (mul_nonneg hK hExc)
  · intro a sign j α word hw z hp hd
    have hz : z ∈ ((A.test a).geometry.room sign j).fringe :=
      (A.test a).ownerRegion_onTail_subset (Lp a).room sign j .fringe hp.1
    have hready : H.Ready (A.test a).path z.re := hp.2.2
    have hα := mem_tailGrowthLabels hd.requestedMainLabel
    let S : ℝ := (((A.test a).geometry.determination sign j).scale j z).re
    have hzbelow : z ∈ ((A.test a).geometry.room sign j).belowSide :=
      BandRoom.fringe_subset_belowSide _ hz
    have hS : 1 ≤ S := by
      have he : (RateExpression.logarithm j, 720 * A.commonBound + 1) ∈ scaleOne.comparisons :=
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
      have hcmp : 720 * A.commonBound + 1 ≤ (A.test a).path.referenceLog j z.re := by
        simpa [RateExpression.eval] using rS hready _ he
      simpa [S] using
        one_le_belowSide_scale (A.test a).geometry hzbelow (A.geometry_bound a) hcmp
    have hS0 : 0 ≤ S := le_trans zero_le_one hS
    let B1 : ℝ := |K₁| * S
    let B2 : ℝ := |K₂| * S
    have hB1 : 0 ≤ B1 := mul_nonneg (abs_nonneg _) hS0
    have hB2 : 0 ≤ B2 := mul_nonneg (abs_nonneg _) hS0
    have hparts1 (s : List (ComplexDerivativeSlot (n + k)) × List (ComplexDerivativeSlot (n + k)))
        (hs : s ∈ derivativePartitions word) :
        s.1 ∈ (factorRequest T₁.atlas T₂.atlas true L).derivatives :=
      L.derivatives_sublist word hw s.1 (derivativePartitions_sublist word hs).1
    have hparts2 (s : List (ComplexDerivativeSlot (n + k)) × List (ComplexDerivativeSlot (n + k)))
        (hs : s ∈ derivativePartitions word) :
        s.2 ∈ (factorRequest T₁.atlas T₂.atlas false L).derivatives :=
      L.derivatives_sublist word hw s.2 (derivativePartitions_sublist word hs).2
    have hroot1 (hroot : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, π + π'⟩)
        (s : List (ComplexDerivativeSlot (n + k)) × List (ComplexDerivativeSlot (n + k)))
        (hs : s ∈ derivativePartitions word) :
        logPlusNorm (((L₁ a).raw sign ⟨p.castSucc, π⟩).jet s.1 z) ≤ B1 ∧
          logPlusNorm (((L₂ a).raw sign ⟨p.castSucc, π'⟩).jet s.2 z) ≤ B2 := by
      obtain ⟨hfst, hsnd⟩ := Sigma.ext_iff.mp hroot
      have hj : p = j := (Fin.castSucc_inj.mp hfst).symm
      subst hj
      have hαeq : α = π + π' := eq_of_heq hsnd
      subst hαeq
      have hpair := rootPair_mem_prodFiber hN₁ hN₂ sign
      have hlab1 := factorDemand T₁.atlas T₂.atlas true L (A.test a) sign p (π + π') hzbelow hd
        (π, π') hpair
      have hlab2 := factorDemand T₁.atlas T₂.atlas false L (A.test a) sign p (π + π') hzbelow hd
        (π, π') hpair
      refine ⟨?_, ?_⟩
      · exact ((h₁f a sign p π s.1 (hparts1 s hs) z
          ⟨hp.1, hp.2.1, r₁ hready⟩ hlab1).trans
          (mul_le_mul_of_nonneg_right (le_abs_self K₁) hS0))
      · exact ((h₂f a sign p π' s.2 (hparts2 s hs) z
          ⟨hp.1, hp.2.1, r₂ hready⟩ hlab2).trans
          (mul_le_mul_of_nonneg_right (le_abs_self K₂) hS0))
    have hfiber1 (hne : (⟨j.castSucc, α⟩ : PacketLabel m) ≠ ⟨p.castSucc, π + π'⟩)
        (q : RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
          sign j.castSucc α)
        (s : List (ComplexDerivativeSlot (n + k)) × List (ComplexDerivativeSlot (n + k)))
        (hs : s ∈ derivativePartitions word) :
        logPlusNorm (((L₁ a).raw sign ⟨j.castSucc, q.val.1⟩).jet s.1 z) ≤ B1 ∧
          logPlusNorm (((L₂ a).raw sign ⟨j.castSucc, q.val.2⟩).jet s.2 z) ≤ B2 := by
      have hlab1 := factorDemand T₁.atlas T₂.atlas true L (A.test a) sign j α hzbelow hd q.val q.property
      have hlab2 := factorDemand T₁.atlas T₂.atlas false L (A.test a) sign j α hzbelow hd q.val q.property
      refine ⟨?_, ?_⟩
      · exact ((h₁f a sign j q.val.1 s.1 (hparts1 s hs) z
          ⟨hp.1, hp.2.1, r₁ hready⟩ hlab1).trans
          (mul_le_mul_of_nonneg_right (le_abs_self K₁) hS0))
      · exact ((h₂f a sign j q.val.2 s.2 (hparts2 s hs) z
          ⟨hp.1, hp.2.1, r₂ hready⟩ hlab2).trans
          (mul_le_mul_of_nonneg_right (le_abs_self K₂) hS0))
    by_cases hzdom : z ∈ (Lp a).domain sign ⟨j.castSucc, α⟩
    · have hlog := product_jet_log_le hN₁ hN₂ (L₁ a) (L₂ a) (Lp a) (hL a) L sign j α hα
        word hw hzdom hB1 hB2 hroot1 hfiber1
      have hbound : logPlusNorm (((Lp a).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
          |K₁| * S + |K₂| * S + prodGrowthExtra T₁.atlas T₂.atlas L := by
        linarith
      exact absorb_scale (abs_nonneg K₁) (abs_nonneg K₂) hextra0 hS hbound
    · have hzero := (hL a).2.2 sign ⟨j.castSucc, α⟩ word z hzdom
      rw [hzero, logPlusNorm_zero]
      exact mul_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hextra0) hS0

end Hilbert16.OwningSymbols
