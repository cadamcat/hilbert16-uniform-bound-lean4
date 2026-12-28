import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.DiscardedFreeJets
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.ResidualCurveJet
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.GraphVerticalWeightedJets
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.FirstFreeSlot
import Hilbert16.FlagContours.Slice
/-! # Derivatives of a scalar along a vertical curve of a free path

The free inputs of a vertical curve have large derivatives. The derivatives of a scalar in the free directions
are small in the earliest scale of the word, and the discarded directions contribute nothing. The derivatives of
the composite are therefore bounded. The good contour of a band stays above a fixed power of its scale.
Source: `02-flags.tex:581–634`; `04-calculus.tex:101–109,588–605,856–887`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.FlagContours
open scoped Topology BigOperators

variable {m d k : ℕ} {F : FlagSignature m k}

/-- The size of one word pays the path factors of its directions.
Source: `04-calculus.tex:101–109,588–605,856–887`. -/
theorem pathWord_le {j : Fin m} {r N : ℕ} (size : r ≤ N) (dirs : Fin r → ComplexDerivativeSlot (d + k))
    (K : Fin (d + k) → ℝ) (K0 : ∀ a, 0 ≤ K a) (logs : Fin k → ℝ) (logs0 : ∀ l, 0 ≤ logs l)
    (logOrder : ∀ l l', F.freeNode l ≤ F.freeNode l' → logs l' ≤ logs l)
    {B C M value : ℝ} (B1 : 1 ≤ B) (C0 : 0 ≤ C) (M0 : 0 ≤ M) (value0 : 0 ≤ value)
    (ordinary : ∀ a : Fin d, K (Fin.castAdd k a) ≤ B)
    (free : ∀ l : Fin k, j ≤ F.freeNode l → K (Fin.natAdd d l) ≤ B * Real.exp (C * logs l))
    (plain : OrdinaryDerivativeWord (List.ofFn dirs) → value ≤ M)
    (mixed : ∀ l, EarliestFreeDerivative (F := F) (List.ofFn dirs) l → j ≤ F.freeNode l →
      Real.exp ((N : ℝ) * C * logs l) * value ≤ M)
    (discarded : ∀ l, EarliestFreeDerivative (F := F) (List.ofFn dirs) l → F.freeNode l < j → value = 0) :
    (∏ i, K (dirs i).1) * value ≤ B ^ N * M := by
  let word := List.ofFn dirs
  have B0 : 0 ≤ B := zero_le_one.trans B1
  rcases Calculation.first_free_slot F word with only | ⟨l, first⟩
  · have each (i : Fin r) : K (dirs i).1 ≤ B := by
      have index := only (dirs i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      let coord : Fin d := ⟨(dirs i).1.val, index⟩
      have eq : Fin.castAdd k coord = (dirs i).1 := Fin.ext rfl
      simpa only [eq] using ordinary coord
    have prod : (∏ i, K (dirs i).1) ≤ B ^ N := by
      calc
        _ ≤ ∏ _i : Fin r, B := Finset.prod_le_prod₀ (fun i _ => K0 (dirs i).1) (fun i _ => each i)
        _ = B ^ r := by simp
        _ ≤ B ^ N := pow_le_pow_right₀ B1 size
    exact mul_le_mul prod (plain only) value0 (pow_nonneg B0 _)
  · rcases lt_or_ge (F.freeNode l) j with early | kept
    · rw [discarded l first early, mul_zero]
      positivity
    · let L := C * logs l
      have L0 : 0 ≤ L := mul_nonneg C0 (logs0 l)
      have each (i : Fin r) : K (dirs i).1 ≤ B * Real.exp L := by
        rcases h : dirs i with ⟨slot, imaginary⟩
        have inWord : (slot, imaginary) ∈ word := List.mem_ofFn.mpr ⟨i, h⟩
        refine Fin.addCases ?_ ?_ slot inWord
        · intro a _
          exact (ordinary a).trans (le_mul_of_one_le_right B0 (Real.one_le_exp L0))
        · intro a paid
          have order := first.2 a imaginary paid
          exact (free a (kept.trans order)).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (logOrder l a order) C0)) B0)
      have product : (∏ i, K (dirs i).1) ≤ B ^ N * Real.exp ((N : ℝ) * L) := by
        calc
          _ ≤ ∏ _i : Fin r, B * Real.exp L :=
            Finset.prod_le_prod₀ (fun i _ => K0 (dirs i).1) (fun i _ => each i)
          _ = (B * Real.exp L) ^ r := by simp
          _ ≤ (B * Real.exp L) ^ N := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le B1 (Real.one_le_exp L0)) size
          _ = _ := by rw [mul_pow, Real.exp_nat_mul]
      have angular := mixed l first kept
      have exponent : (N : ℝ) * L = (N : ℝ) * C * logs l := by dsimp only [L]; ring
      rw [← exponent] at angular
      calc
        _ ≤ (B ^ N * Real.exp ((N : ℝ) * L)) * value := mul_le_mul_of_nonneg_right product value0
        _ = B ^ N * (Real.exp ((N : ℝ) * L) * value) := mul_assoc _ _ _
        _ ≤ B ^ N * M := mul_le_mul_of_nonneg_left angular (pow_nonneg B0 _)

/-- The number of terms of the finite chain rules through one order. -/
def columnFactor (d N : ℕ) : ℝ :=
  1 + ∑ s ∈ Finset.range (N + 1), (Fintype.card (OrderedFinpartition s) : ℝ) *
    (max 1 (Fintype.card (ComplexDerivativeSlot d)) : ℝ) ^ s

theorem columnFactor_positive (d N : ℕ) : 0 < columnFactor d N := by
  have : (0 : ℝ) ≤ ∑ s ∈ Finset.range (N + 1), (Fintype.card (OrderedFinpartition s) : ℝ) *
      (max 1 (Fintype.card (ComplexDerivativeSlot d)) : ℝ) ^ s := Finset.sum_nonneg fun s _ => by positivity
  unfold columnFactor
  linarith

/-- The derivatives of a vertical curve of a free path: the ordinary coordinates have bounded derivatives and the
free inputs from one band on are bounded exponentially in their logarithms.
Source: `04-calculus.tex:588–605,856–869`. -/
structure ColumnCurve (F : FlagSignature m k) (N : ℕ) (B C : ℝ) (logs : Fin k → ℝ) (j : Fin m)
    (Y : ℝ → ComplexSpace (d + k)) (t : ℝ) : Prop where
  ordinary : ∀ s, 1 ≤ s → s ≤ N → ∀ a, ‖residualCurveJet s Y t (Fin.castAdd k a)‖ ≤ B
  free : ∀ s, 1 ≤ s → s ≤ N → ∀ l, j ≤ F.freeNode l →
    ‖residualCurveJet s Y t (Fin.natAdd d l)‖ ≤ B * Real.exp (C * logs l)

/-- Every derivative of a scalar along a vertical curve is bounded.
Source: `04-calculus.tex:101–109,588–605,856–887`. -/
theorem columnJet_le {N : ℕ} {B C M : ℝ} {logs : Fin k → ℝ} {j : Fin m} {Y : ℝ → ComplexSpace (d + k)} {t : ℝ}
    (curve : ColumnCurve F N B C logs j Y t) (logs0 : ∀ l, 0 ≤ logs l)
    (logOrder : ∀ l l', F.freeNode l ≤ F.freeNode l' → logs l' ≤ logs l)
    (B1 : 1 ≤ B) (C0 : 0 ≤ C) (M0 : 0 ≤ M) {U : Set ℝ} (openU : IsOpen U) (inside : t ∈ U)
    (smooth : ContDiffOn ℝ (⊤ : ℕ∞) Y U) {f : ComplexSpace (d + k) → ℂ} {V : Set (ComplexSpace (d + k))}
    (openV : IsOpen V) (place : Y t ∈ V) (outer : ContDiffOn ℝ (⊤ : ℕ∞) f V)
    (words : ∀ word : List (ComplexDerivativeSlot (d + k)), word.length ≤ N →
      (OrdinaryDerivativeWord word → ‖complexIndependentJet word f (Y t)‖ ≤ M) ∧
      ∀ l, EarliestFreeDerivative (F := F) word l →
        (j ≤ F.freeNode l → Real.exp ((N : ℝ) * C * logs l) * ‖complexIndependentJet word f (Y t)‖ ≤ M) ∧
          (F.freeNode l < j → complexIndependentJet word f (Y t) = 0))
    {s : ℕ} (low : s ≤ N) : ‖realJet s (f ∘ Y) t‖ ≤ columnFactor (d + k) N * (B ^ N * M) := by
  classical
  let loose (l : Fin k) : ℝ := ∑ a ∈ Finset.range (N + 1), ‖residualCurveJet a Y t (Fin.natAdd d l)‖
  have loose0 (l : Fin k) : 0 ≤ loose l := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have B0 : 0 ≤ B := zero_le_one.trans B1
  let K : Fin (d + k) → ℝ := Fin.addCases (fun _ => B)
    (fun l => if j ≤ F.freeNode l then B * Real.exp (C * logs l) else loose l)
  have Kord (a : Fin d) : K (Fin.castAdd k a) = B := by simp only [K, Fin.addCases_left]
  have Kfree (l : Fin k) : K (Fin.natAdd d l) = if j ≤ F.freeNode l then B * Real.exp (C * logs l) else loose l := by
    simp only [K, Fin.addCases_right]
  have K0 (a : Fin (d + k)) : 0 ≤ K a := by
    refine Fin.addCases (fun a => ?_) (fun l => ?_) a
    · rw [Kord]; exact B0
    · rw [Kfree]
      split_ifs
      · positivity
      · exact loose0 l
  let O := U ∩ Y ⁻¹' V
  have openO : IsOpen O := smooth.continuousOn.isOpen_inter_preimage openU openV
  have total := graphVerticalJetNorm_le_weighted (a := s) (M := B ^ N * M) openO openV (fun _ hz => hz.2) outer
    (smooth.mono inter_subset_left) (show t ∈ O from ⟨inside, place⟩) K K0 (by positivity) (fun r hr dirs => by
      have short : (List.ofFn dirs).length ≤ N := by simpa only [List.length_ofFn] using hr.trans low
      obtain ⟨plain, mixed⟩ := words (List.ofFn dirs) short
      refine pathWord_le (F := F) (j := j) (hr.trans low) dirs K K0 logs logs0 logOrder B1 C0 M0 (norm_nonneg _)
        (fun a => (Kord a).le) (fun l hl => by rw [Kfree, if_pos hl]) plain (fun l hl => (mixed l hl).1) fun l hl early => ?_
      rw [(mixed l hl).2 early, norm_zero])
    (fun r hr hr' a => by
      refine Fin.addCases (fun a => ?_) (fun l => ?_) a
      · rw [Kord]
        exact curve.ordinary r hr (hr'.trans low) a
      · rw [Kfree]
        split_ifs with h
        · exact curve.free r hr (hr'.trans low) l h
        · exact Finset.single_le_sum (f := fun a => ‖residualCurveJet a Y t (Fin.natAdd d l)‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hr'.trans low))))
  refine total.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have one := Finset.single_le_sum (f := fun s => (Fintype.card (OrderedFinpartition s) : ℝ) *
    (max 1 (Fintype.card (ComplexDerivativeSlot (d + k))) : ℝ) ^ s) (fun s _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le low))
  unfold columnFactor
  linarith

/-- A derivative of a vector curve is read in its coordinates. -/
theorem residualCurveJet_apply {q a : ℕ} {f : ℝ → ComplexSpace q} {t : ℝ} (smooth : ContDiffAt ℝ a f t) (i : Fin q) :
    residualCurveJet a f t i = realJet a (fun v => f v i) t := by
  let e : ComplexSpace q →L[ℝ] ℂ := ContinuousLinearMap.proj i
  simp only [realJet, residualCurveJet, ← iteratedDeriv_eq_iterate, iteratedDeriv_eq_iteratedFDeriv]
  change _ = iteratedFDeriv ℝ a (e ∘ f) t (fun _ => 1)
  rw [e.iteratedFDeriv_comp_left smooth le_rfl]
  rfl

/-- The good contour lies above half the reciprocal rate as soon as the join is small against the rate.
Source: `02-flags.tex:581–597`. -/
theorem goodHeight_lower {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m) {u : ℝ}
    (past : (G.room sign j).start < u) (small : G.error.value u ≤ 1 / 2) (join : 2 * G.epsilon j ≤ P.rate j u) :
    1 / (2 * P.rate j u) ≤ (G.room sign j).good u := by
  let g := (G.room sign j).good u
  let z := atHeight sign u g
  have rate : 0 < P.rate j u := G.rates_positive sign j u past
  have g0 : 0 < g := ((G.room sign j).collar_small u past).1
  have place : z ∈ (G.room sign j).domain := by
    have order := (G.room sign j).ordered u past
    have w := (G.room sign j).collar_positive u past
    have w' := (G.room sign j).side_positive u past
    refine ⟨by simpa only [z, atHeight_re] using past, ?_, ?_⟩ <;>
      simp only [z, atHeight_re, signedHeight_atHeight] <;> linarith
  have re : z.re = u := atHeight_re sign u g
  have im : |z.im| = g := by rw [abs_atHeight_im, abs_of_pos g0]
  let φ := lateralSign sign * ((G.determination sign j).logarithm j z).im
  obtain ⟨φ0, φ1⟩ := G.good_phase sign j u past
  have size : φ ≤ |((G.determination sign j).logarithm j z).im| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_lateralSign, one_mul]
  have cosine : Real.cos φ ≤ 1 / 2 := by
    have h : Real.cos φ = Real.cos ((G.determination sign j).logarithm j z).im := by
      dsimp only [φ]
      cases sign <;> simp [lateralSign]
    rw [h, G.good_equation sign j u past, div_le_iff₀ rate]
    linarith
  have large : 1 ≤ φ := by
    by_contra less
    push Not at less
    have three : φ < Real.pi / 3 := by linarith [Real.pi_gt_three]
    have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two φ0.le (by linarith [Real.pi_pos]) three
    rw [Real.cos_pi_div_three] at this
    linarith
  have turn := G.angular_imaginary sign j j z le_rfl place
  rw [re, im] at turn
  have product : |z.im * P.rate j u| = g * P.rate j u := by rw [abs_mul, im, abs_of_pos rate]
  have upper : |((G.determination sign j).logarithm j z).im| ≤ (3 / 2) * (g * P.rate j u) := by
    have h := (abs_sub_abs_le_abs_sub _ _).trans turn
    rw [product] at h
    have e : G.error.value u * g * P.rate j u ≤ 1 / 2 * (g * P.rate j u) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right small (mul_pos g0 rate).le
    linarith
  rw [div_le_iff₀ (by positivity)]
  have : 1 ≤ (3 / 2) * (g * P.rate j u) := large.trans (size.trans upper)
  change 1 ≤ g * (2 * P.rate j u)
  nlinarith

variable {n : ℕ} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- The points of a good collar have at least the height of a fixed power of the own scale.
Source: `02-flags.tex:581–619`; `04-calculus.tex:868–889`. -/
theorem exists_collarHeight (A : ControlledPacketTests F b R ι) :
    ∃ (c w : ℝ) (far : RateThreshold m), 0 < c ∧ c ≤ 1 ∧ 0 ≤ w ∧ CommonFar A far ∧
      ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).collar → far.Ready (A.test i).path z.re →
        c * Real.exp (-w * (A.test i).path.referenceLog j z.re) ≤ signedHeight sign z := by
  obtain ⟨U, small⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  obtain ⟨clock, commonClock, late⟩ := exists_commonFar_clock A U
  let speeds : RateThreshold m := ⟨(List.finRange m).map fun j => (.speed j, 2 * R.maximumJoinEpsilon j)⟩
  let K := A.commonBound
  have K0 : 0 < K := A.commonBound_positive
  let p := A.polylogBound + 1
  refine ⟨min 1 (3 / (8 * K)), p, ⟨clock.comparisons ++ speeds.comparisons⟩, lt_min one_pos (by positivity), min_le_left _ _,
    Nat.cast_nonneg _, fun e he => ?_, fun i sign j z hz ready => ?_⟩
  · rcases List.mem_append.mp he with h | h
    · exact commonClock e h
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
      exact Or.inr (Or.inl ⟨j, rfl⟩)
  let T := A.test i
  let G := T.geometry
  let u := z.re
  have past : (G.room sign j).start < u := hz.1.1
  have cut : T.workingAnchor - R.backstep < u := T.cut_lt_re_of_mem_room hz.1
  have rate : 0 < T.path.rate j u := G.rates_positive sign j u past
  have fgt : 1 < T.path.referenceLog j u := G.reference_positive sign j j u past
  let f := T.path.referenceLog j u
  have speed : 2 * R.maximumJoinEpsilon j ≤ T.path.rate j u :=
    ready (.speed j, 2 * R.maximumJoinEpsilon j) (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩))
  have good := goodHeight_lower G sign j past
    ((A.geometry_error_bound i u cut.le).trans (small u (late i u cut fun e he => ready e (List.mem_append_left _ he))))
    ((mul_le_mul_of_nonneg_left (T.join_epsilon_guard j) zero_le_two).trans speed)
  have width := ((G.room sign j).collar_small u past).2
  have near := (abs_lt.mp hz.2).1
  have logBound : 1 + Real.log f ≤ Real.exp f := by
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans fgt), Real.add_one_le_exp f]
  have logNonneg : 0 ≤ 1 + Real.log f := add_nonneg zero_le_one (Real.log_nonneg fgt.le)
  have bound : T.path.rate j u ≤ K * Real.exp ((p : ℝ) * f) := by
    calc
      _ ≤ G.constant * f * (1 + Real.log f) ^ G.polylogPower := (G.real_rate_bounds sign j j u past).2
      _ ≤ K * Real.exp f * (Real.exp f) ^ A.polylogBound := by
        have hf : 0 ≤ f := (zero_lt_one.trans fgt).le
        have f_le_exp : f ≤ Real.exp f := by linarith [Real.add_one_le_exp f]
        have base := mul_le_mul (A.geometry_bound i) f_le_exp hf K0.le
        have power := (pow_le_pow_left₀ logNonneg logBound G.polylogPower).trans
          (pow_le_pow_right₀ (Real.one_le_exp hf) (A.polylog_bound i))
        exact mul_le_mul base power (pow_nonneg logNonneg _) (by positivity)
      _ = K * Real.exp ((p : ℝ) * f) := by
        rw [Real.exp_nat_mul, show p = A.polylogBound + 1 from rfl, pow_succ]
        ring
  have reciprocal : 1 / (2 * (K * Real.exp ((p : ℝ) * f))) ≤ 1 / (2 * T.path.rate j u) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have form : 3 / (8 * K) * Real.exp (-(p : ℝ) * f) = 3 / 4 * (1 / (2 * (K * Real.exp ((p : ℝ) * f)))) := by
    rw [neg_mul, Real.exp_neg]
    field_simp
    ring
  calc
    _ ≤ 3 / (8 * K) * Real.exp (-(p : ℝ) * f) := mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_nonneg _)
    _ = 3 / 4 * (1 / (2 * (K * Real.exp ((p : ℝ) * f)))) := form
    _ ≤ 3 / 4 * (G.room sign j).good u := mul_le_mul_of_nonneg_left (reciprocal.trans good) (by norm_num)
    _ ≤ signedHeight sign z := by
      change -((G.room sign j).collarWidth u) < signedHeight sign z - (G.room sign j).good u at near
      linarith

#print axioms columnJet_le
#print axioms goodHeight_lower
#print axioms exists_collarHeight

end Hilbert16.CleanRoom
