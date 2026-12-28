import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.WideBranchJets
import Hilbert16.ImplicitRoots.Frames
/-! # The real branch in the free logarithms

In the logarithms of the free scales the derivatives of a function with far jets are bounded in the ordinary
directions, and those with a free direction are smaller than every power of the earliest free scale.
Source: `04-calculus.tex:46–77,540–605,675–687`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint
open Hilbert16.ImplicitRoots Hilbert16.EliminationNumerics CoreSquare
open scoped Topology ContDiff

variable {m n k q : ℕ} {F : FlagSignature m k}

/-- The real input with given ordinary coordinates and free logarithms. -/
def logInput (n k : ℕ) (z : Space (n + k)) : Space (n + k) :=
  Fin.append (fun j => z (Fin.castAdd k j)) (fun l => Real.exp (z (Fin.natAdd n l)))

theorem logInput_append (x : Space n) (y : Space k) :
    logInput n k (Fin.append x y) = Fin.append x (fun l => Real.exp (y l)) := by
  unfold logInput
  simp only [Fin.append_left, Fin.append_right]

private def coordinateMap (n k : ℕ) (s : Fin (n + k)) : ℝ → ℝ :=
  Fin.addCases (motive := fun _ => ℝ → ℝ) (fun _ => id) (fun _ => Real.exp) s

private theorem coordinateMap_smooth (n k : ℕ) (s : Fin (n + k)) : ContDiff ℝ ∞ (coordinateMap n k s) := by
  refine Fin.addCases (fun j => ?_) (fun l => ?_) s
  · simp only [coordinateMap, Fin.addCases_left]
    exact contDiff_id
  · simp only [coordinateMap, Fin.addCases_right]
    exact Real.contDiff_exp

private theorem logInput_apply (z : Space (n + k)) (s : Fin (n + k)) :
    logInput n k z s = coordinateMap n k s (z s) := by
  refine Fin.addCases (fun j => ?_) (fun l => ?_) s
  · simp only [logInput, coordinateMap, Fin.append_left, Fin.addCases_left, id]
  · simp only [logInput, coordinateMap, Fin.append_right, Fin.addCases_right]

theorem logInput_smooth (n k : ℕ) : ContDiff ℝ ∞ (logInput n k) := by
  refine contDiff_pi.mpr fun s => ?_
  have h : (fun z : Space (n + k) => logInput n k z s) = coordinateMap n k s ∘ fun z => z s :=
    funext fun z => logInput_apply z s
  rw [h]
  exact (coordinateMap_smooth n k s).comp (contDiff_apply ℝ ℝ s)

/-- The size of a direction in the free logarithms. -/
def logSize (n k : ℕ) (z : Space (n + k)) (s : Fin (n + k)) : ℝ :=
  Fin.addCases (motive := fun _ => ℝ) (fun _ => 1) (fun l => Real.exp (z (Fin.natAdd n l))) s

private theorem coordinateJet_le (n k : ℕ) (z : Space (n + k)) (s : Fin (n + k)) {r : ℕ} (one : 1 ≤ r) :
    |iteratedDeriv r (coordinateMap n k s) (z s)| ≤ logSize n k z s := by
  refine Fin.addCases (fun j => ?_) (fun l => ?_) s
  · simp only [coordinateMap, logSize, Fin.addCases_left]
    obtain ⟨r, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
    rw [iteratedDeriv_succ', show deriv (id : ℝ → ℝ) = fun _ => 1 from funext fun x => deriv_id x, iteratedDeriv_const]
    split <;> simp
  · simp only [coordinateMap, logSize, Fin.addCases_right]
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, abs_of_pos (Real.exp_pos _)]

/-- The derivatives of the input map have one direction. -/
private theorem logInput_jet (z : Space (n + k)) {r : ℕ} (one : 1 ≤ r) (w : Fin r → Fin (n + k)) :
    ∃ c : ℝ, |c| ≤ logSize n k z (w ⟨0, one⟩) ∧ ((∃ i, w i ≠ w ⟨0, one⟩) → c = 0) ∧
      iteratedFDeriv ℝ r (logInput n k) z (fun i => (realFrame (n + k)).vec (w i)) =
        c • (realFrame (n + k)).vec (w ⟨0, one⟩) := by
  classical
  let s₀ := w ⟨0, one⟩
  have component (s : Fin (n + k)) :
      iteratedFDeriv ℝ r (logInput n k) z (fun i => (realFrame (n + k)).vec (w i)) s =
        (∏ i, (Pi.single (w i) (1 : ℝ) : Space (n + k)) s) * iteratedDeriv r (coordinateMap n k s) (z s) := by
    have left := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + k) => ℝ) s).iteratedFDeriv_comp_left
      ((logInput_smooth n k).contDiffAt (x := z)) (i := r) (by exact_mod_cast le_top)
    have value := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin r => Space (n + k)) ℝ =>
      T (fun i => (realFrame (n + k)).vec (w i))) left
    have same : (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + k) => ℝ) s) ∘ logInput n k) =
        coordinateMap n k s ∘ ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + k) => ℝ) s) :=
      funext fun z => logInput_apply z s
    rw [same, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + k) => ℝ) s).iteratedFDeriv_comp_right
      (coordinateMap_smooth n k s) z (by exact_mod_cast le_top)] at value
    change iteratedFDeriv ℝ r (coordinateMap n k s) (z s) (fun i => (Pi.single (w i) (1 : ℝ) : Space (n + k)) s) = _ at value
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_eq_mul] at value
    exact value.symm
  let c := (∏ i, (Pi.single (w i) (1 : ℝ) : Space (n + k)) s₀) * iteratedDeriv r (coordinateMap n k s₀) (z s₀)
  have factor (s : Fin (n + k)) (i : Fin r) (h : w i ≠ s) : (∏ i, (Pi.single (w i) (1 : ℝ) : Space (n + k)) s) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (Pi.single_eq_of_ne h.symm _)
  refine ⟨c, ?_, ?_, ?_⟩
  · have small : |∏ i, (Pi.single (w i) (1 : ℝ) : Space (n + k)) s₀| ≤ 1 := by
      rw [Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
      by_cases h : w i = s₀
      · rw [h, Pi.single_eq_same, abs_one]
      · rw [Pi.single_eq_of_ne (Ne.symm h), abs_zero]
        exact zero_le_one
    calc |c| = |∏ i, (Pi.single (w i) (1 : ℝ) : Space (n + k)) s₀| * |iteratedDeriv r (coordinateMap n k s₀) (z s₀)| :=
          abs_mul _ _
      _ ≤ 1 * logSize n k z s₀ :=
          mul_le_mul small (coordinateJet_le n k z s₀ one) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  · rintro ⟨i, hi⟩
    change (∏ i, (Pi.single (w i) (1 : ℝ) : Space (n + k)) s₀) * _ = 0
    rw [factor s₀ i hi, zero_mul]
  · funext s
    rw [component s]
    change _ = c * (Pi.single s₀ (1 : ℝ) : Space (n + k)) s
    by_cases h : s = s₀
    · subst h
      rw [Pi.single_eq_same, mul_one]
    · rw [Pi.single_eq_of_ne h, mul_zero, factor s ⟨0, one⟩ (Ne.symm h), zero_mul]

/-- The derivatives in the free logarithms at one point.
Source: `04-calculus.tex:540–605`. -/
structure LogJets {q : ℕ} (g : Space (n + k) → Space q) (d : ℕ) (K weight ε : ℝ) (z : Space (n + k)) : Prop where
  ordinary : ∀ a, 1 ≤ a → a ≤ d → ∀ word : Fin a → Fin (n + k), (∀ j, word j ∉ range (Fin.natAdd n : Fin k → Fin (n + k))) →
    ‖iteratedFDeriv ℝ a g z (fun j => (realFrame (n + k)).vec (word j))‖ ≤ K
  free : ∀ a, 1 ≤ a → a ≤ d → ∀ (word : Fin a → Fin (n + k)) (l : Fin k), (∃ j, word j = Fin.natAdd n l) →
    (∀ s j, word j = Fin.natAdd n s → l ≤ s) →
    Real.exp (weight * z (Fin.natAdd n l)) *
      ‖iteratedFDeriv ℝ a g z (fun j => (realFrame (n + k)).vec (word j))‖ ≤ ε

/-- Far jets are jets in the free logarithms. Source: `04-calculus.tex:540–605`. -/
theorem CoreSquare.FarJets.logs {g : Space (n + k) → Space q} {d : ℕ} {K weight ε : ℝ} {z : Space (n + k)}
    (K0 : 0 ≤ K) (ε0 : 0 ≤ ε) (weight0 : 0 ≤ weight) (smooth : ContDiffAt ℝ d g (logInput n k z))
    (positive : ∀ l : Fin k, 0 ≤ z (Fin.natAdd n l)) (ordered : ∀ l r : Fin k, l ≤ r → z (Fin.natAdd n r) ≤ z (Fin.natAdd n l))
    (h : FarJets g d K (weight + d) ε (logInput n k z) (fun l => Real.exp (z (Fin.natAdd n l)))) :
    ∃ C : ℝ, 0 < C ∧ C = 1 + ∑ a ∈ Finset.range (d + 1), (Fintype.card (OrderedFinpartition a) : ℝ) ∧
      LogJets (g ∘ logInput n k) d (C * K) weight (C * ε) z := by
  classical
  let C := 1 + ∑ a ∈ Finset.range (d + 1), (Fintype.card (OrderedFinpartition a) : ℝ)
  have C0 : 0 < C := by
    have : (0 : ℝ) ≤ ∑ a ∈ Finset.range (d + 1), (Fintype.card (OrderedFinpartition a) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    dsimp only [C]
    linarith
  have count {a : ℕ} (le : a ≤ d) : (Fintype.card (OrderedFinpartition a) : ℝ) ≤ C := by
    have := Finset.single_le_sum (f := fun a => (Fintype.card (OrderedFinpartition a) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le le))
    dsimp only [C]
    linarith
  -- each term of the chain rule
  have expand {a : ℕ} (one : 1 ≤ a) (le : a ≤ d) (word : Fin a → Fin (n + k)) {E : ℝ}
      (each : ∀ (c : OrderedFinpartition a), (∀ i r, word (c.emb i r) = word (c.emb i ⟨0, c.partSize_pos i⟩)) →
        (∏ i, logSize n k z (word (c.emb i ⟨0, c.partSize_pos i⟩))) *
          ‖iteratedFDeriv ℝ c.length g (logInput n k z)
            (fun i => (realFrame (n + k)).vec (word (c.emb i ⟨0, c.partSize_pos i⟩)))‖ ≤ E) (E0 : 0 ≤ E) :
      ‖iteratedFDeriv ℝ a (g ∘ logInput n k) z (fun j => (realFrame (n + k)).vec (word j))‖ ≤ C * E := by
    rw [iteratedFDeriv_comp (smooth.of_le (by exact_mod_cast le)) ((logInput_smooth n k).contDiffAt.of_le (by exact_mod_cast le_top)) le_rfl]
    simp only [FormalMultilinearSeries.taylorComp, ContinuousMultilinearMap.sum_apply,
      FormalMultilinearSeries.compAlongOrderedFinpartition_apply, ftaylorSeries]
    have bound (c : OrderedFinpartition a) : ‖iteratedFDeriv ℝ c.length g (logInput n k z)
        (fun i => iteratedFDeriv ℝ (c.partSize i) (logInput n k) z
          ((fun j => (realFrame (n + k)).vec (word j)) ∘ c.emb i))‖ ≤ E := by
      choose e size zero value using fun i => logInput_jet z (c.partSize_pos i) (word ∘ c.emb i)
      have rewrite_ : (fun i => iteratedFDeriv ℝ (c.partSize i) (logInput n k) z
          ((fun j => (realFrame (n + k)).vec (word j)) ∘ c.emb i)) =
            fun i => e i • (realFrame (n + k)).vec (word (c.emb i ⟨0, c.partSize_pos i⟩)) := funext fun i => value i
      rw [rewrite_, ContinuousMultilinearMap.map_smul_univ, norm_smul, Real.norm_eq_abs, Finset.abs_prod]
      by_cases constant : ∀ i r, word (c.emb i r) = word (c.emb i ⟨0, c.partSize_pos i⟩)
      · exact (mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => size i)
          (norm_nonneg _)).trans (each c constant)
      · push Not at constant
        obtain ⟨i, r, hr⟩ := constant
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [zero i ⟨r, hr⟩, abs_zero]), zero_mul]
        exact E0
    refine (norm_sum_le_of_le _ fun c _ => bound c).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (count le) E0
  refine ⟨C, C0, rfl, fun a one le word nonfree => ?_, fun a one le word l uses first => ?_⟩
  · refine expand one le word (fun c _ => ?_) K0
    have ones : ∏ i, logSize n k z (word (c.emb i ⟨0, c.partSize_pos i⟩)) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      have h := nonfree (c.emb i ⟨0, c.partSize_pos i⟩)
      revert h
      refine Fin.addCases (fun j _ => ?_) (fun l h => ?_) (word (c.emb i ⟨0, c.partSize_pos i⟩))
      · simp only [logSize, Fin.addCases_left]
      · exact absurd (mem_range_self l) h
    rw [ones, one_mul]
    exact h.ordinary c.length (c.length_pos one) (c.length_le.trans le) _ fun i => nonfree _
  · have base : 0 < Real.exp (weight * z (Fin.natAdd n l)) := Real.exp_pos _
    have total := expand one le word (E := ε / Real.exp (weight * z (Fin.natAdd n l))) (fun c constant => ?_)
      (div_nonneg ε0 base.le)
    · calc Real.exp (weight * z (Fin.natAdd n l)) *
            ‖iteratedFDeriv ℝ a (g ∘ logInput n k) z (fun j => (realFrame (n + k)).vec (word j))‖
          ≤ Real.exp (weight * z (Fin.natAdd n l)) * (C * (ε / Real.exp (weight * z (Fin.natAdd n l)))) :=
            mul_le_mul_of_nonneg_left total base.le
        _ = C * ε := by field_simp
    · rw [le_div_iff₀ base]
      -- the letter `l` leads one block
      have lead : ∃ i, word (c.emb i ⟨0, c.partSize_pos i⟩) = Fin.natAdd n l := by
        obtain ⟨j, hj⟩ := uses
        obtain ⟨i, r, hr⟩ : ∃ (i : Fin c.length) (r : Fin (c.partSize i)), c.emb i r = j := ⟨_, _, c.emb_invEmbedding j⟩
        exact ⟨i, by rw [← constant i r, hr, hj]⟩
      have old := h.free c.length (c.length_pos one) (c.length_le.trans le)
        (fun i => word (c.emb i ⟨0, c.partSize_pos i⟩)) l lead fun s i hs => first s _ hs
      simp only [Real.log_exp] at old
      have sizes : ∏ i, logSize n k z (word (c.emb i ⟨0, c.partSize_pos i⟩)) ≤
          Real.exp (d * z (Fin.natAdd n l)) := by
        have each (i : Fin c.length) : logSize n k z (word (c.emb i ⟨0, c.partSize_pos i⟩)) ≤
            Real.exp (z (Fin.natAdd n l)) := by
          have h := first
          have key := fun s => h s (c.emb i ⟨0, c.partSize_pos i⟩)
          revert key
          refine Fin.addCases (fun j _ => ?_) (fun s key => ?_) (word (c.emb i ⟨0, c.partSize_pos i⟩))
          · simp only [logSize, Fin.addCases_left]
            exact Real.one_le_exp (positive l)
          · simp only [logSize, Fin.addCases_right]
            exact Real.exp_le_exp.mpr (ordered l s (key s rfl))
        have nonneg (i : Fin c.length) : 0 ≤ logSize n k z (word (c.emb i ⟨0, c.partSize_pos i⟩)) := by
          refine Fin.addCases (fun j => ?_) (fun s => ?_) (word (c.emb i ⟨0, c.partSize_pos i⟩))
          · simp only [logSize, Fin.addCases_left]
            exact zero_le_one
          · simp only [logSize, Fin.addCases_right]
            exact (Real.exp_pos _).le
        refine (Finset.prod_le_prod₀ (fun i _ => nonneg i) fun i _ => each i).trans ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (positive l))
        exact_mod_cast c.length_le.trans le
      calc (∏ i, logSize n k z (word (c.emb i ⟨0, c.partSize_pos i⟩))) *
            ‖iteratedFDeriv ℝ c.length g (logInput n k z)
              (fun i => (realFrame (n + k)).vec (word (c.emb i ⟨0, c.partSize_pos i⟩)))‖ *
              Real.exp (weight * z (Fin.natAdd n l))
          ≤ Real.exp (d * z (Fin.natAdd n l)) *
            ‖iteratedFDeriv ℝ c.length g (logInput n k z)
              (fun i => (realFrame (n + k)).vec (word (c.emb i ⟨0, c.partSize_pos i⟩)))‖ *
              Real.exp (weight * z (Fin.natAdd n l)) := by gcongr
        _ = Real.exp ((weight + d) * z (Fin.natAdd n l)) *
            ‖iteratedFDeriv ℝ c.length g (logInput n k z)
              (fun i => (realFrame (n + k)).vec (word (c.emb i ⟨0, c.partSize_pos i⟩)))‖ := by
            rw [add_mul, Real.exp_add]
            ring
        _ ≤ ε := old

#print axioms logInput_smooth
#print axioms CoreSquare.FarJets.logs

end Hilbert16.CleanRoom
