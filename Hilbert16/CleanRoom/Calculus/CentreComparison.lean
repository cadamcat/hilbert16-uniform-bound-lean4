import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FarSegment
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.LogBranchJets
import Hilbert16.CleanRoom.Calculus.TaylorProducts
import Hilbert16.CleanRoom.Calculus.WeightedCurveJets
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.Rules
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # The Taylor centres of a branch along two far curves

Two real curves of ordinary inputs and free logarithms over far points, which have almost the same complex
value at one height, give almost the same Taylor centre of a function with small free derivatives. The
curves are joined by segments, and the velocity has a small Taylor centre in each coordinate.
Source: `04-calculus.tex:664–669,825–855,927–939`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped Topology ContDiff

variable {m n k q : ℕ} {F : FlagSignature m k}

/-- A real curve of ordinary inputs and free logarithms through a far point. The jets of a free logarithm
are paid by a power of its own scale, those of the ordinary inputs have a common bound.
Source: `04-calculus.tex:46–57,664–669,825–855`. -/
structure FarCurve (F : FlagSignature m k) (V : Set (Space n)) (T : ℝ) (M : ℕ) (power size : ℝ)
    (γ : ℝ → Space (n + k)) : Prop where
  smooth : ContDiffAt ℝ ∞ γ 0
  ordinary : (fun j => γ 0 (Fin.castAdd k j)) ∈ V
  far : (fun l => Real.exp (γ 0 (Fin.natAdd n l))) ∈ farFree F T
  ordinary_jets : ∀ a, 1 ≤ a → a ≤ M → ∀ j, |iteratedDeriv a (fun t => γ t (Fin.castAdd k j)) 0| ≤ size
  free_jets : ∀ a, 1 ≤ a → a ≤ M → ∀ l,
    |iteratedDeriv a (fun t => γ t (Fin.natAdd n l)) 0| ≤ Real.exp (power * γ 0 (Fin.natAdd n l))

/-- The Taylor centre of a function along a curve at one height. -/
def curveCentre (g : Space (n + k) → Space q) (M : ℕ) (γ : ℝ → Space (n + k)) (v : ℝ) : ComplexSpace q :=
  fun i => realTaylor M (fun t => (g (γ t) i : ℂ)) 0 v

/-- The weight of a coordinate on a curve: the common bound for the ordinary ones and a power of the scale for
the free ones. -/
private def curveWeight (n k : ℕ) (power size : ℝ) (z : Space (n + k)) (s : Fin (n + k)) : ℝ :=
  Fin.addCases (motive := fun _ => ℝ) (fun _ => size) (fun l => Real.exp (power * (z (Fin.natAdd n l) + 1))) s

private theorem curveWeight_positive {power size : ℝ} (one : 1 ≤ size) (z : Space (n + k)) (s : Fin (n + k)) :
    0 < curveWeight n k power size z s := by
  refine Fin.addCases (fun j => ?_) (fun l => ?_) s
  · simp only [curveWeight, Fin.addCases_left]
    linarith
  · simp only [curveWeight, Fin.addCases_right]
    exact Real.exp_pos _

/-- The weights of a word are paid by its free derivatives. -/
private theorem weights_paid {g : Space (n + k) → Space q} {M : ℕ} {power size K : ℝ} (power0 : 0 ≤ power)
    (one : 1 ≤ size) (K1 : 1 ≤ K) {z z₀ : Space (n + k)} (big : ∀ l : Fin k, 1 ≤ z (Fin.natAdd n l))
    (near : ∀ l : Fin k, z₀ (Fin.natAdd n l) ≤ z (Fin.natAdd n l) + 1)
    (ordered : ∀ l r : Fin k, l ≤ r → z (Fin.natAdd n r) ≤ z (Fin.natAdd n l))
    (jets : LogJets g (M + 1) K (3 * (M + 1) * power) 1 z) {a : ℕ} (positive : 1 ≤ a) (le : a ≤ M + 1)
    (word : Fin a → Fin (n + k)) :
    (∏ j, curveWeight n k power size z₀ (word j)) *
      ‖iteratedFDeriv ℝ a g z (fun j => (realFrame (n + k)).vec (word j))‖ ≤ size ^ (M + 1) * K := by
  classical
  have size0 : 0 ≤ size := zero_le_one.trans one
  have total : size ^ a ≤ size ^ (M + 1) := pow_le_pow_right₀ one le
  by_cases free : ∃ l j, word j = Fin.natAdd n l
  · obtain ⟨l, uses, first⟩ : ∃ l : Fin k, (∃ j, word j = Fin.natAdd n l) ∧ ∀ s j, word j = Fin.natAdd n s → l ≤ s := by
      have found : ({l | ∃ j, word j = Fin.natAdd n l} : Set (Fin k)).Nonempty := free
      obtain ⟨l, hl, least⟩ := WellFounded.has_min (wellFounded_lt (α := Fin k)) _ found
      exact ⟨l, hl, fun s j hs => not_lt.mp (least s ⟨j, hs⟩)⟩
    have paid := jets.free a positive le word l uses first
    have each (j : Fin a) : curveWeight n k power size z₀ (word j) ≤ size * Real.exp (3 * power * z (Fin.natAdd n l)) := by
      have key := fun s => first s j
      revert key
      refine Fin.addCases (fun i _ => ?_) (fun s key => ?_) (word j)
      · simp only [curveWeight, Fin.addCases_left]
        refine le_mul_of_one_le_right size0 (Real.one_le_exp ?_)
        have := big l
        positivity
      · simp only [curveWeight, Fin.addCases_right]
        refine le_trans (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_left (Real.exp_pos _).le one)
        have h₁ := near s
        have h₂ := ordered l s (key s rfl)
        have h₃ := big l
        have : z₀ (Fin.natAdd n s) + 1 ≤ 3 * z (Fin.natAdd n l) := by linarith
        calc power * (z₀ (Fin.natAdd n s) + 1) ≤ power * (3 * z (Fin.natAdd n l)) :=
              mul_le_mul_of_nonneg_left this power0
          _ = 3 * power * z (Fin.natAdd n l) := by ring
    have product : ∏ j, curveWeight n k power size z₀ (word j) ≤
        size ^ (M + 1) * Real.exp (3 * (M + 1) * power * z (Fin.natAdd n l)) := by
      refine (Finset.prod_le_prod₀ (fun j _ => (curveWeight_positive one z₀ (word j)).le) fun j _ => each j).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← Real.exp_nat_mul]
      refine mul_le_mul total (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (pow_nonneg size0 _)
      have h : (a : ℝ) ≤ M + 1 := by exact_mod_cast le
      have base : 0 ≤ 3 * power * z (Fin.natAdd n l) := by have := big l; positivity
      calc (a : ℝ) * (3 * power * z (Fin.natAdd n l)) ≤ (M + 1) * (3 * power * z (Fin.natAdd n l)) :=
            mul_le_mul_of_nonneg_right h base
        _ = 3 * (M + 1) * power * z (Fin.natAdd n l) := by ring
    calc (∏ j, curveWeight n k power size z₀ (word j)) *
          ‖iteratedFDeriv ℝ a g z (fun j => (realFrame (n + k)).vec (word j))‖
        ≤ size ^ (M + 1) * Real.exp (3 * (M + 1) * power * z (Fin.natAdd n l)) *
          ‖iteratedFDeriv ℝ a g z (fun j => (realFrame (n + k)).vec (word j))‖ :=
          mul_le_mul_of_nonneg_right product (norm_nonneg _)
      _ = size ^ (M + 1) * (Real.exp (3 * (M + 1) * power * z (Fin.natAdd n l)) *
          ‖iteratedFDeriv ℝ a g z (fun j => (realFrame (n + k)).vec (word j))‖) := by ring
      _ ≤ size ^ (M + 1) * K := mul_le_mul_of_nonneg_left (paid.trans K1) (pow_nonneg size0 _)
  · push Not at free
    have bound := jets.ordinary a positive le word fun j => by
      rintro ⟨l, hl⟩
      exact free l j hl.symm
    have product : ∏ j, curveWeight n k power size z₀ (word j) = size ^ a := by
      rw [Finset.prod_congr rfl fun j _ => show curveWeight n k power size z₀ (word j) = size from ?_,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have key := fun l => free l j
      revert key
      refine Fin.addCases (fun i _ => ?_) (fun s key => absurd rfl (key s)) (word j)
      simp only [curveWeight, Fin.addCases_left]
    rw [product]
    exact mul_le_mul total bound (norm_nonneg _) (pow_nonneg size0 _)

/-- A derivative in one more direction is a derivative of the partial derivative. -/
private theorem partial_jet {g : Space (n + k) → Space q} {z : Space (n + k)} (smooth : ContDiffAt ℝ ∞ g z)
    (s : Fin (n + k)) (i : Fin q) {r : ℕ} (word : Fin r → Fin (n + k)) :
    ‖iteratedFDeriv ℝ r (fun x => fderiv ℝ g x ((realFrame (n + k)).vec s) i) z
        (fun j => (realFrame (n + k)).vec (word j))‖ ≤
      ‖iteratedFDeriv ℝ (r + 1) g z (fun j => (realFrame (n + k)).vec ((Fin.snoc word s : Fin (r + 1) → Fin (n + k)) j))‖ := by
  let read : (Space (n + k) →L[ℝ] Space q) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (Space q) ((realFrame (n + k)).vec s))
  have derivative : ContDiffAt ℝ ∞ (fderiv ℝ g) z := smooth.fderiv_right (m := ∞) (by simp)
  have h := read.iteratedFDeriv_comp_left derivative (i := r) (by exact_mod_cast le_top)
  have same : (fun x => fderiv ℝ g x ((realFrame (n + k)).vec s) i) = ⇑read ∘ fderiv ℝ g := rfl
  rw [same, h, iteratedFDeriv_succ_apply_right]
  have last : (realFrame (n + k)).vec ((Fin.snoc word s : Fin (r + 1) → Fin (n + k)) (Fin.last r)) =
      (realFrame (n + k)).vec s := by rw [Fin.snoc_last]
  have first : (Fin.init fun j => (realFrame (n + k)).vec ((Fin.snoc word s : Fin (r + 1) → Fin (n + k)) j)) =
      fun j => (realFrame (n + k)).vec (word j) := by
    funext j
    change (realFrame (n + k)).vec ((Fin.snoc word s : Fin (r + 1) → Fin (n + k)) j.castSucc) = _
    rw [Fin.snoc_castSucc]
  rw [last, first]
  exact norm_le_pi_norm (iteratedFDeriv ℝ r (fderiv ℝ g) z (fun j => (realFrame (n + k)).vec (word j))
    ((realFrame (n + k)).vec s)) i

/-- Two far curves with almost the same complex value at one height have almost the same Taylor centre.
Source: `04-calculus.tex:664–669,825–855,927–939`. -/
theorem curveCentre_comparison (n k M : ℕ) {power : ℝ} (power0 : 0 ≤ power) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m q : ℕ} {F : FlagSignature m k} {g : Space (n + k) → Space q} {V : Set (Space n)}
      {T size K v δ : ℝ} {γ₀ γ₁ : ℝ → Space (n + k)}, 1 ≤ T → 1 ≤ size → 1 ≤ K → Convex ℝ V →
      (∀ p ∈ farFree F T, ∀ l r : Fin k, l ≤ r → Real.log (p r) ≤ Real.log (p l)) →
      (∀ z : Space (n + k), (fun j => z (Fin.castAdd k j)) ∈ V →
        (fun l => Real.exp (z (Fin.natAdd n l))) ∈ farFree F T →
        ContDiffAt ℝ ∞ g z ∧ LogJets g (M + 1) K (3 * (M + 1) * power) 1 z) →
      FarCurve F V (Real.exp 1 * T) M power size γ₀ → FarCurve F V (Real.exp 1 * T) M power size γ₁ →
      (∀ l : Fin k, |γ₁ 0 (Fin.natAdd n l) - γ₀ 0 (Fin.natAdd n l)| ≤ 1) →
      (∀ j : Fin n, |γ₁ 0 (Fin.castAdd k j) - γ₀ 0 (Fin.castAdd k j)| ≤ size) → |v| ≤ 1 → 0 ≤ δ →
      (∀ j : Fin n, ‖realTaylor M (fun t => ((γ₁ t (Fin.castAdd k j) - γ₀ t (Fin.castAdd k j) : ℝ) : ℂ)) 0 v‖ ≤ δ) →
      (∀ l : Fin k, ‖realTaylor M (fun t => ((γ₁ t (Fin.natAdd n l) - γ₀ t (Fin.natAdd n l) : ℝ) : ℂ)) 0 v‖ ≤
        δ * Real.exp (power * γ₀ 0 (Fin.natAdd n l))) →
      ‖curveCentre g M γ₁ v - curveCentre g M γ₀ v‖ ≤ C * (size ^ (M + 1) * K) * (δ + |v| ^ (M + 1)) := by
  classical
  let chain : ℝ := 1 + ∑ a ∈ Finset.range (M + 1), ∑ c : OrderedFinpartition a, (Fintype.card (Fin (n + k)) : ℝ) ^ c.length
  have chain1 : 1 ≤ chain := by
    have : (0 : ℝ) ≤ ∑ a ∈ Finset.range (M + 1), ∑ c : OrderedFinpartition a, (Fintype.card (Fin (n + k)) : ℝ) ^ c.length := by
      positivity
    dsimp only [chain]
    linarith
  have chainLe {a : ℕ} (le : a ≤ M) :
      ∑ c : OrderedFinpartition a, (Fintype.card (Fin (n + k)) : ℝ) ^ c.length ≤ chain := by
    have := Finset.single_le_sum (f := fun a => ∑ c : OrderedFinpartition a, (Fintype.card (Fin (n + k)) : ℝ) ^ c.length)
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le le))
    dsimp only [chain]
    linarith
  refine ⟨(Fintype.card (Fin (n + k)) : ℝ) * ((M + 1 : ℝ) ^ 2 * (chain * 2)) + 1, by positivity, ?_⟩
  intro m q F g V T size K v δ γ₀ γ₁ T1 size1 K1 convex order regular curve₀ curve₁ near nearOrdinary short δ0
    ordinaryCentre freeCentre
  have T0 : 0 ≤ T := zero_le_one.trans T1
  have K0 : 0 ≤ K := zero_le_one.trans K1
  have size0 : 0 ≤ size := zero_le_one.trans size1
  let path : ℝ × ℝ → Space (n + k) := fun p => γ₀ p.2 + p.1 • (γ₁ p.2 - γ₀ p.2)
  -- the points of the homotopy
  have point {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (fun j => path (s, 0) (Fin.castAdd k j)) ∈ V ∧
      (fun l => Real.exp (path (s, 0) (Fin.natAdd n l))) ∈ farFree F T := by
    refine ⟨?_, ?_⟩
    · have h := convex curve₀.ordinary curve₁.ordinary (show 0 ≤ 1 - s by linarith [hs.2]) hs.1 (by ring)
      have same : (fun j => path (s, 0) (Fin.castAdd k j)) =
          (1 - s) • (fun j => γ₀ 0 (Fin.castAdd k j)) + s • fun j => γ₁ 0 (Fin.castAdd k j) := by
        funext j
        simp only [path, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      rw [same]
      exact h
    · have h := farFree_segment T0 curve₀.far curve₁.far near hs
      exact h
  have big {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (l : Fin k) : 1 ≤ path (s, 0) (Fin.natAdd n l) := by
    have h := (point hs).2.2.1 l
    simp only [Real.log_exp] at h
    linarith
  have ordered {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (l r : Fin k) (h : l ≤ r) :
      path (s, 0) (Fin.natAdd n r) ≤ path (s, 0) (Fin.natAdd n l) := by
    have := order _ (point hs).2 l r h
    simpa only [Real.log_exp] using this
  have closeTo {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (l : Fin k) :
      γ₀ 0 (Fin.natAdd n l) ≤ path (s, 0) (Fin.natAdd n l) + 1 := by
    have h := abs_le.mp (near l)
    change _ ≤ γ₀ 0 _ + s * (γ₁ 0 _ - γ₀ 0 _) + 1
    nlinarith [hs.1, hs.2]
  let weight := curveWeight n k power size (γ₀ 0)
  have weight0 (r : Fin (n + k)) : 0 < weight r := curveWeight_positive size1 _ r
  -- the jets of the difference
  have jet₀ (r : Fin (n + k)) {a : ℕ} (one : 1 ≤ a) (le : a ≤ M) : |iteratedDeriv a (fun t => γ₀ t r) 0| ≤ weight r := by
    refine Fin.addCases (fun j => ?_) (fun l => ?_) r
    · simp only [weight, curveWeight, Fin.addCases_left]
      exact curve₀.ordinary_jets a one le j
    · simp only [weight, curveWeight, Fin.addCases_right]
      refine (curve₀.free_jets a one le l).trans (Real.exp_le_exp.mpr ?_)
      nlinarith
  have jet₁ (r : Fin (n + k)) {a : ℕ} (one : 1 ≤ a) (le : a ≤ M) : |iteratedDeriv a (fun t => γ₁ t r) 0| ≤ weight r := by
    refine Fin.addCases (fun j => ?_) (fun l => ?_) r
    · simp only [weight, curveWeight, Fin.addCases_left]
      exact curve₁.ordinary_jets a one le j
    · simp only [weight, curveWeight, Fin.addCases_right]
      refine (curve₁.free_jets a one le l).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ power0))
      linarith [(abs_le.mp (near l)).2]
  have component₀ (r : Fin (n + k)) : ContDiffAt ℝ ∞ (fun t => γ₀ t r) 0 := contDiffAt_pi.mp curve₀.smooth r
  have component₁ (r : Fin (n + k)) : ContDiffAt ℝ ∞ (fun t => γ₁ t r) 0 := contDiffAt_pi.mp curve₁.smooth r
  have finite (a : ℕ) : (a : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  let f : Fin (n + k) → Fin q → ℝ → ℝ → ℝ := fun r i s t => fderiv ℝ g (path (s, t)) ((realFrame (n + k)).vec r) i
  let R : Fin (n + k) → ℝ → ℝ := fun r t => γ₁ t r - γ₀ t r
  have smoothR (r : Fin (n + k)) : ContDiffAt ℝ ∞ (R r) 0 := (component₁ r).sub (component₀ r)
  have jetsR (r : Fin (n + k)) (a : ℕ) (le : a ≤ M) : ‖realJet a (fun t => (R r t : ℂ)) 0‖ ≤ 2 * weight r := by
    rw [congrFun (realJet_ofReal a (R r)) 0, Complex.norm_real, Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos a with rfl | one
    · rw [iteratedDeriv_zero]
      have small : |R r 0| ≤ weight r := by
        change |γ₁ 0 r - γ₀ 0 r| ≤ _
        refine Fin.addCases (fun j => ?_) (fun l => ?_) r
        · simp only [weight, curveWeight, Fin.addCases_left]
          exact nearOrdinary j
        · simp only [weight, curveWeight, Fin.addCases_right]
          refine (near l).trans (Real.one_le_exp ?_)
          have h₁ := closeTo (left_mem_Icc.mpr zero_le_one) l
          have h₂ := big (left_mem_Icc.mpr zero_le_one) l
          have same : path (0, 0) (Fin.natAdd n l) = γ₀ 0 (Fin.natAdd n l) := by
            simp only [path, zero_smul, add_zero]
          rw [same] at h₂
          exact mul_nonneg power0 (by linarith)
      linarith [weight0 r]
    · have split : iteratedDeriv a (R r) 0 = iteratedDeriv a (fun t => γ₁ t r) 0 - iteratedDeriv a (fun t => γ₀ t r) 0 :=
        iteratedDeriv_fun_sub ((component₁ r).of_le (finite a)) ((component₀ r).of_le (finite a))
      rw [split]
      have h := abs_sub (iteratedDeriv a (fun t => γ₁ t r) 0) (iteratedDeriv a (fun t => γ₀ t r) 0)
      linarith [jet₀ r one le, jet₁ r one le]
  have centreR (r : Fin (n + k)) : ‖realTaylor M (fun t => (R r t : ℂ)) 0 v‖ ≤ δ * (2 * weight r) := by
    refine Fin.addCases (fun j => ?_) (fun l => ?_) r
    · simp only [weight, curveWeight, Fin.addCases_left]
      refine (ordinaryCentre j).trans (le_mul_of_one_le_right δ0 (by linarith))
    · simp only [weight, curveWeight, Fin.addCases_right]
      refine (freeCentre l).trans (mul_le_mul_of_nonneg_left ?_ δ0)
      have h : Real.exp (power * γ₀ 0 (Fin.natAdd n l)) ≤ Real.exp (power * (γ₀ 0 (Fin.natAdd n l) + 1)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith [Real.exp_pos (power * (γ₀ 0 (Fin.natAdd n l) + 1))]
  -- the homotopy is smooth
  have pathSmooth (s : ℝ) : ContDiffAt ℝ ∞ path (s, 0) := by
    have h₀ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => γ₀ p.2) (s, 0) := curve₀.smooth.comp (s, (0 : ℝ)) contDiffAt_snd
    have h₁ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => γ₁ p.2) (s, 0) := curve₁.smooth.comp (s, (0 : ℝ)) contDiffAt_snd
    exact h₀.add (contDiffAt_fst.smul (h₁.sub h₀))
  have slice (s : ℝ) : ContDiffAt ℝ ∞ (fun t => path (s, t)) 0 :=
    (pathSmooth s).comp (0 : ℝ) (contDiffAt_const.prodMk contDiffAt_id)
  have smoothG {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ∞ g (path (s, 0)) := (regular _ (point hs).1 (point hs).2).1
  have jetsG {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) := (regular _ (point hs).1 (point hs).2).2
  -- the jets of the factors
  have smoothPartial {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (r : Fin (n + k)) (i : Fin q) :
      ContDiffAt ℝ ∞ (fun x => fderiv ℝ g x ((realFrame (n + k)).vec r) i) (path (s, 0)) :=
    contDiffAt_pi.mp (((smoothG hs).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const) i
  have smoothF {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (r : Fin (n + k)) (i : Fin q) : ContDiffAt ℝ ∞ (f r i s) 0 := by
    have base : ContDiffAt ℝ ∞ (fun x => fderiv ℝ g x ((realFrame (n + k)).vec r) i) ((fun t => path (s, t)) 0) :=
      smoothPartial hs r i
    exact base.comp (0 : ℝ) (slice s)
  let paid := size ^ (M + 1) * K
  have paid0 : 0 ≤ paid := mul_nonneg (pow_nonneg size0 _) K0
  have jetsF (r : Fin (n + k)) (i : Fin q) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (a : ℕ) (le : a ≤ M) :
      ‖realJet a (fun t => (f r i s t : ℂ)) 0‖ ≤ chain * paid / weight r := by
    rw [congrFun (realJet_ofReal a (f r i s)) 0, Complex.norm_real, le_div_iff₀ (weight0 r)]
    -- a word with one more letter
    have extended {b : ℕ} (hb : b ≤ M) (word : Fin b → Fin (n + k)) :
        (∏ j, weight (word j)) * ‖iteratedFDeriv ℝ b (fun x => fderiv ℝ g x ((realFrame (n + k)).vec r) i) (path (s, 0))
          (fun j => (realFrame (n + k)).vec (word j))‖ ≤ paid / weight r := by
      rw [le_div_iff₀ (weight0 r)]
      have h := weights_paid (z₀ := γ₀ 0) power0 size1 K1 (big hs) (closeTo hs) (ordered hs) (jetsG hs)
        (Nat.succ_pos b) (Nat.succ_le_succ hb) (Fin.snoc word r : Fin (b + 1) → Fin (n + k))
      rw [Fin.prod_univ_castSucc] at h
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
      have product : 0 ≤ (∏ j, weight (word j)) * weight r :=
        mul_nonneg (Finset.prod_nonneg fun j _ => (weight0 _).le) (weight0 r).le
      calc (∏ j, weight (word j)) * ‖iteratedFDeriv ℝ b (fun x => fderiv ℝ g x ((realFrame (n + k)).vec r) i) (path (s, 0))
            (fun j => (realFrame (n + k)).vec (word j))‖ * weight r
          = (∏ j, weight (word j)) * weight r * ‖iteratedFDeriv ℝ b (fun x => fderiv ℝ g x ((realFrame (n + k)).vec r) i)
            (path (s, 0)) (fun j => (realFrame (n + k)).vec (word j))‖ := by ring
        _ ≤ (∏ j, weight (word j)) * weight r * ‖iteratedFDeriv ℝ (b + 1) g (path (s, 0))
            (fun j => (realFrame (n + k)).vec ((Fin.snoc word r : Fin (b + 1) → Fin (n + k)) j))‖ :=
            mul_le_mul_of_nonneg_left (partial_jet (smoothG hs) r i word) product
        _ ≤ paid := h
    rcases Nat.eq_zero_or_pos a with rfl | one
    · rw [iteratedDeriv_zero]
      have h := extended (Nat.zero_le M) Fin.elim0
      rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul, iteratedFDeriv_zero_apply, le_div_iff₀ (weight0 r)] at h
      exact h.trans (le_mul_of_one_le_left paid0 chain1)
    · have path_ (b : ℕ) (hb : 1 ≤ b) (hba : b ≤ a) (e : Fin (n + k)) :
          |(realFrame (n + k)).coord e (iteratedFDeriv ℝ b (fun t => path (s, t)) 0 (fun _ => 1))| ≤ weight e := by
        have left := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + k) => ℝ) e).iteratedFDeriv_comp_left
          (slice s) (i := b) (finite b)
        have value := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin b => ℝ) ℝ => T (fun _ => 1)) left
        have value' : (realFrame (n + k)).coord e (iteratedFDeriv ℝ b (fun t => path (s, t)) 0 (fun _ => 1)) =
            iteratedDeriv b (fun t => path (s, t) e) 0 := value.symm
        rw [value']
        have form : (fun t => path (s, t) e) = fun t => (1 - s) * γ₀ t e + s * γ₁ t e := by
          funext t
          simp only [path, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          ring
        rw [form, iteratedDeriv_fun_add (contDiffAt_const.mul ((component₀ e).of_le (finite b)))
          (contDiffAt_const.mul ((component₁ e).of_le (finite b))), iteratedDeriv_const_mul_field,
          iteratedDeriv_const_mul_field]
        have h₀ := jet₀ e hb (hba.trans le)
        have h₁ := jet₁ e hb (hba.trans le)
        have s1 : 0 ≤ 1 - s := by linarith [hs.2]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg s1, abs_of_nonneg hs.1]
        nlinarith [mul_le_mul_of_nonneg_left h₀ s1, mul_le_mul_of_nonneg_left h₁ hs.1]
      have h := weightedCurveJet_le (realFrame (n + k)) (f := fun t => path (s, t))
        (g := fun x => fderiv ℝ g x ((realFrame (n + k)).vec r) i) (t := 0) one ((slice s).of_le (finite a))
        ((smoothPartial hs r i).of_le (finite a)) weight (K := paid / weight r) path_
        (fun b _ hba word => extended (hba.trans le) word)
      rw [iteratedDeriv_eq_iteratedFDeriv]
      calc ‖iteratedFDeriv ℝ a (f r i s) 0 (fun _ => 1)‖ * weight r
          ≤ (∑ c : OrderedFinpartition a, (Fintype.card (Fin (n + k)) : ℝ) ^ c.length) * (paid / weight r) * weight r :=
            mul_le_mul_of_nonneg_right h (weight0 r).le
        _ = (∑ c : OrderedFinpartition a, (Fintype.card (Fin (n + k)) : ℝ) ^ c.length) * paid := by
            have := (weight0 r).ne'
            field_simp
        _ ≤ chain * paid := mul_le_mul_of_nonneg_right (chainLe le) paid0
  -- one component at a time
  have bound (i : Fin q) : ‖(curveCentre g M γ₁ v - curveCentre g M γ₀ v) i‖ ≤
      (Fintype.card (Fin (n + k)) : ℝ) * ((M + 1 : ℝ) ^ 2 * (chain * paid * 2) * (δ + |v| ^ (M + 1))) := by
    have h := realTaylor_homotopy_sum_le (ι := Fin (n + k)) (h := fun p => (g (path p) i : ℂ))
      (f := fun r s t => (f r i s t : ℂ)) (R := fun r t => (R r t : ℂ)) (M := M) (v := v)
      (K := chain * paid * 2) (δ := δ) (ν := fun r => 2 * weight r) (bound := fun r => chain * paid / weight r)
      (fun s hs => (Complex.ofRealCLM.contDiff.contDiffAt.comp (s, (0 : ℝ))
        ((contDiffAt_pi.mp (smoothG hs) i).comp (s, (0 : ℝ)) (pathSmooth s))))
      (fun s hs => by
        have near_ : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g (path (s, t)) :=
          (slice s).continuousAt.eventually
            (((smoothG hs).of_le (show (1 : ℕ∞ω) ≤ ∞ from by exact_mod_cast le_top)).eventually (by simp)
              |>.mono fun x hx => hx.differentiableAt (by simp))
        filter_upwards [near_] with t ht
        have inner : HasDerivAt (fun s => path (s, t)) (γ₁ t - γ₀ t) s := by
          have h := ((hasDerivAt_id s).smul_const (γ₁ t - γ₀ t)).const_add (γ₀ t)
          simpa only [id, one_smul] using h
        have outer := ht.hasFDerivAt.comp_hasDerivAt s inner
        have coordinate : HasDerivAt (fun s => ((g (path (s, t)) i : ℝ) : ℂ))
            ((fderiv ℝ g (path (s, t)) (γ₁ t - γ₀ t) i : ℝ) : ℂ) s := (hasDerivAt_pi.mp outer i).ofReal_comp
        rw [coordinate.deriv]
        have split : γ₁ t - γ₀ t = ∑ r, (γ₁ t r - γ₀ t r) • (realFrame (n + k)).vec r :=
          (realFrame (n + k)).decompose (γ₁ t - γ₀ t)
        rw [split, map_sum]
        simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [f, R]
        push_cast
        ring)
      (fun r s hs => (Complex.ofRealCLM.contDiff.contDiffAt.comp (0 : ℝ) (smoothF hs r i)).of_le (finite M))
      (fun r => (Complex.ofRealCLM.contDiff.contDiffAt.comp (0 : ℝ) (smoothR r)).of_le (finite M)) short δ0
      (fun r s hs a le => jetsF r i s hs a le) (fun r a le => jetsR r a le) (fun r => centreR r)
      (fun r => le_of_eq (by have := (weight0 r).ne'; field_simp))
    have one_ : (fun t => (g (path (1, t)) i : ℂ)) = fun t => (g (γ₁ t) i : ℂ) := by
      funext t
      simp only [path, one_smul, add_sub_cancel]
    have zero_ : (fun t => (g (path (0, t)) i : ℂ)) = fun t => (g (γ₀ t) i : ℂ) := by
      funext t
      simp only [path, zero_smul, add_zero]
    rw [one_, zero_] at h
    exact h
  have tail0 : 0 ≤ δ + |v| ^ (M + 1) := by positivity
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => (bound i).trans ?_
  have extra : 0 ≤ paid * (δ + |v| ^ (M + 1)) := mul_nonneg paid0 tail0
  calc (Fintype.card (Fin (n + k)) : ℝ) * ((M + 1 : ℝ) ^ 2 * (chain * paid * 2) * (δ + |v| ^ (M + 1)))
      = (Fintype.card (Fin (n + k)) : ℝ) * ((M + 1 : ℝ) ^ 2 * (chain * 2)) * (paid * (δ + |v| ^ (M + 1))) := by ring
    _ ≤ ((Fintype.card (Fin (n + k)) : ℝ) * ((M + 1 : ℝ) ^ 2 * (chain * 2)) + 1) * (paid * (δ + |v| ^ (M + 1))) := by
        linarith
    _ = _ := by ring

#print axioms curveCentre_comparison

end Hilbert16.CleanRoom
