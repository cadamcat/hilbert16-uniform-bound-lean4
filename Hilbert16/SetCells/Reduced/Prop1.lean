import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Pending.AddDominant
import Hilbert16.SetCells.Pending.TaylorSplit
import Hilbert16.SetCells.Reduced.AddStep
import Hilbert16.SetCells.Reduced.Affine
import Hilbert16.SetCells.Reduced.AnalyticDefs
import Hilbert16.SetCells.Reduced.Claims
import Hilbert16.SetCells.Reduced.CommonCenter
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Level
import Hilbert16.SetCells.Reduced.Localize
import Hilbert16.SetCells.Reduced.Prop2
import Hilbert16.SetCells.Reduced.Prop2Defs
import Hilbert16.SetCells.Reduced.Pullback
import Hilbert16.SetCells.Reduced.RSets
import Hilbert16.SetCells.Reduced.Recenter
import Hilbert16.SetCells.Reduced.ReducedOn
import Hilbert16.SetCells.Reduced.ReducedOnNN
import Hilbert16.SetCells.Reduced.TwoCenters
import Hilbert16.SetCells.Reduced.Writing
import Hilbert16.SetCells.Reduced.WritingOps
import Hilbert16.SetCells.Reduced.WritingTools
/-!
# Proposition 1 of Lion–Rolin

Analytic functions of bounded reduced base functions, the last coordinate
`y` and a bounded quotient `b / y` are reduced. Where `y` is comparable to a
nonzero reduced function of the base, or bounded away from zero, this is
Proposition 2 after a change of variables. Near points with `y = b / y = 0`
the Taylor series splits into a part analytic in `(y, b)` and `b / y` times a
part analytic in `(b, b / y)`; both are reduced by Proposition 2, and their
sum is reduced on regions where one summand dominates, the remaining regions
being of the comparable kind.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

variable {n : ℕ}

/-- The evaluation map of Proposition 1: base functions, the last
coordinate, and the quotient of a base function by the last coordinate. -/
noncomputable def prop1Args {N : ℕ} (φ : Fin N → Space n → ℝ) (b : Space n → ℝ)
    (z : Space (n + 1)) : Space (N + 2) :=
  unsnoc2 (fun i => φ i (Fin.init z)) (z (Fin.last n)) (b (Fin.init z) / z (Fin.last n))

@[simp] theorem unsnoc2_castSucc_castSucc {N : ℕ} (x : Space N) (y w : ℝ) (i : Fin N) :
    unsnoc2 x y w (Fin.castSucc (Fin.castSucc i)) = x i := by
  simp [unsnoc2]

@[simp] theorem unsnoc2_castSucc_last {N : ℕ} (x : Space N) (y w : ℝ) :
    unsnoc2 x y w (Fin.castSucc (Fin.last N)) = y := by
  simp [unsnoc2]

@[simp] theorem unsnoc2_last {N : ℕ} (x : Space N) (y w : ℝ) :
    unsnoc2 x y w (Fin.last (N + 1)) = w := by
  simp [unsnoc2]

theorem unsnoc2_eta {N : ℕ} (v : Space (N + 2)) :
    unsnoc2 (fun i => v (Fin.castSucc (Fin.castSucc i))) (v (Fin.castSucc (Fin.last N)))
      (v (Fin.last (N + 1))) = v := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp

theorem unsnoc2_sub {N : ℕ} (x x' : Space N) (y y' w w' : ℝ) :
    unsnoc2 x y w - unsnoc2 x' y' w' = unsnoc2 (x - x') (y - y') (w - w') := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp

theorem continuous_unsnoc2 {N : ℕ} : Continuous (fun p : Space N × ℝ × ℝ =>
    unsnoc2 p.1 p.2.1 p.2.2) := by
  refine continuous_pi fun j => ?_
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [unsnoc2_last]; exact continuous_snd.snd
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [unsnoc2_castSucc_last]; exact continuous_snd.fst
    · simp only [unsnoc2_castSucc_castSucc]; exact (continuous_apply i).comp continuous_fst

/-- On a set, the last coordinate is comparable to a nonzero reduced function of
the base, with the same sign. -/
def Comparable (S : Set (Space (n + 1))) : Prop :=
  ∃ τ : Space n → ℝ, R n τ ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ z ∈ S,
    κ ≤ z (Fin.last n) / τ (Fin.init z) ∧ z (Fin.last n) / τ (Fin.init z) ≤ κ⁻¹

/-- Conditions `c y ≤ g(x)` with a constant `c` are sign-defined. -/
theorem rset_const_mul_le (hB : ReducedAlgebra (R n)) (c : ℝ) {g : Space n → ℝ} (hg : R n g) :
    RSet (R (n + 1)) {z : Space (n + 1) | c * z (Fin.last n) ≤ g (Fin.init z)} := by
  by_cases hc : c = 0
  · refine (rset_succ_base hB (RSet.le hB (hB.const 0) hg)).congr ?_
    ext z; simp [hc]
  · refine (rset_aff_lt hB (hB.const 0) (hB.const c) (fun _ => hc) hg).compl.congr ?_
    ext z; simp

/-- Conditions `g(x) ≤ c y` with a constant `c` are sign-defined. -/
theorem rset_le_const_mul (hB : ReducedAlgebra (R n)) (c : ℝ) {g : Space n → ℝ} (hg : R n g) :
    RSet (R (n + 1)) {z : Space (n + 1) | g (Fin.init z) ≤ c * z (Fin.last n)} := by
  refine (rset_const_mul_le hB (-c) (hB.neg hg)).congr ?_
  ext z; simp only [mem_setOf_eq, neg_mul]; constructor <;> intro h <;> linarith

/-- Preimages of closed boxes under the evaluation map of Proposition 1 are
sign-defined. Source: refs/lion-rolin-1997-aif-1583.txt:325–335 (propriété 3). -/
theorem rset_prop1_box (hB : ReducedAlgebra (R n))
    {C : Set (Space (n + 1))} (hC : RSet (R (n + 1)) C)
    {N : ℕ} {φ : Fin N → Space n → ℝ} (hφ : ∀ i, R n (φ i)) {b : Space n → ℝ} (hb : R n b)
    (l r : Fin (N + 2) → ℝ) :
    RSet (R (n + 1)) (C ∩ prop1Args φ b ⁻¹' cBox l r) := by
  classical
  have hbase : RSet (R n) {x : Space n | ∀ i : Fin N,
      l (Fin.castSucc (Fin.castSucc i)) ≤ φ i x ∧ φ i x ≤ r (Fin.castSucc (Fin.castSucc i))} := by
    refine (RSet.iInter (fun i => (RSet.le hB (hB.const (l (Fin.castSucc (Fin.castSucc i))))
      (hφ i)).inter (RSet.le hB (hφ i) (hB.const (r (Fin.castSucc (Fin.castSucc i))))))).congr ?_
    ext x
    simp [mem_iInter]
  set ly := l (Fin.castSucc (Fin.last N))
  set ry := r (Fin.castSucc (Fin.last N))
  set lw := l (Fin.last (N + 1))
  set rw := r (Fin.last (N + 1))
  have hy : RSet (R (n + 1)) {z : Space (n + 1) | ly ≤ z (Fin.last n) ∧ z (Fin.last n) ≤ ry} :=
    ((rset_succ_last_lt hB (hB.const ly)).compl.inter (rset_succ_lt_last hB (hB.const ry)).compl).congr
      (by ext; simp)
  have hpos : RSet (R (n + 1)) {z : Space (n + 1) | 0 < z (Fin.last n)} :=
    (rset_succ_lt_last hB (hB.const 0)).congr (by ext; simp)
  have hneg : RSet (R (n + 1)) {z : Space (n + 1) | z (Fin.last n) < 0} :=
    (rset_succ_last_lt hB (hB.const 0)).congr (by ext; simp)
  have hzero : RSet (R (n + 1)) {z : Space (n + 1) | z (Fin.last n) = 0} :=
    (rset_succ_last_eq hB (hB.const 0)).congr (by ext; simp)
  -- the quotient condition, by the sign of `y`
  have hw : RSet (R (n + 1)) {z : Space (n + 1) |
      lw ≤ b (Fin.init z) / z (Fin.last n) ∧ b (Fin.init z) / z (Fin.last n) ≤ rw} := by
    have h1 := (hpos.inter (rset_const_mul_le hB lw hb)).inter (rset_le_const_mul hB rw hb)
    have h2 := (hneg.inter (rset_le_const_mul hB lw hb)).inter (rset_const_mul_le hB rw hb)
    have h3 : RSet (R (n + 1)) (if lw ≤ 0 ∧ 0 ≤ rw then {z : Space (n + 1) | z (Fin.last n) = 0}
        else ∅) := by
      split_ifs
      · exact hzero
      · exact RSet.empty'
    refine ((h1.union h2).union h3).congr ?_
    ext z
    simp only [mem_union, mem_inter_iff, mem_setOf_eq]
    rcases lt_trichotomy (z (Fin.last n)) 0 with h | h | h
    · rw [le_div_iff_of_neg h, div_le_iff_of_neg h]
      have : ¬ (0 < z (Fin.last n)) := not_lt.mpr h.le
      have hne : z (Fin.last n) ≠ 0 := h.ne
      split_ifs <;> simp [this, h, hne, mul_comm, and_comm]
    · rw [h, div_zero]
      split_ifs with hlr <;> simp [hlr]
      · tauto
    · rw [le_div_iff₀ h, div_le_iff₀ h]
      have : ¬ (z (Fin.last n) < 0) := not_lt.mpr h.le
      have hne : z (Fin.last n) ≠ 0 := h.ne'
      split_ifs <;> simp [this, h, hne, mul_comm]
  refine (hC.inter (((rset_succ_base hB hbase).inter hy).inter hw)).congr ?_
  ext z
  simp only [mem_inter_iff, mem_preimage, cBox, mem_setOf_eq, prop1Args, unsnoc2]
  constructor
  · rintro ⟨hz, ⟨hb', h1, h2⟩, h3, h4⟩
    refine ⟨hz, fun j => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.snoc_last]; exact ⟨h3, h4⟩
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact ⟨h1, h2⟩
      · simp only [Fin.snoc_castSucc]; exact hb' i
  · rintro ⟨hz, h⟩
    refine ⟨hz, ⟨fun i => by simpa using h (Fin.castSucc (Fin.castSucc i)), by
      simpa using (h (Fin.castSucc (Fin.last N))).1, by
      simpa using (h (Fin.castSucc (Fin.last N))).2⟩, by simpa using (h (Fin.last (N + 1))).1,
      by simpa using (h (Fin.last (N + 1))).2⟩

/-- Where the last coordinate is comparable to a nonzero reduced function `τ`,
the substitution `y = τ s` turns the function into an analytic function of
bounded base functions and `s`, bounded away from zero: Proposition 2 in `s`
and the affine change of variables.
Source: refs/lion-rolin-1997-aif-1583.txt:747–770 (§1.7, premier cas) and 776–790
(`θ₁` équivalente à `y`). -/
theorem prop1_comparable (hA : AClaim n) (hB : ReducedAlgebra (R n))
    {C : Set (Space (n + 1))} (hC : RSet (R (n + 1)) C) (hcomp : Comparable C)
    {N : ℕ} {φ : Fin N → Space n → ℝ} (hφ : ∀ i, R n (φ i))
    {b : Space n → ℝ} (hb : R n b)
    (hbdd : Bornology.IsBounded (prop1Args φ b '' C))
    {F : Space (N + 2) → ℝ} {O : Set (Space (N + 2))} (hO : IsOpen O)
    (hF : AnalyticOnNhd ℝ F O) (hcl : closure (prop1Args φ b '' C) ⊆ O) :
    ReducedOn C (fun z => F (prop1Args φ b z)) := by
  classical
  obtain ⟨τ, hτ, κ, hκ, hcomp⟩ := hcomp
  obtain ⟨τ', hτ', hτ'0, hτ'eq⟩ := hB.exists_ne_modify hτ
  have hτC : ∀ z ∈ C, τ (Fin.init z) ≠ 0 := fun z hz h => by
    have := (hcomp z hz).1
    rw [h, div_zero] at this
    linarith
  have hτ'C : ∀ z ∈ C, τ' (Fin.init z) = τ (Fin.init z) := fun z hz => hτ'eq _ (hτC z hz)
  set S' := affMap (fun _ => 0) τ' ⁻¹' C with hS'def
  have hS' : RSet (R (n + 1)) S' := rset_affMap_preimage hB (hB.const 0) hτ' hτ'0 hC
  let β : Space n → ℝ := fun x => b x * (τ' x)⁻¹
  have hβ : R n β := hB.mul _ _ hb (hB.inv _ hτ' hτ'0)
  let φ₃ : Fin (N + 2) → Space n → ℝ := Fin.append φ ![τ', β]
  have hφ₃ (i : Fin (N + 2)) : R n (φ₃ i) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [φ₃] using hφ i
    · fin_cases i
      · simpa [φ₃] using hτ'
      · simpa [φ₃] using hβ
  -- the analytic function of the new variable `s = y / τ`
  let Φ : Space (N + 2 + 1) → Space (N + 2) := fun v =>
    unsnoc2 (fun i => v (Fin.castSucc (Fin.castAdd 2 i)))
      (v (Fin.castSucc (Fin.natAdd N 0)) * v (Fin.last _))
      (v (Fin.castSucc (Fin.natAdd N 1)) / v (Fin.last _))
  have hΦa : ∀ v : Space (N + 2 + 1), v (Fin.last _) ≠ 0 → AnalyticAt ℝ Φ v := by
    intro v hv
    apply AnalyticAt.pi
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Φ, unsnoc2, Fin.snoc_last]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 2 + 1) => ℝ)
        _).analyticAt v).div ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (N + 2 + 1) => ℝ) _).analyticAt v) hv
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Φ, unsnoc2, Fin.snoc_castSucc, Fin.snoc_last]
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 2 + 1) => ℝ)
          _).analyticAt v).mul ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (N + 2 + 1) => ℝ) _).analyticAt v)
      · simp only [Φ, unsnoc2, Fin.snoc_castSucc]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 2 + 1) => ℝ)
          _).analyticAt v
  have hev (z : Space (n + 1)) : Φ (prop2Args φ₃ z) = unsnoc2 (fun i => φ i (Fin.init z))
      (τ' (Fin.init z) * z (Fin.last n)) (β (Fin.init z) / z (Fin.last n)) := by
    simp only [Φ, prop2Args, Fin.snoc_castSucc, Fin.snoc_last, φ₃, Fin.append_left,
      Fin.append_right]
    rfl
  have hΦψ (z : Space (n + 1)) (hz : affMap (fun _ => 0) τ' z ∈ C) :
      Φ (prop2Args φ₃ z) = prop1Args φ b (affMap (fun _ => 0) τ' z) := by
    rw [hev]
    simp only [prop1Args, affMap_init, affMap_last, zero_add, β]
    congr 1
    have h1 := hτ'0 (Fin.init z)
    by_cases h2 : z (Fin.last n) = 0
    · simp [h2]
    · field_simp
  let W : Set (Space (N + 2 + 1)) := {v | κ / 2 < v (Fin.last _)}
  have hWo : IsOpen W := isOpen_lt continuous_const (continuous_apply _)
  have hW0 : ∀ v ∈ W, v (Fin.last _) ≠ 0 := fun v hv h => by
    simp only [W, mem_setOf_eq, h] at hv; linarith
  have hΦc : ContinuousOn Φ W := fun v hv => (hΦa v (hW0 v hv)).continuousAt.continuousWithinAt
  let O₃ := W ∩ Φ ⁻¹' O
  have hO₃ : IsOpen O₃ := hΦc.isOpen_inter_preimage hWo hO
  have hF₃ : AnalyticOnNhd ℝ (fun v => F (Φ v)) O₃ := fun v hv =>
    AnalyticAt.comp (g := F) (f := Φ) (hF _ hv.2) (hΦa v (hW0 v hv.1))
  -- the comparison on `S'`
  have hsS : ∀ z ∈ S', κ ≤ z (Fin.last n) ∧ z (Fin.last n) ≤ κ⁻¹ := by
    intro z hz
    have h := hcomp _ hz
    have h' := hτ'C _ hz
    have h'' := hτC _ hz
    simp only [affMap_init, affMap_last, zero_add] at h h' h''
    rw [h'] at h
    rwa [mul_div_cancel_left₀ _ h''] at h
  obtain ⟨K, hK⟩ := coord_bound hbdd
  have hbdd₃ : Bornology.IsBounded (prop2Args φ₃ '' S') := by
    refine isBounded_of_coord (|K| + |K| / κ + |K| * κ⁻¹ + κ⁻¹) ?_
    rintro _ ⟨z, hz, rfl⟩ j
    have hKz := hK _ (mem_image_of_mem _ hz)
    have hs := hsS z hz
    have hspos : 0 < z (Fin.last n) := lt_of_lt_of_le hκ hs.1
    have hy : |τ' (Fin.init z) * z (Fin.last n)| ≤ K := by
      simpa [prop1Args, unsnoc2, affMap] using hKz (Fin.castSucc (Fin.last N))
    have hw : |b (Fin.init z) / (τ' (Fin.init z) * z (Fin.last n))| ≤ K := by
      simpa [prop1Args, unsnoc2, affMap] using hKz (Fin.last (N + 1))
    have hK0 : 0 ≤ K := le_trans (abs_nonneg _) hy
    have hκinv : 0 < κ⁻¹ := inv_pos.mpr hκ
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [prop2Args, Fin.snoc_last]
      rw [abs_of_pos hspos]
      have : 0 ≤ |K| / κ := div_nonneg (abs_nonneg _) hκ.le
      nlinarith [abs_nonneg K, mul_nonneg (abs_nonneg K) hκinv.le]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [prop2Args, Fin.snoc_castSucc, φ₃, Fin.append_left]
        have := hKz (Fin.castSucc (Fin.castSucc i))
        simp only [prop1Args, unsnoc2, Fin.snoc_castSucc, affMap_init] at this
        have : 0 ≤ |K| / κ := div_nonneg (abs_nonneg _) hκ.le
        nlinarith [le_abs_self K, mul_nonneg (abs_nonneg K) hκinv.le]
      · fin_cases i
        · show |prop2Args φ₃ z (Fin.castSucc (Fin.natAdd N 0))| ≤ _
          simp only [prop2Args, Fin.snoc_castSucc, φ₃, Fin.append_right]
          show |τ' (Fin.init z)| ≤ _
          have h1 : |τ' (Fin.init z)| * κ ≤ K := by
            rw [abs_mul, abs_of_pos hspos] at hy
            nlinarith [abs_nonneg (τ' (Fin.init z))]
          have h2 : |τ' (Fin.init z)| ≤ |K| / κ := by
            rw [le_div_iff₀ hκ]; linarith [le_abs_self K]
          nlinarith [abs_nonneg K, mul_nonneg (abs_nonneg K) hκinv.le]
        · show |prop2Args φ₃ z (Fin.castSucc (Fin.natAdd N 1))| ≤ _
          simp only [prop2Args, Fin.snoc_castSucc, φ₃, Fin.append_right]
          show |β (Fin.init z)| ≤ _
          have h1 : β (Fin.init z) = b (Fin.init z) / (τ' (Fin.init z) * z (Fin.last n)) *
              z (Fin.last n) := by
            simp only [β]; field_simp [hτ'0 (Fin.init z)]
          rw [h1, abs_mul, abs_of_pos hspos]
          have := mul_le_mul hw hs.2 hspos.le hK0
          have : 0 ≤ |K| / κ := div_nonneg (abs_nonneg _) hκ.le
          nlinarith [le_abs_self K, abs_nonneg K, mul_le_mul_of_nonneg_right (le_abs_self K)
            hκinv.le]
  have hcl₃ : closure (prop2Args φ₃ '' S') ⊆ O₃ := by
    intro v hv
    have hvκ : κ ≤ v (Fin.last _) := by
      have hcl : IsClosed {w : Space (N + 2 + 1) | κ ≤ w (Fin.last _)} :=
        isClosed_le continuous_const (continuous_apply _)
      refine closure_minimal ?_ hcl hv
      rintro _ ⟨z, hz, rfl⟩
      simpa [prop2Args] using (hsS z hz).1
    have hvW : v ∈ W := by show κ / 2 < _; linarith
    refine ⟨hvW, hcl ?_⟩
    have := ((hΦa v (hW0 v hvW)).continuousAt.continuousWithinAt
      (s := prop2Args φ₃ '' S')).mem_closure_image hv
    refine closure_mono ?_ this
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [hΦψ z hz]
    exact mem_image_of_mem _ hz
  have h1 := (prop2_reduced hA hB hS' hφ₃ hbdd₃ hO₃ hF₃ hcl₃).reducedOn
  have ht : R n (fun x => (τ' x)⁻¹) := hB.inv _ hτ' hτ'0
  have h2 := h1.comp_affMap hB (hB.const 0) ht (fun x => inv_ne_zero (hτ'0 x))
  have haff (z : Space (n + 1)) : affMap (fun _ => 0) τ' (affMap (fun _ => 0)
      (fun x => (τ' x)⁻¹) z) = z := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [affMap_last, affMap_init, zero_add]
      field_simp [hτ'0 (Fin.init z)]
    · simp [affMap, Fin.init]
  refine (h2.mono (fun z hz => show affMap (fun _ => 0) τ' (affMap _ _ z) ∈ C by
    rw [haff]; exact hz)).congr hC (fun z hz => ?_)
  show F (Φ (prop2Args φ₃ (affMap (fun _ => 0) (fun x => (τ' x)⁻¹) z))) = _
  rw [hΦψ _ (by rw [haff]; exact hz), haff]

/-- Where the last coordinate stays away from zero, `b / y` is analytic in
`(b, y)`: Proposition 2 with the base functions `φ, b`.
Source: refs/lion-rolin-1997-aif-1583.txt:747–770 (§1.7). -/
theorem prop1_away (hA : AClaim n) (hB : ReducedAlgebra (R n))
    {C : Set (Space (n + 1))} (hC : RSet (R (n + 1)) C)
    {N : ℕ} {φ : Fin N → Space n → ℝ} (hφ : ∀ i, R n (φ i))
    {b : Space n → ℝ} (hb : R n b)
    (hbdd : Bornology.IsBounded (prop1Args φ b '' C))
    {F : Space (N + 2) → ℝ} {O : Set (Space (N + 2))} (hO : IsOpen O)
    (hF : AnalyticOnNhd ℝ F O) (hcl : closure (prop1Args φ b '' C) ⊆ O)
    {ε : ℝ} (hε : 0 < ε) (hy : ∀ z ∈ C, ε ≤ |z (Fin.last n)|) :
    ReducedOn C (fun z => F (prop1Args φ b z)) := by
  classical
  let φ₂ : Fin (N + 1) → Space n → ℝ := Fin.snoc (α := fun _ => Space n → ℝ) φ b
  have hφ₂ (i : Fin (N + 1)) : R n (φ₂ i) := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa [φ₂] using hb
    · simpa [φ₂] using hφ i
  let Φ : Space (N + 1 + 1) → Space (N + 2) := fun w =>
    unsnoc2 (Fin.init (Fin.init w)) (w (Fin.last _)) (Fin.init w (Fin.last _) / w (Fin.last _))
  have hΦa : ∀ w : Space (N + 1 + 1), w (Fin.last _) ≠ 0 → AnalyticAt ℝ Φ w := by
    intro w hw
    apply AnalyticAt.pi
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Φ, unsnoc2, Fin.snoc_last, Fin.init]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1 + 1) => ℝ)
        _).analyticAt w).div ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (N + 1 + 1) => ℝ) _).analyticAt w) hw
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Φ, unsnoc2, Fin.snoc_castSucc, Fin.snoc_last]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1 + 1) => ℝ)
          _).analyticAt w
      · simp only [Φ, unsnoc2, Fin.snoc_castSucc, Fin.init]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1 + 1) => ℝ)
          _).analyticAt w
  have hΦψ (z : Space (n + 1)) : Φ (prop2Args φ₂ z) = prop1Args φ b z := by
    simp only [Φ, prop2Args, prop1Args, Fin.init_snoc, Fin.snoc_last, φ₂]
    congr 1
    funext i
    simp only [Fin.init, Fin.snoc_castSucc]
  let W : Set (Space (N + 1 + 1)) := {w | ε / 2 < |w (Fin.last _)|}
  have hWo : IsOpen W := isOpen_lt continuous_const (continuous_apply _).abs
  have hW0 : ∀ w ∈ W, w (Fin.last _) ≠ 0 := fun w hw h => by
    simp only [W, mem_setOf_eq, h, abs_zero] at hw; linarith
  have hΦc : ContinuousOn Φ W := fun w hw => (hΦa w (hW0 w hw)).continuousAt.continuousWithinAt
  let O₂ := W ∩ Φ ⁻¹' O
  have hO₂ : IsOpen O₂ := hΦc.isOpen_inter_preimage hWo hO
  have hF₂ : AnalyticOnNhd ℝ (fun w => F (Φ w)) O₂ := fun w hw =>
    AnalyticAt.comp (g := F) (f := Φ) (hF _ hw.2) (hΦa w (hW0 w hw.1))
  obtain ⟨K, hK⟩ := coord_bound hbdd
  have hbdd₂ : Bornology.IsBounded (prop2Args φ₂ '' C) := by
    refine isBounded_of_coord (|K| + |K| * |K|) ?_
    rintro _ ⟨z, hz, rfl⟩ j
    have hKz := hK _ (mem_image_of_mem _ hz)
    have hy' : |z (Fin.last n)| ≤ K := by
      simpa [prop1Args, unsnoc2] using hKz (Fin.castSucc (Fin.last N))
    have hw' : |b (Fin.init z) / z (Fin.last n)| ≤ K := by
      simpa [prop1Args, unsnoc2] using hKz (Fin.last (N + 1))
    have hK0 : 0 ≤ K := le_trans (abs_nonneg _) hy'
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [prop2Args, Fin.snoc_last]
      linarith [mul_nonneg (abs_nonneg K) (abs_nonneg K), le_abs_self K]
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [prop2Args, Fin.snoc_castSucc, φ₂, Fin.snoc_last]
        have hyne : z (Fin.last n) ≠ 0 := fun h => by
          have := hy z hz; rw [h, abs_zero] at this; linarith
        have : b (Fin.init z) = b (Fin.init z) / z (Fin.last n) * z (Fin.last n) := by
          field_simp
        rw [this, abs_mul]
        have := mul_le_mul hw' hy' (abs_nonneg _) hK0
        rw [abs_of_nonneg hK0]
        linarith [abs_nonneg K]
      · simp only [prop2Args, Fin.snoc_castSucc, φ₂]
        have := hKz (Fin.castSucc (Fin.castSucc i))
        simp only [prop1Args, unsnoc2, Fin.snoc_castSucc] at this
        linarith [mul_nonneg (abs_nonneg K) (abs_nonneg K), le_abs_self K]
  have hcl₂ : closure (prop2Args φ₂ '' C) ⊆ O₂ := by
    intro w hw
    have hwW : ε ≤ |w (Fin.last _)| := by
      have hcl : IsClosed {v : Space (N + 1 + 1) | ε ≤ |v (Fin.last _)|} :=
        isClosed_le continuous_const (continuous_apply _).abs
      refine closure_minimal ?_ hcl hw
      rintro _ ⟨z, hz, rfl⟩
      simpa [prop2Args] using hy z hz
    have hwW' : w ∈ W := by show ε / 2 < _; linarith
    refine ⟨hwW', hcl ?_⟩
    have := ((hΦa w (hW0 w hwW')).continuousAt.continuousWithinAt
      (s := prop2Args φ₂ '' C)).mem_closure_image hw
    refine closure_mono ?_ this
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [hΦψ]
    exact mem_image_of_mem _ hz
  refine ((prop2_reduced hA hB hC hφ₂ hbdd₂ hO₂ hF₂ hcl₂).reducedOn).congr hC (fun z _ => ?_)
  simp only [hΦψ]

/-- A writing with nonnegative exponent is, on finitely many sign-defined
pieces, either on a comparable set or rewritten around the center zero with a
nonnegative exponent (the two-center regions for the centers `θ` and `0`).
Source: refs/lion-rolin-1997-aif-1583.txt:260–275 (propriété 2) and 776–790. -/
theorem zero_or_comparable (hB : ReducedAlgebra (R n))
    {T : Set (Space (n + 1))} (hT : RSet (R (n + 1)) T)
    {h : Space (n + 1) → ℝ} (W : Writing (R n) T h) (hW : 0 ≤ W.r) :
    ∃ (k : ℕ) (E : Fin k → Set (Space (n + 1))), (∀ l, RSet (R (n + 1)) (E l)) ∧
      (∀ l, E l ⊆ T) ∧ (∀ z ∈ T, ∃ l, z ∈ E l) ∧ ∀ l,
        Comparable (E l) ∨ ∃ W' : Writing (R n) (E l) h, W'.θ = (fun _ => 0) ∧ 0 ≤ W'.r := by
  classical
  have h₁ : R n (fun _ => (0 : ℝ)) := hB.const 0
  have h₂ := W.hθ
  let e := Fintype.equivFin RegionKind
  refine ⟨Fintype.card RegionKind, fun l => T ∩ region (fun _ => 0) W.θ (e.symm l),
    fun l => hT.inter (rset_region hB h₁ h₂ _), fun l => inter_subset_left, fun z hz => ?_,
    fun l => ?_⟩
  · obtain ⟨κ, hκ⟩ := exists_region (fun _ => (0 : ℝ)) W.θ z
    exact ⟨e κ, hz, by rw [Equiv.symm_apply_apply]; exact hκ⟩
  suffices H : ∀ κ, Comparable (T ∩ region (fun _ => 0) W.θ κ) ∨
      ∃ W' : Writing (R n) (T ∩ region (fun _ => 0) W.θ κ) h, W'.θ = (fun _ => 0) ∧ 0 ≤ W'.r from
    H (e.symm l)
  intro κ
  have hsub : T ∩ region (fun _ => 0) W.θ κ ⊆ T := inter_subset_left
  rcases κ with _ | _ | _ | ⟨s₀, s₁⟩ | ⟨s₀, s₁, s₃⟩ | ⟨s₀, s₃⟩
  · -- the graph of the center zero
    have hg : ∀ z ∈ T ∩ region (fun _ => 0) W.θ (Sum.inl ()),
        z (Fin.last n) = (fun _ => (0 : ℝ)) (Fin.init z) := fun z hz => hz.2
    exact Or.inr ⟨(W.restrict hsub).collapse hB h₁ hg h₁, rfl, le_rfl⟩
  · -- the graph of the old center
    have hg : ∀ z ∈ T ∩ region (fun _ => 0) W.θ (Sum.inr (Sum.inl ())),
        z (Fin.last n) = W.θ (Fin.init z) := fun z hz => hz.2
    exact Or.inr ⟨(W.restrict hsub).collapse hB h₂ hg h₁, rfl, le_rfl⟩
  · -- the old center vanishes
    let hF : DistFactor (R n) (T ∩ region (fun _ => 0) W.θ (Sum.inr (Sum.inr (Sum.inl ()))))
        (fun z => dist₁ (W.restrict hsub).θ z) (fun _ => 0) :=
      DistFactor.ofEq hB (fun z hz => by
        show |z (Fin.last n) - W.θ (Fin.init z)| = |z (Fin.last n) - 0|
        rw [← hz.2.1])
    refine Or.inr ⟨(W.restrict hsub).recenter hB h₁ hF (fun z hz => hz.2.2), rfl, ?_⟩
    show 0 ≤ W.r * 1
    linarith
  · -- near zero
    obtain ⟨F, hFs⟩ := factor_near hB h₁ h₂ s₀ s₁
    let hF := (F.restrict (inter_subset_right (s := T))).congr
      (d' := fun z => dist₁ (W.restrict hsub).θ z) (fun z _ => rfl)
    refine Or.inr ⟨(W.restrict hsub).recenter hB h₁ hF
      (fun z hz => (side_sign hz.2.1.2).2), rfl, ?_⟩
    show 0 ≤ W.r * F.s
    exact mul_nonneg hW hFs
  · -- away from both centers
    obtain ⟨F, hFs⟩ := factor_far hB h₁ h₂ s₀ s₁ s₃
    let hF := (F.restrict (inter_subset_right (s := T))).congr
      (d' := fun z => dist₁ (W.restrict hsub).θ z) (fun z _ => rfl)
    refine Or.inr ⟨(W.restrict hsub).recenter hB h₁ hF
      (fun z hz => (side_sign hz.2.1.1.1.2).2), rfl, ?_⟩
    show 0 ≤ W.r * F.s
    exact mul_nonneg hW hFs
  · -- near the old center: comparable to it
    refine Or.inl ⟨W.θ, h₂, 1 / 2, by norm_num, fun z hz => ?_⟩
    obtain ⟨⟨hb, _⟩, hn⟩ := hz.2
    obtain ⟨_, hbpos⟩ := base_sign hb
    simp only [mem_setOf_eq, zero_sub, abs_neg] at hn hbpos
    have hθ0 : W.θ (Fin.init z) ≠ 0 := abs_pos.mp hbpos
    have key : |z (Fin.last n) / W.θ (Fin.init z) - 1| < 1 / 2 := by
      rw [div_sub_one hθ0, abs_div, div_lt_iff₀ hbpos]
      linarith
    rw [abs_lt] at key
    constructor <;> norm_num <;> linarith [key.1, key.2]

/-- The inversion `(x, y) ↦ (x, b x / y)`. -/
noncomputable def invMap (b : Space n → ℝ) (z : Space (n + 1)) : Space (n + 1) :=
  Fin.snoc (Fin.init z) (b (Fin.init z) / z (Fin.last n))

/-- Conditions `φ(x) y < b(x)` are sign-defined. -/
theorem rset_mul_last_lt (hB : ReducedAlgebra (R n)) {φ b : Space n → ℝ} (hφ : R n φ)
    (hb : R n b) :
    RSet (R (n + 1)) {z : Space (n + 1) | φ (Fin.init z) * z (Fin.last n) < b (Fin.init z)} := by
  classical
  obtain ⟨φ', hφ', hφ'0, hφ'eq⟩ := hB.exists_ne_modify hφ
  have hq : R n (fun x => b x * (φ' x)⁻¹) := hB.mul _ _ hb (hB.inv _ hφ' hφ'0)
  have h1 := (rset_succ_base hB (RSet.pos hφ)).inter (rset_succ_last_lt hB hq)
  have h2 := (rset_succ_base hB (RSet.neg hφ)).inter (rset_succ_lt_last hB hq)
  have h3 := (rset_succ_base hB (RSet.zero hφ)).inter (rset_succ_base hB (RSet.pos hb))
  refine ((h1.union h2).union h3).congr ?_
  ext z
  simp only [mem_union, mem_inter_iff, mem_setOf_eq]
  set x := Fin.init z
  set y := z (Fin.last n)
  rcases lt_trichotomy (φ x) 0 with h | h | h
  · rw [hφ'eq x h.ne, ← div_eq_mul_inv, div_lt_iff_of_neg h]
    have : ¬ 0 < φ x := not_lt.mpr h.le
    simp [this, h, h.ne, mul_comm]
  · simp [h]
  · rw [hφ'eq x h.ne', ← div_eq_mul_inv, lt_div_iff₀ h]
    have : ¬ φ x < 0 := not_lt.mpr h.le
    simp [this, h, h.ne', mul_comm]

/-- Conditions `b(x) < φ(x) y` are sign-defined. -/
theorem rset_lt_mul_last (hB : ReducedAlgebra (R n)) {φ b : Space n → ℝ} (hφ : R n φ)
    (hb : R n b) :
    RSet (R (n + 1)) {z : Space (n + 1) | b (Fin.init z) < φ (Fin.init z) * z (Fin.last n)} := by
  refine (rset_mul_last_lt hB (hB.neg hφ) (hB.neg hb)).congr ?_
  ext z; simp only [mem_setOf_eq, neg_mul]; constructor <;> intro h <;> linarith

/-- The inversion conditions `φ(x) < b(x) / y`, `b(x) / y < φ(x)`, `b(x) / y = φ(x)` on `y ≠ 0`. -/
theorem rset_inv_lt (hB : ReducedAlgebra (R n)) {φ b : Space n → ℝ} (hφ : R n φ) (hb : R n b) :
    RSet (R (n + 1)) {z : Space (n + 1) | z (Fin.last n) ≠ 0 ∧
      φ (Fin.init z) < b (Fin.init z) / z (Fin.last n)} := by
  have hpos : RSet (R (n + 1)) {z : Space (n + 1) | 0 < z (Fin.last n)} :=
    (rset_succ_lt_last hB (hB.const 0)).congr (by ext; simp)
  have hneg : RSet (R (n + 1)) {z : Space (n + 1) | z (Fin.last n) < 0} :=
    (rset_succ_last_lt hB (hB.const 0)).congr (by ext; simp)
  refine ((hpos.inter (rset_mul_last_lt hB hφ hb)).union
    (hneg.inter (rset_lt_mul_last hB hφ hb))).congr ?_
  ext z
  simp only [mem_union, mem_inter_iff, mem_setOf_eq]
  rcases lt_trichotomy (z (Fin.last n)) 0 with h | h | h
  · rw [lt_div_iff_of_neg h]
    simp [h, h.ne, not_lt.mpr h.le]
  · simp [h]
  · rw [lt_div_iff₀ h]
    simp [h, h.ne', not_lt.mpr h.le]

theorem rset_inv_gt (hB : ReducedAlgebra (R n)) {φ b : Space n → ℝ} (hφ : R n φ) (hb : R n b) :
    RSet (R (n + 1)) {z : Space (n + 1) | z (Fin.last n) ≠ 0 ∧
      b (Fin.init z) / z (Fin.last n) < φ (Fin.init z)} := by
  refine (rset_inv_lt hB (hB.neg hφ) (hB.neg hb)).congr ?_
  ext z
  simp only [mem_setOf_eq, neg_div]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

theorem rset_inv_eq (hB : ReducedAlgebra (R n)) {φ b : Space n → ℝ} (hφ : R n φ) (hb : R n b) :
    RSet (R (n + 1)) {z : Space (n + 1) | z (Fin.last n) ≠ 0 ∧
      b (Fin.init z) / z (Fin.last n) = φ (Fin.init z)} := by
  have hne : RSet (R (n + 1)) {z : Space (n + 1) | z (Fin.last n) ≠ 0} :=
    (rset_succ_last_eq hB (hB.const 0)).compl.congr (by ext; simp)
  refine ((hne.inter (rset_inv_lt hB hφ hb).compl).inter (rset_inv_gt hB hφ hb).compl).congr ?_
  ext z
  simp only [mem_inter_iff, mem_compl_iff, mem_setOf_eq, not_and, not_lt]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨h0, le_antisymm (h1 h0) (h2 h0)⟩
  · rintro ⟨h0, h1⟩; exact ⟨⟨h0, fun _ => h1.le⟩, fun _ => h1.ge⟩

/-- Preimages of sign-defined sets under the inversion are sign-defined on
`y ≠ 0`. -/
theorem rset_invMap_preimage (hB : ReducedAlgebra (R n)) {b : Space n → ℝ} (hb : R n b)
    {T : Set (Space (n + 1))} (hT : RSet (R (n + 1)) T) :
    RSet (R (n + 1)) ({z | z (Fin.last n) ≠ 0} ∩ invMap b ⁻¹' T) := by
  obtain ⟨m, D, hD, rfl⟩ := exists_rcyl_union hB hT
  have hne : RSet (R (n + 1)) {z : Space (n + 1) | z (Fin.last n) ≠ 0} :=
    (rset_succ_last_eq hB (hB.const 0)).compl.congr (by ext; simp)
  have hpiece (j : Fin m) : RSet (R (n + 1)) ({z | z (Fin.last n) ≠ 0} ∩ invMap b ⁻¹' D j) := by
    obtain ⟨B, hBs, h⟩ := hD j
    have hBl := rset_succ_base hB hBs
    rcases h with h | ⟨φ, hφ, h⟩ | ⟨φ, hφ, h⟩ | ⟨ψ, hψ, h⟩ | ⟨φ, ψ, hφ, hψ, _, h⟩ <;> rw [h]
    · exact (hne.inter hBl).congr (by ext z; simp [invMap])
    · exact (hBl.inter (rset_inv_eq hB hφ hb)).congr (by ext z; simp [invMap]; tauto)
    · exact (hBl.inter (rset_inv_lt hB hφ hb)).congr (by ext z; simp [invMap]; tauto)
    · exact (hBl.inter (rset_inv_gt hB hψ hb)).congr (by ext z; simp [invMap]; tauto)
    · exact ((hBl.inter (rset_inv_lt hB hφ hb)).inter (rset_inv_gt hB hψ hb)).congr
        (by ext z; simp [invMap]; tauto)
  refine (RSet.iUnion hpiece).congr ?_
  ext z
  simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_setOf_eq]
  constructor
  · rintro ⟨j, h1, h2⟩; exact ⟨h1, j, h2⟩
  · rintro ⟨h1, j, h2⟩; exact ⟨j, h1, h2⟩

/-- A writing around the center zero pulls back along the inversion, on one
side of `y = 0`, to a writing around zero: `|b / y| ^ r = |b| ^ r |y| ^ (-r)` and
similarly for the monomial arguments. -/
theorem Writing.invPullback (hB : ReducedAlgebra (R n)) {b : Space n → ℝ} (hb : R n b)
    {T : Set (Space (n + 1))} {h : Space (n + 1) → ℝ} (W : Writing (R n) T h)
    (hθ : W.θ = fun _ => 0) {S : Set (Space (n + 1))}
    (hS : (∀ z ∈ S, 0 < z (Fin.last n)) ∨ (∀ z ∈ S, z (Fin.last n) < 0))
    (hST : ∀ z ∈ S, invMap b z ∈ T) :
    ∃ W' : Writing (R n) S (fun z => b (Fin.init z) / z (Fin.last n) * h (invMap b z)),
      W'.θ = (fun _ => 0) ∧ W'.r = -1 - W.r := by
  classical
  obtain ⟨ε, hε, hyε⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ z ∈ S, z (Fin.last n) = ε * |z (Fin.last n)| := by
    rcases hS with h | h
    · exact ⟨1, Or.inl rfl, fun z hz => by rw [abs_of_pos (h z hz), one_mul]⟩
    · exact ⟨-1, Or.inr rfl, fun z hz => by rw [abs_of_neg (h z hz)]; ring⟩
  have hy0 : ∀ z ∈ S, z (Fin.last n) ≠ 0 := by
    rcases hS with h | h
    · exact fun z hz => (h z hz).ne'
    · exact fun z hz => (h z hz).ne
  have hdist (z : Space (n + 1)) (hz : z ∈ S) :
      dist₁ W.θ (invMap b z) = |b (Fin.init z)| * |z (Fin.last n)|⁻¹ := by
    rw [hθ]
    simp [dist₁, invMap, abs_div, div_eq_mul_inv]
  have hpowd (z : Space (n + 1)) (hz : z ∈ S) (t : ℝ) :
      dist₁ W.θ (invMap b z) ^ t = |b (Fin.init z)| ^ t * |z (Fin.last n)| ^ (-t) := by
    rw [hdist z hz, Real.mul_rpow (abs_nonneg _) (inv_nonneg.mpr (abs_nonneg _)),
      Real.inv_rpow (abs_nonneg _), Real.rpow_neg (abs_nonneg _)]
  let c' : Fin W.M → Space n → ℝ := fun j x => W.c j x * |b x| ^ ((W.q j : ℚ) : ℝ)
  let q' : Fin W.M → ℚ := fun j => -W.q j
  have hargs (z : Space (n + 1)) (hz : z ∈ S) :
      monoArgs (fun _ => 0) c' q' z = monoArgs W.θ W.c W.q (invMap b z) := by
    funext j
    simp only [monoArgs, c', q']
    rw [hpowd z hz]
    simp [invMap, dist₁, mul_assoc]
  have himg : monoArgs (fun _ => 0) c' q' '' S ⊆ monoArgs W.θ W.c W.q '' T := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hargs z hz]
    exact mem_image_of_mem _ (hST z hz)
  refine ⟨{ θ := fun _ => 0
            A := fun x => ε * b x * |b x| ^ ((W.r : ℚ) : ℝ) * W.A x
            r := -1 - W.r
            M := W.M
            c := c'
            q := q'
            V := W.V
            O := W.O
            hθ := hB.const 0
            hA := hB.mul _ _ (hB.mul _ _ (hB.mul _ _ (hB.const ε) hb) (hB.abs_rpow' hb W.r)) W.hA
            hc := fun j => hB.mul _ _ (W.hc j) (hB.abs_rpow' hb (W.q j))
            hO := W.hO
            hV := W.hV
            hVpos := W.hVpos
            hbdd := W.hbdd.subset himg
            hclosure := (closure_mono himg).trans W.hclosure
            hcenter := Or.inl fun z hz => hy0 z hz
            heq := fun z hz => ?_ }, rfl, rfl⟩
  have hT' := W.heq _ (hST z hz)
  rw [hT', hargs z hz]
  have hd : dist₁ (fun _ => 0) z = |z (Fin.last n)| := by simp [dist₁]
  rw [hd, hpowd z hz, invMap, Fin.init_snoc]
  have hyabs : 0 < |z (Fin.last n)| := abs_pos.mpr (hy0 z hz)
  have h1 : b (Fin.init z) / z (Fin.last n) = ε * b (Fin.init z) * |z (Fin.last n)| ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]
    conv_lhs => rw [hyε z hz]
    rcases hε with rfl | rfl
    · field_simp
    · field_simp
  rw [h1]
  have h2 : |z (Fin.last n)| ^ (((-1 - W.r : ℚ)) : ℝ) =
      |z (Fin.last n)| ^ (-1 : ℝ) * |z (Fin.last n)| ^ (-((W.r : ℚ) : ℝ)) := by
    rw [← Real.rpow_add hyabs]; push_cast; ring_nf
  rw [h2]
  ring

/-- The comparison behind dominance of two monomials with unit factors. -/
theorem dom_ratio {α β t δ r V₁ V₂ k₁ K₂ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (ht : 0 < t)
    (hk₁ : 0 < k₁) (hV₁ : k₁ ≤ V₁) (hV₂ : V₂ ≤ K₂) (hV₂0 : 0 ≤ V₂)
    (h : 2 * K₂ / k₁ * (β / α) ≤ t ^ δ) :
    β * t ^ r * V₂ ≤ α * t ^ (r + δ) * V₁ / 2 := by
  rw [Real.rpow_add ht]
  have hT : 0 < t ^ r := Real.rpow_pos_of_pos ht _
  have hK₂ : 0 ≤ K₂ := le_trans hV₂0 hV₂
  have hX : 0 ≤ 2 * K₂ / k₁ * (β / α) := by positivity
  calc β * t ^ r * V₂ ≤ β * t ^ r * K₂ := by gcongr
    _ = t ^ r * (α * (2 * K₂ / k₁ * (β / α)) * k₁ / 2) := by field_simp
    _ ≤ t ^ r * (α * t ^ δ * V₁ / 2) := by gcongr
    _ = α * (t ^ r * t ^ δ) * V₁ / 2 := by ring

/-- Two writings around the center zero with exponents `r₂ < r₁`: on regions
where one monomial dominates the sum is a unit multiple of it; on the balanced
regions `|y|` is comparable to `(|A₂| / |A₁|) ^ (1 / (r₁ − r₂))`.
Source: refs/lion-rolin-1997-aif-1583.txt:776–800 (§1.7, cas `θ₁ = θ₂ = 0`). -/
theorem sum_center_zero (hB : ReducedAlgebra (R n))
    {T : Set (Space (n + 1))} (hT : RSet (R (n + 1)) T)
    (hne : ∀ z ∈ T, z (Fin.last n) ≠ 0) {g h : Space (n + 1) → ℝ}
    (W₁ : Writing (R n) T g) (W₂ : Writing (R n) T h)
    (h₁ : W₁.θ = fun _ => 0) (h₂ : W₂.θ = fun _ => 0) (hr : W₂.r < W₁.r) :
    ∃ (k : ℕ) (E : Fin k → Set (Space (n + 1))), (∀ l, RSet (R (n + 1)) (E l)) ∧
      (∀ l, E l ⊆ T) ∧ (∀ z ∈ T, ∃ l, z ∈ E l) ∧ ∀ l,
        Comparable (E l) ∨ Nonempty (Writing (R n) (E l) (fun z => g z + h z)) := by
  classical
  obtain ⟨k₁, K₁₀, hk₁, hb₁⟩ := W₁.V_bounds
  obtain ⟨k₂, K₂₀, hk₂, hb₂⟩ := W₂.V_bounds
  set K₁ := max K₁₀ 1 with hK₁def
  set K₂ := max K₂₀ 1 with hK₂def
  have hK₁ : 0 < K₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK₂ : 0 < K₂ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hV₁ : ∀ z ∈ T, k₁ ≤ W₁.V (monoArgs W₁.θ W₁.c W₁.q z) ∧
      W₁.V (monoArgs W₁.θ W₁.c W₁.q z) ≤ K₁ := fun z hz =>
    ⟨(hb₁ z hz).1, le_trans (hb₁ z hz).2 (le_max_left _ _)⟩
  have hV₂ : ∀ z ∈ T, k₂ ≤ W₂.V (monoArgs W₂.θ W₂.c W₂.q z) ∧
      W₂.V (monoArgs W₂.θ W₂.c W₂.q z) ≤ K₂ := fun z hz =>
    ⟨(hb₂ z hz).1, le_trans (hb₂ z hz).2 (le_max_left _ _)⟩
  set δ : ℚ := W₁.r - W₂.r with hδdef
  have hδ : (0 : ℝ) < δ := by have : (0 : ℚ) < δ := sub_pos.mpr hr; exact_mod_cast this
  obtain ⟨a₁, ha₁, ha₁pos, ha₁eq⟩ := hB.exists_pos_modify (hB.abs W₁.hA)
  obtain ⟨a₂, ha₂, ha₂pos, ha₂eq⟩ := hB.exists_pos_modify (hB.abs W₂.hA)
  have hq : R n (fun x => a₂ x / a₁ x) :=
    hB.congr (hB.mul _ _ ha₂ (hB.inv _ ha₁ (fun x => (ha₁pos x).ne'))) (fun x => by ring)
  set ρ : Space n → ℝ := fun x => (a₂ x / a₁ x) ^ ((δ⁻¹ : ℚ) : ℝ) with hρdef
  have hρ : R n ρ := hB.rpow _ hq (fun x => div_pos (ha₂pos x) (ha₁pos x)) _
  have hρpos : ∀ x, 0 < ρ x := fun x => Real.rpow_pos_of_pos (div_pos (ha₂pos x) (ha₁pos x)) _
  have hρδ : ∀ x, ρ x ^ (δ : ℝ) = a₂ x / a₁ x := fun x => by
    simp only [hρdef, Rat.cast_inv]
    exact Real.rpow_inv_rpow (div_pos (ha₂pos x) (ha₁pos x)).le hδ.ne'
  set lam : ℝ := max 1 ((2 * K₂ / k₁) ^ ((δ : ℝ)⁻¹)) with hlamdef
  set mu : ℝ := min 1 ((k₂ / (2 * K₁)) ^ ((δ : ℝ)⁻¹)) with hmudef
  have hlam1 : 1 ≤ lam := le_max_left _ _
  have hmu1 : mu ≤ 1 := min_le_left _ _
  have hmu0 : 0 < mu := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hlamδ : 2 * K₂ / k₁ ≤ lam ^ (δ : ℝ) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _)
      (le_max_right 1 ((2 * K₂ / k₁) ^ ((δ : ℝ)⁻¹))) hδ.le
    rwa [Real.rpow_inv_rpow (by positivity) hδ.ne'] at h1
  have hmuδ : mu ^ (δ : ℝ) ≤ k₂ / (2 * K₁) := by
    have h1 := Real.rpow_le_rpow hmu0.le
      (min_le_right 1 ((k₂ / (2 * K₁)) ^ ((δ : ℝ)⁻¹))) hδ.le
    rwa [Real.rpow_inv_rpow (by positivity) hδ.ne'] at h1
  have hlρ : R n (fun x => lam * ρ x) := hB.mul _ _ (hB.const _) hρ
  have hmρ : R n (fun x => mu * ρ x) := hB.mul _ _ (hB.const _) hρ
  -- the sets
  let Bnz : Set (Space (n + 1)) := {z | W₁.A (Fin.init z) ≠ 0 ∧ W₂.A (Fin.init z) ≠ 0}
  have hBnz : RSet (R (n + 1)) Bnz :=
    ((rset_succ_base hB (RSet.zero W₁.hA)).compl.inter
      (rset_succ_base hB (RSet.zero W₂.hA)).compl).congr (by ext z; simp [Bnz])
  have hlo : RSet (R (n + 1)) {z : Space (n + 1) | lam * ρ (Fin.init z) ≤ |z (Fin.last n)|} :=
    (rset_succ_abs_lt hB (hB.const 0) hlρ).compl.congr (by ext z; simp)
  have hsm : RSet (R (n + 1)) {z : Space (n + 1) | |z (Fin.last n)| ≤ mu * ρ (Fin.init z)} :=
    (rset_succ_abs_le hB (hB.const 0) hmρ).congr (by ext z; simp)
  have hmid : RSet (R (n + 1)) {z : Space (n + 1) | mu * ρ (Fin.init z) < |z (Fin.last n)| ∧
      |z (Fin.last n)| < lam * ρ (Fin.init z)} :=
    (hsm.compl.inter hlo.compl).congr (by ext z; simp)
  have hypos : RSet (R (n + 1)) {z : Space (n + 1) | 0 < z (Fin.last n)} :=
    (rset_succ_lt_last hB (hB.const 0)).congr (by ext; simp)
  have hyneg : RSet (R (n + 1)) {z : Space (n + 1) | z (Fin.last n) < 0} :=
    (rset_succ_last_lt hB (hB.const 0)).congr (by ext; simp)
  let S : Fin 6 → Set (Space (n + 1)) := ![
    {z | W₁.A (Fin.init z) = 0},
    {z | W₁.A (Fin.init z) ≠ 0 ∧ W₂.A (Fin.init z) = 0},
    Bnz ∩ {z | lam * ρ (Fin.init z) ≤ |z (Fin.last n)|},
    Bnz ∩ {z | |z (Fin.last n)| ≤ mu * ρ (Fin.init z)},
    Bnz ∩ {z | mu * ρ (Fin.init z) < |z (Fin.last n)| ∧ |z (Fin.last n)| < lam * ρ (Fin.init z)} ∩
      {z | 0 < z (Fin.last n)},
    Bnz ∩ {z | mu * ρ (Fin.init z) < |z (Fin.last n)| ∧ |z (Fin.last n)| < lam * ρ (Fin.init z)} ∩
      {z | z (Fin.last n) < 0}]
  have hS : ∀ l, RSet (R (n + 1)) (S l) := by
    intro l
    fin_cases l
    · exact rset_succ_base hB (RSet.zero W₁.hA)
    · exact ((rset_succ_base hB (RSet.zero W₁.hA)).compl.inter
        (rset_succ_base hB (RSet.zero W₂.hA))).congr (by ext z; simp [S])
    · exact hBnz.inter hlo
    · exact hBnz.inter hsm
    · exact (hBnz.inter hmid).inter hypos
    · exact (hBnz.inter hmid).inter hyneg
  refine ⟨6, fun l => T ∩ S l, fun l => hT.inter (hS l), fun l => inter_subset_left,
    fun z hz => ?_, fun l => ?_⟩
  · by_cases h1 : W₁.A (Fin.init z) = 0
    · exact ⟨0, hz, by simp [S, h1]⟩
    by_cases h2 : W₂.A (Fin.init z) = 0
    · exact ⟨1, hz, by simp [S, h1, h2]⟩
    by_cases h3 : lam * ρ (Fin.init z) ≤ |z (Fin.last n)|
    · exact ⟨2, hz, by simp [S, Bnz, h1, h2, h3]⟩
    by_cases h4 : |z (Fin.last n)| ≤ mu * ρ (Fin.init z)
    · exact ⟨3, hz, by simp [S, Bnz, h1, h2, h4]⟩
    rcases lt_or_gt_of_ne (hne z hz) with h5 | h5
    · exact ⟨5, hz, by simp [S, Bnz, h1, h2, lt_of_not_ge h3, lt_of_not_ge h4, h5]⟩
    · exact ⟨4, hz, by simp [S, Bnz, h1, h2, lt_of_not_ge h3, lt_of_not_ge h4, h5]⟩
  -- pointwise identities
  have hd : ∀ z, dist₁ (fun _ => (0 : ℝ)) z = |z (Fin.last n)| := fun z => by simp [dist₁]
  have hg : ∀ z ∈ T, g z = W₁.A (Fin.init z) * |z (Fin.last n)| ^ (W₁.r : ℝ) *
      W₁.V (monoArgs W₁.θ W₁.c W₁.q z) := fun z hz => by rw [W₁.heq z hz, h₁, hd]
  have hh : ∀ z ∈ T, h z = W₂.A (Fin.init z) * |z (Fin.last n)| ^ (W₂.r : ℝ) *
      W₂.V (monoArgs W₂.θ W₂.c W₂.q z) := fun z hz => by rw [W₂.heq z hz, h₂, hd]
  have hr₁ : (W₁.r : ℝ) = W₂.r + δ := by rw [hδdef]; push_cast; ring
  have key (z : Space (n + 1)) (hz : z ∈ T) (hzB : z ∈ Bnz) :
      a₁ (Fin.init z) = |W₁.A (Fin.init z)| ∧ a₂ (Fin.init z) = |W₂.A (Fin.init z)| ∧
      0 < |z (Fin.last n)| := by
    exact ⟨ha₁eq _ (abs_pos.mpr hzB.1), ha₂eq _ (abs_pos.mpr hzB.2), abs_pos.mpr (hne z hz)⟩
  fin_cases l
  · right
    refine ⟨(W₂.restrict inter_subset_left).congr fun z hz => ?_⟩
    have : g z = 0 := by rw [hg z hz.1, show W₁.A (Fin.init z) = 0 from hz.2]; ring
    show h z = g z + h z
    rw [this, zero_add]
  · right
    refine ⟨(W₁.restrict inter_subset_left).congr fun z hz => ?_⟩
    have : h z = 0 := by rw [hh z hz.1, show W₂.A (Fin.init z) = 0 from hz.2.2]; ring
    show g z = g z + h z
    rw [this, add_zero]
  · right
    have hsub : T ∩ S 2 ⊆ T := inter_subset_left
    obtain ⟨W, -, -⟩ := (W₁.restrict hsub).exists_add_of_dom hB (W₂.restrict hsub)
      (by show W₂.θ = W₁.θ; rw [h₁, h₂]) (fun z hz => hz.2.1.1) (fun z hz => by
        obtain ⟨hzT, hzB, hzl⟩ := hz
        obtain ⟨e₁, e₂, ht⟩ := key z hzT hzB
        rw [hg z hzT, hh z hzT, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos ht _), abs_of_pos (Real.rpow_pos_of_pos ht _),
          abs_of_pos (W₁.V_pos hzT), abs_of_pos (W₂.V_pos hzT), hr₁]
        refine dom_ratio (abs_pos.mpr hzB.1) (abs_nonneg _) ht hk₁ (hV₁ z hzT).1 (hV₂ z hzT).2
          (W₂.V_pos hzT).le ?_
        have h1 : (lam * ρ (Fin.init z)) ^ (δ : ℝ) ≤ |z (Fin.last n)| ^ (δ : ℝ) :=
          Real.rpow_le_rpow (by positivity [hρpos (Fin.init z)]) hzl hδ.le
        rw [Real.mul_rpow (by linarith) (hρpos _).le, hρδ, e₁, e₂] at h1
        calc 2 * K₂ / k₁ * (|W₂.A (Fin.init z)| / |W₁.A (Fin.init z)|)
            ≤ lam ^ (δ : ℝ) * (|W₂.A (Fin.init z)| / |W₁.A (Fin.init z)|) := by
              gcongr
          _ ≤ _ := h1)
    exact ⟨W⟩
  · right
    have hsub : T ∩ S 3 ⊆ T := inter_subset_left
    obtain ⟨W, -, -⟩ := (W₂.restrict hsub).exists_add_of_dom hB (W₁.restrict hsub)
      (by show W₁.θ = W₂.θ; rw [h₁, h₂]) (fun z hz => hz.2.1.2) (fun z hz => by
        obtain ⟨hzT, hzB, hzs⟩ := hz
        obtain ⟨e₁, e₂, ht⟩ := key z hzT hzB
        rw [hg z hzT, hh z hzT, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos ht _), abs_of_pos (Real.rpow_pos_of_pos ht _),
          abs_of_pos (W₁.V_pos hzT), abs_of_pos (W₂.V_pos hzT)]
        -- `|g| ≤ |h| / 2` from `|y| ≤ mu ρ`
        have hα := abs_pos.mpr hzB.1
        have hβ := abs_pos.mpr hzB.2
        have h1 : |z (Fin.last n)| ^ (δ : ℝ) ≤ (mu * ρ (Fin.init z)) ^ (δ : ℝ) :=
          Real.rpow_le_rpow ht.le hzs hδ.le
        rw [Real.mul_rpow hmu0.le (hρpos _).le, hρδ, e₁, e₂] at h1
        have h2 : |z (Fin.last n)| ^ (δ : ℝ) * |W₁.A (Fin.init z)| * (2 * K₁) ≤
            k₂ * |W₂.A (Fin.init z)| := by
          have h3 := mul_le_mul_of_nonneg_right hmuδ
            (div_nonneg hβ.le hα.le : 0 ≤ |W₂.A (Fin.init z)| / |W₁.A (Fin.init z)|)
          have h4 := le_trans h1 h3
          rw [div_mul_div_comm, le_div_iff₀ (by positivity)] at h4
          linarith
        have hT0 : 0 < |z (Fin.last n)| ^ (W₂.r : ℝ) := Real.rpow_pos_of_pos ht _
        rw [hr₁, Real.rpow_add ht]
        have hv1 := (hV₁ z hzT).2
        have hv2 := (hV₂ z hzT).1
        have hv1p := W₁.V_pos hzT
        calc |W₁.A (Fin.init z)| * (|z (Fin.last n)| ^ (W₂.r : ℝ) * |z (Fin.last n)| ^ (δ : ℝ)) *
              W₁.V (monoArgs W₁.θ W₁.c W₁.q z)
            ≤ |W₁.A (Fin.init z)| * (|z (Fin.last n)| ^ (W₂.r : ℝ) *
              |z (Fin.last n)| ^ (δ : ℝ)) * K₁ := by gcongr
          _ = |z (Fin.last n)| ^ (W₂.r : ℝ) *
              (|z (Fin.last n)| ^ (δ : ℝ) * |W₁.A (Fin.init z)| * (2 * K₁)) / 2 := by ring
          _ ≤ |z (Fin.last n)| ^ (W₂.r : ℝ) * (k₂ * |W₂.A (Fin.init z)|) / 2 := by gcongr
          _ ≤ |z (Fin.last n)| ^ (W₂.r : ℝ) * (W₂.V (monoArgs W₂.θ W₂.c W₂.q z) *
              |W₂.A (Fin.init z)|) / 2 := by gcongr
          _ = _ := by ring)
    exact ⟨W.congr fun z _ => add_comm _ _⟩
  · left
    refine ⟨ρ, hρ, min mu lam⁻¹, lt_min hmu0 (by positivity), fun z hz => ?_⟩
    obtain ⟨⟨-, hlo', hhi'⟩, hy⟩ := hz.2
    have hp := hρpos (Fin.init z)
    rw [abs_of_pos hy] at hlo' hhi'
    constructor
    · rw [le_div_iff₀ hp]
      nlinarith [min_le_left mu lam⁻¹]
    · rw [div_le_iff₀ hp]
      have : lam ≤ (min mu lam⁻¹)⁻¹ := by
        rw [le_inv_comm₀ (by positivity) (lt_min hmu0 (by positivity))]
        exact min_le_right _ _
      nlinarith
  · left
    refine ⟨fun x => -ρ x, hB.neg hρ, min mu lam⁻¹, lt_min hmu0 (by positivity), fun z hz => ?_⟩
    obtain ⟨⟨-, hlo', hhi'⟩, hy⟩ := hz.2
    have hp := hρpos (Fin.init z)
    rw [abs_of_neg hy] at hlo' hhi'
    have e : z (Fin.last n) / -ρ (Fin.init z) = -z (Fin.last n) / ρ (Fin.init z) := by
      rw [div_neg, neg_div]
    rw [e]
    constructor
    · rw [le_div_iff₀ hp]
      nlinarith [min_le_left mu lam⁻¹]
    · rw [div_le_iff₀ hp]
      have : lam ≤ (min mu lam⁻¹)⁻¹ := by
        rw [le_inv_comm₀ (by positivity) (lt_min hmu0 (by positivity))]
        exact min_le_right _ _
      nlinarith

/-- Comparability transfers through the inversion. -/
theorem comparable_of_invMap (hB : ReducedAlgebra (R n)) {b : Space n → ℝ} (hb : R n b)
    {F P : Set (Space (n + 1))} (hF : Comparable F)
    (hP : ∀ z ∈ P, b (Fin.init z) ≠ 0 ∧ z (Fin.last n) ≠ 0 ∧ invMap b z ∈ F) :
    Comparable P := by
  obtain ⟨τ, hτ, κ, hκ, hcomp⟩ := hF
  obtain ⟨τ', hτ', hτ'0, hτ'eq⟩ := hB.exists_ne_modify hτ
  refine ⟨fun x => b x * (τ' x)⁻¹, hB.mul _ _ hb (hB.inv _ hτ' hτ'0), κ, hκ, fun z hz => ?_⟩
  obtain ⟨hb0, hy0, hzF⟩ := hP z hz
  have h := hcomp _ hzF
  simp only [invMap, Fin.init_snoc, Fin.snoc_last] at h
  have hτ0 : τ (Fin.init z) ≠ 0 := fun h0 => by
    rw [h0, div_zero] at h; linarith [h.1]
  rw [← hτ'eq _ hτ0] at h
  have hq : z (Fin.last n) / (b (Fin.init z) * (τ' (Fin.init z))⁻¹) =
      (b (Fin.init z) / z (Fin.last n) / τ' (Fin.init z))⁻¹ := by
    field_simp [hτ'0 (Fin.init z)]
  rw [hq]
  have hpos : 0 < b (Fin.init z) / z (Fin.last n) / τ' (Fin.init z) := lt_of_lt_of_le hκ h.1
  constructor
  · rw [le_inv_comm₀ hκ hpos]; exact h.2
  · exact inv_anti₀ hκ h.1

/-- The split case of Proposition 1: for `G` analytic near the closure of the
image of `(φ, y, b)` and `H` analytic near the closure of the image of
`(φ, b, b / y)`, the function `G(φ, y, b) + (b / y) H(φ, b, b / y)` is reduced.
Source: refs/lion-rolin-1997-aif-1583.txt:770–800 (§1.7, second cas). -/
theorem prop1_split (hA : AClaim n) (hB : ReducedAlgebra (R n))
    {C : Set (Space (n + 1))} (hC : RSet (R (n + 1)) C)
    {N : ℕ} {φ : Fin N → Space n → ℝ} (hφ : ∀ i, R n (φ i))
    {b : Space n → ℝ} (hb : R n b)
    (hbdd : Bornology.IsBounded (prop1Args φ b '' C))
    (hne : ∀ z ∈ C, z (Fin.last n) ≠ 0)
    {G H : Space (N + 2) → ℝ} {OG OH : Set (Space (N + 2))} (hOG : IsOpen OG) (hOH : IsOpen OH)
    (hG : AnalyticOnNhd ℝ G OG) (hH : AnalyticOnNhd ℝ H OH)
    (hclG : closure ((fun z => unsnoc2 (fun i => φ i (Fin.init z)) (z (Fin.last n))
      (b (Fin.init z))) '' C) ⊆ OG)
    (hclH : closure ((fun z => unsnoc2 (fun i => φ i (Fin.init z)) (b (Fin.init z))
      (b (Fin.init z) / z (Fin.last n))) '' C) ⊆ OH) :
    ReducedOn C (fun z => G (unsnoc2 (fun i => φ i (Fin.init z)) (z (Fin.last n))
      (b (Fin.init z))) + b (Fin.init z) / z (Fin.last n) *
        H (unsnoc2 (fun i => φ i (Fin.init z)) (b (Fin.init z))
          (b (Fin.init z) / z (Fin.last n)))) := by
  classical
  set tgt : Space (n + 1) → ℝ := fun z => G (unsnoc2 (fun i => φ i (Fin.init z))
      (z (Fin.last n)) (b (Fin.init z))) + b (Fin.init z) / z (Fin.last n) *
        H (unsnoc2 (fun i => φ i (Fin.init z)) (b (Fin.init z))
          (b (Fin.init z) / z (Fin.last n))) with htgt
  let pφ : Space (N + 2) → Space N := fun v i => v (Fin.castSucc (Fin.castSucc i))
  let py : Space (N + 2) → ℝ := fun v => v (Fin.castSucc (Fin.last N))
  let pw : Space (N + 2) → ℝ := fun v => v (Fin.last (N + 1))
  have hpφc : Continuous pφ := continuous_pi fun i => continuous_apply _
  have hpyc : Continuous py := continuous_apply _
  have hpwc : Continuous pw := continuous_apply _
  -- the combined analytic function, for comparable pieces
  let ΨG : Space (N + 2) → Space (N + 2) := fun v => unsnoc2 (pφ v) (py v) (py v * pw v)
  let ΨH : Space (N + 2) → Space (N + 2) := fun v => unsnoc2 (pφ v) (py v * pw v) (pw v)
  have hΨGc : Continuous ΨG := continuous_unsnoc2.comp (hpφc.prodMk (hpyc.prodMk (hpyc.mul hpwc)))
  have hΨHc : Continuous ΨH := continuous_unsnoc2.comp (hpφc.prodMk ((hpyc.mul hpwc).prodMk hpwc))
  have hΨGa (v : Space (N + 2)) : AnalyticAt ℝ ΨG v := by
    apply AnalyticAt.pi; intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [ΨG, unsnoc2_last]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 2) => ℝ) _).analyticAt v).mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 2) => ℝ) _).analyticAt v)
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [ΨG, unsnoc2_castSucc_last]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 2) => ℝ) _).analyticAt v
      · simp only [ΨG, unsnoc2_castSucc_castSucc]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 2) => ℝ) _).analyticAt v
  have hΨHa (v : Space (N + 2)) : AnalyticAt ℝ ΨH v := by
    apply AnalyticAt.pi; intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [ΨH, unsnoc2_last]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 2) => ℝ) _).analyticAt v
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [ΨH, unsnoc2_castSucc_last]
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 2) => ℝ) _).analyticAt
          v).mul ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 2) => ℝ) _).analyticAt v)
      · simp only [ΨH, unsnoc2_castSucc_castSucc]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 2) => ℝ) _).analyticAt v
  let F' : Space (N + 2) → ℝ := fun v => G (ΨG v) + pw v * H (ΨH v)
  let O' : Set (Space (N + 2)) := ΨG ⁻¹' OG ∩ ΨH ⁻¹' OH
  have hO' : IsOpen O' := (hOG.preimage hΨGc).inter (hOH.preimage hΨHc)
  have hF' : AnalyticOnNhd ℝ F' O' := fun v hv =>
    (AnalyticAt.comp (g := G) (f := ΨG) (hG _ hv.1) (hΨGa v)).add
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 2) => ℝ) _).analyticAt v).mul
        (AnalyticAt.comp (g := H) (f := ΨH) (hH _ hv.2) (hΨHa v)))
  have hΨGψ (z : Space (n + 1)) (hz : z (Fin.last n) ≠ 0) : ΨG (prop1Args φ b z) =
      unsnoc2 (fun i => φ i (Fin.init z)) (z (Fin.last n)) (b (Fin.init z)) := by
    simp only [ΨG, pφ, py, pw, prop1Args, unsnoc2_castSucc_castSucc, unsnoc2_castSucc_last,
      unsnoc2_last]
    rw [mul_div_cancel₀ _ hz]
  have hΨHψ (z : Space (n + 1)) (hz : z (Fin.last n) ≠ 0) : ΨH (prop1Args φ b z) =
      unsnoc2 (fun i => φ i (Fin.init z)) (b (Fin.init z)) (b (Fin.init z) / z (Fin.last n)) := by
    simp only [ΨH, pφ, py, pw, prop1Args, unsnoc2_castSucc_castSucc, unsnoc2_castSucc_last,
      unsnoc2_last]
    rw [mul_div_cancel₀ _ hz]
  have hcl' : closure (prop1Args φ b '' C) ⊆ O' := by
    intro v hv
    refine ⟨hclG ?_, hclH ?_⟩
    · refine closure_mono ?_ (map_mem_closure hΨGc hv (fun w hw => mem_image_of_mem ΨG hw))
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, (hΨGψ z (hne z hz)).symm⟩
    · refine closure_mono ?_ (map_mem_closure hΨHc hv (fun w hw => mem_image_of_mem ΨH hw))
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, (hΨHψ z (hne z hz)).symm⟩
  have hF'eq : ∀ z ∈ C, F' (prop1Args φ b z) = tgt z := by
    intro z hz
    show G (ΨG (prop1Args φ b z)) + pw (prop1Args φ b z) * H (ΨH (prop1Args φ b z)) = tgt z
    rw [hΨGψ z (hne z hz), hΨHψ z (hne z hz)]
    simp only [pw, prop1Args, unsnoc2_last, tgt]
  have hcompar : ∀ S, RSet (R (n + 1)) S → S ⊆ C → Comparable S → ReducedOn S tgt :=
    fun S hS hSC hcomp => (prop1_comparable hA hB hS hcomp hφ hb (hbdd.subset (image_mono hSC))
      hO' hF' ((closure_mono (image_mono hSC)).trans hcl')).congr hS
        (fun z hz => hF'eq z (hSC hz))
  -- the two parts by Proposition 2, with base functions `φ, b`
  let φ₂ : Fin (N + 1) → Space n → ℝ := Fin.snoc (α := fun _ => Space n → ℝ) φ b
  have hφ₂ (i : Fin (N + 1)) : R n (φ₂ i) := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa [φ₂] using hb
    · simpa [φ₂] using hφ i
  have hψ₂ (z : Space (n + 1)) : prop2Args φ₂ z =
      unsnoc2 (fun i => φ i (Fin.init z)) (b (Fin.init z)) (z (Fin.last n)) := by
    simp only [prop2Args, unsnoc2]
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [φ₂]
    · simp [φ₂]
  obtain ⟨K, hK⟩ := coord_bound hbdd
  have hKφ : ∀ z ∈ C, ∀ i, |φ i (Fin.init z)| ≤ K := fun z hz i => by
    simpa [prop1Args] using hK _ (mem_image_of_mem _ hz) (Fin.castSucc (Fin.castSucc i))
  have hKy : ∀ z ∈ C, |z (Fin.last n)| ≤ K := fun z hz => by
    simpa [prop1Args] using hK _ (mem_image_of_mem _ hz) (Fin.castSucc (Fin.last N))
  have hKw : ∀ z ∈ C, |b (Fin.init z) / z (Fin.last n)| ≤ K := fun z hz => by
    simpa [prop1Args] using hK _ (mem_image_of_mem _ hz) (Fin.last (N + 1))
  have hKb : ∀ z ∈ C, |b (Fin.init z)| ≤ |K| * |K| := fun z hz => by
    have h1 : b (Fin.init z) = b (Fin.init z) / z (Fin.last n) * z (Fin.last n) := by
      field_simp [hne z hz]
    rw [h1, abs_mul]
    exact mul_le_mul (le_trans (hKw z hz) (le_abs_self K)) (le_trans (hKy z hz) (le_abs_self K))
      (abs_nonneg _) (abs_nonneg _)
  -- `g`
  let sw : Space (N + 2) → Space (N + 2) := fun v => unsnoc2 (pφ v) (pw v) (py v)
  have hswc : Continuous sw := continuous_unsnoc2.comp (hpφc.prodMk (hpwc.prodMk hpyc))
  have hswa (v : Space (N + 2)) : AnalyticAt ℝ sw v := by
    apply AnalyticAt.pi; intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [sw, unsnoc2_last]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 2) => ℝ) _).analyticAt v
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [sw, unsnoc2_castSucc_last]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 2) => ℝ) _).analyticAt v
      · simp only [sw, unsnoc2_castSucc_castSucc]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 2) => ℝ) _).analyticAt v
  have hswψ (z : Space (n + 1)) : sw (prop2Args φ₂ z) =
      unsnoc2 (fun i => φ i (Fin.init z)) (z (Fin.last n)) (b (Fin.init z)) := by
    rw [hψ₂]; simp [sw, pφ, py, pw]
  have hbdd2 (S : Set (Space (n + 1))) (hS : S ⊆ C) :
      Bornology.IsBounded (prop2Args φ₂ '' S) := by
    refine isBounded_of_coord (|K| + |K| * |K|) ?_
    rintro _ ⟨z, hz, rfl⟩ j
    rw [hψ₂]
    have hzC := hS hz
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [unsnoc2_last]
      linarith [hKy z hzC, le_abs_self K, mul_nonneg (abs_nonneg K) (abs_nonneg K)]
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [unsnoc2_castSucc_last]; linarith [hKb z hzC, abs_nonneg K]
      · simp only [unsnoc2_castSucc_castSucc]
        linarith [hKφ z hzC i, le_abs_self K, mul_nonneg (abs_nonneg K) (abs_nonneg K)]
  have hg : ReducedOnNN C (fun z => G (sw (prop2Args φ₂ z))) := by
    refine prop2_reduced hA hB hC hφ₂ (hbdd2 C subset_rfl) (hOG.preimage hswc)
      (fun v hv => AnalyticAt.comp (g := G) (f := sw) (hG _ hv) (hswa v)) ?_
    intro v hv
    refine hclG (closure_mono ?_ (map_mem_closure hswc hv (fun w hw => mem_image_of_mem sw hw)))
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, (hswψ z).symm⟩
  -- `h` on the inverted set
  set C'' := ({z : Space (n + 1) | z (Fin.last n) ≠ 0} ∩ invMap b ⁻¹' C) ∩
    {z | Fin.init z ∈ {x | b x ≠ 0}} with hC''def
  have hC'' : RSet (R (n + 1)) C'' :=
    (rset_invMap_preimage hB hb hC).inter (rset_succ_base hB (RSet.zero hb).compl)
  have hinv2 (z : Space (n + 1)) (hz : z ∈ C'') : invMap b (invMap b z) = z := by
    have hb0 : b (Fin.init z) ≠ 0 := hz.2
    have hy0 : z (Fin.last n) ≠ 0 := hz.1.1
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [invMap, Fin.init_snoc, Fin.snoc_last]; field_simp
    · simp [invMap, Fin.init]
  have hC''img : ∀ z ∈ C'', prop2Args φ₂ z = unsnoc2 (fun i => φ i (Fin.init (invMap b z)))
      (b (Fin.init (invMap b z))) (b (Fin.init (invMap b z)) / (invMap b z) (Fin.last n)) := by
    intro z hz
    have hb0 : b (Fin.init z) ≠ 0 := hz.2
    have hy0 : z (Fin.last n) ≠ 0 := hz.1.1
    rw [hψ₂]
    simp only [invMap, Fin.init_snoc, Fin.snoc_last]
    congr 1
    field_simp
  have hh : ReducedOnNN C'' (fun z => H (prop2Args φ₂ z)) := by
    have hsub : prop2Args φ₂ '' C'' ⊆ (fun z => unsnoc2 (fun i => φ i (Fin.init z)) (b (Fin.init z))
        (b (Fin.init z) / z (Fin.last n))) '' C := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨invMap b z, hz.1.2, (hC''img z hz).symm⟩
    refine prop2_reduced hA hB hC'' hφ₂ ?_ hOH hH ((closure_mono hsub).trans hclH)
    refine isBounded_of_coord (|K| + |K| * |K|) ?_
    rintro _ ⟨z, hz, rfl⟩ j
    rw [hC''img z hz]
    have hzC : invMap b z ∈ C := hz.1.2
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [unsnoc2_last]
      linarith [hKw _ hzC, le_abs_self K, mul_nonneg (abs_nonneg K) (abs_nonneg K)]
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [unsnoc2_castSucc_last]; linarith [hKb _ hzC, abs_nonneg K]
      · simp only [unsnoc2_castSucc_castSucc]
        linarith [hKφ _ hzC i, le_abs_self K, mul_nonneg (abs_nonneg K) (abs_nonneg K)]
  have hgval (z : Space (n + 1)) : G (sw (prop2Args φ₂ z)) =
      G (unsnoc2 (fun i => φ i (Fin.init z)) (z (Fin.last n)) (b (Fin.init z))) := by
    rw [hswψ]
  have hhval (z : Space (n + 1)) : b (Fin.init z) / z (Fin.last n) *
      H (prop2Args φ₂ (invMap b z)) = b (Fin.init z) / z (Fin.last n) *
        H (unsnoc2 (fun i => φ i (Fin.init z)) (b (Fin.init z))
          (b (Fin.init z) / z (Fin.last n))) := by
    rw [hψ₂]; simp [invMap]
  -- where `b = 0` only the first part remains
  have hb0set : RSet (R (n + 1)) {z : Space (n + 1) | Fin.init z ∈ {x | b x = 0}} :=
    rset_succ_base hB (RSet.zero hb)
  refine ReducedOn.of_cover ![C ∩ {z | Fin.init z ∈ {x | b x = 0}},
    C ∩ {z | Fin.init z ∈ {x | b x = 0}}ᶜ] (fun z hz => ?_) (fun i => ?_)
  · by_cases h : b (Fin.init z) = 0
    · exact ⟨0, hz, h⟩
    · exact ⟨1, hz, h⟩
  fin_cases i
  · refine (hg.reducedOn.mono inter_subset_left).congr (hC.inter hb0set) (fun z hz => ?_)
    have h0 : b (Fin.init z) = 0 := hz.2
    simp only [hgval, tgt, h0, zero_div, zero_mul, add_zero]
  -- where `b ≠ 0`: pieces of both writings
  set A₁ := C ∩ {z | Fin.init z ∈ {x | b x = 0}}ᶜ with hA₁def
  have hA₁ : RSet (R (n + 1)) A₁ := hC.inter hb0set.compl
  obtain ⟨k, T, hT, hTcov, hTW⟩ := hg
  obtain ⟨k', T', hT', hT'cov, hT'W⟩ := hh
  let e := finProdFinEquiv (m := k) (n := k')
  refine ReducedOn.of_cover (fun p => A₁ ∩ T (e.symm p).1 ∩
    ({z | z (Fin.last n) ≠ 0} ∩ invMap b ⁻¹' T' (e.symm p).2)) (fun z hz => ?_) (fun p => ?_)
  · obtain ⟨i, hi⟩ := hTcov z hz.1
    have hzC'' : invMap b z ∈ C'' := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [invMap, mem_setOf_eq, Fin.snoc_last]
        exact div_ne_zero hz.2 (hne z hz.1)
      · show invMap b (invMap b z) ∈ C
        have : invMap b (invMap b z) = z := by
          funext j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · have hb0 : b (Fin.init z) ≠ 0 := hz.2
            simp only [invMap, Fin.init_snoc, Fin.snoc_last]; field_simp [hne z hz.1]
          · simp [invMap, Fin.init]
        rw [this]; exact hz.1
      · simp only [invMap, Fin.init_snoc, mem_setOf_eq]; exact hz.2
    obtain ⟨j, hj⟩ := hT'cov _ hzC''
    exact ⟨e (i, j), by simp only [Equiv.symm_apply_apply]; exact ⟨⟨hz, hi⟩, hne z hz.1, hj⟩⟩
  set i := (e.symm p).1
  set j := (e.symm p).2
  set S := A₁ ∩ T i ∩ ({z | z (Fin.last n) ≠ 0} ∩ invMap b ⁻¹' T' j) with hSdef
  have hS : RSet (R (n + 1)) S := (hA₁.inter (hT i)).inter (rset_invMap_preimage hB hb (hT' j))
  have hSC : S ⊆ C := fun z hz => hz.1.1.1
  obtain ⟨W₁, hW₁⟩ := hTW i
  obtain ⟨W₂, hW₂⟩ := hT'W j
  obtain ⟨ka, E, hE, hEsub, hEcov, hEcase⟩ :=
    zero_or_comparable hB hS (W₁.restrict (fun z hz => hz.1.2)) hW₁
  obtain ⟨kc, Fc, hFc, hFcsub, hFccov, hFccase⟩ := zero_or_comparable hB (hT' j) W₂ hW₂
  let e' := finProdFinEquiv (m := ka) (n := kc)
  refine ReducedOn.of_cover (fun p => E (e'.symm p).1 ∩
    ({z | z (Fin.last n) ≠ 0} ∩ invMap b ⁻¹' Fc (e'.symm p).2)) (fun z hz => ?_) (fun q => ?_)
  · obtain ⟨a, ha⟩ := hEcov z hz
    obtain ⟨c, hc⟩ := hFccov _ hz.2.2
    exact ⟨e' (a, c), by simp only [Equiv.symm_apply_apply]; exact ⟨ha, hz.2.1, hc⟩⟩
  set a := (e'.symm q).1
  set c := (e'.symm q).2
  set P := E a ∩ ({z | z (Fin.last n) ≠ 0} ∩ invMap b ⁻¹' Fc c) with hPdef
  have hP : RSet (R (n + 1)) P := (hE a).inter (rset_invMap_preimage hB hb (hFc c))
  have hPS : P ⊆ S := fun z hz => hEsub a hz.1
  have hPC : P ⊆ C := hPS.trans hSC
  rcases hEcase a with hcmp | ⟨Wa, hWa0, hWar⟩
  · exact hcompar P hP hPC (by
      obtain ⟨τ, hτ, κ, hκ, h⟩ := hcmp
      exact ⟨τ, hτ, κ, hκ, fun z hz => h z hz.1⟩)
  rcases hFccase c with hcmp' | ⟨Wc, hWc0, hWcr⟩
  · exact hcompar P hP hPC (comparable_of_invMap hB hb hcmp' (fun z hz =>
      ⟨(hPS hz).1.1.2, hz.2.1, hz.2.2⟩))
  -- both are written around zero: split by the side of `y = 0`
  have hpos : RSet (R (n + 1)) {z : Space (n + 1) | 0 < z (Fin.last n)} :=
    (rset_succ_lt_last hB (hB.const 0)).congr (by ext; simp)
  have hneg : RSet (R (n + 1)) {z : Space (n + 1) | z (Fin.last n) < 0} :=
    (rset_succ_last_lt hB (hB.const 0)).congr (by ext; simp)
  refine ReducedOn.of_cover ![P ∩ {z | 0 < z (Fin.last n)}, P ∩ {z | z (Fin.last n) < 0}]
    (fun z hz => ?_) (fun σ => ?_)
  · rcases lt_or_gt_of_ne hz.2.1 with h | h
    · exact ⟨1, hz, h⟩
    · exact ⟨0, hz, h⟩
  have hσ : RSet (R (n + 1)) (![P ∩ {z | 0 < z (Fin.last n)}, P ∩ {z | z (Fin.last n) < 0}] σ) := by
    fin_cases σ
    · exact hP.inter hpos
    · exact hP.inter hneg
  have hσP : ![P ∩ {z | 0 < z (Fin.last n)}, P ∩ {z | z (Fin.last n) < 0}] σ ⊆ P := by
    fin_cases σ <;> exact inter_subset_left
  have hside : (∀ z ∈ ![P ∩ {z | 0 < z (Fin.last n)}, P ∩ {z | z (Fin.last n) < 0}] σ,
      0 < z (Fin.last n)) ∨ (∀ z ∈ ![P ∩ {z | 0 < z (Fin.last n)},
        P ∩ {z | z (Fin.last n) < 0}] σ, z (Fin.last n) < 0) := by
    fin_cases σ
    · exact Or.inl fun z hz => hz.2
    · exact Or.inr fun z hz => hz.2
  set Q := ![P ∩ {z | 0 < z (Fin.last n)}, P ∩ {z | z (Fin.last n) < 0}] σ with hQdef
  obtain ⟨Wh, hWh0, hWhr⟩ := Writing.invPullback hB hb Wc hWc0 hside
    (fun z hz => (hσP hz).2.2)
  have hne' : ∀ z ∈ Q, z (Fin.last n) ≠ 0 := fun z hz => (hσP hz).2.1
  obtain ⟨kk, D, hD, hDsub, hDcov, hDcase⟩ := sum_center_zero hB hσ hne'
    (Wa.restrict (fun z hz => (hσP hz).1)) Wh hWa0 hWh0 (by rw [hWhr]; show -1 - Wc.r < Wa.r; linarith)
  refine ReducedOn.of_cover D hDcov (fun l => ?_)
  rcases hDcase l with hcmp | hWs
  · exact hcompar (D l) (hD l) ((hDsub l).trans (hσP.trans hPC)) hcmp
  · obtain ⟨Wsum⟩ := hWs
    refine ReducedOn.of_writing (hD l) (Wsum.congr (fun z hz => ?_))
    show G (sw (prop2Args φ₂ z)) + b (Fin.init z) / z (Fin.last n) *
      H (prop2Args φ₂ (invMap b z)) = tgt z
    rw [hgval, hhval]

/-- Proposition 1: analytic functions of bounded reduced base functions, the
last coordinate and a bounded quotient are reduced. Localize at the points of
the compact image: where the quotient is nonzero `y` is comparable to `± b`;
where `y` is nonzero use `prop1_away`; at points with `y = b / y = 0` split the
Taylor series (`taylor_split`) and use `prop1_split`.
Source: refs/lion-rolin-1997-aif-1583.txt:466–510 (§1.3, énoncé),
refs/lion-rolin-1997-aif-1583.txt:747–800 (§1.7, preuve). -/
theorem prop1_reduced (hA : AClaim n) (hB : ReducedAlgebra (R n))
    {C : Set (Space (n + 1))} (hC : RSet (R (n + 1)) C)
    {N : ℕ} {φ : Fin N → Space n → ℝ} (hφ : ∀ i, R n (φ i))
    {b : Space n → ℝ} (hb : R n b)
    (hbdd : Bornology.IsBounded (prop1Args φ b '' C))
    (hne : ∀ z ∈ C, z (Fin.last n) ≠ 0)
    {F : Space (N + 2) → ℝ} {O : Set (Space (N + 2))} (hO : IsOpen O)
    (hF : AnalyticOnNhd ℝ F O) (hcl : closure (prop1Args φ b '' C) ⊆ O) :
    ReducedOn C (fun z => F (prop1Args φ b z)) := by
  classical
  set K := closure (prop1Args φ b '' C) with hK
  obtain ⟨Kb, hKb⟩ := coord_bound hbdd
  -- projections of the evaluation space
  let pφ : Space (N + 2) → Space N := fun v i => v (Fin.castSucc (Fin.castSucc i))
  let py : Space (N + 2) → ℝ := fun v => v (Fin.castSucc (Fin.last N))
  let pw : Space (N + 2) → ℝ := fun v => v (Fin.last (N + 1))
  have hpφc : Continuous pφ := continuous_pi fun i => continuous_apply _
  have hpyc : Continuous py := continuous_apply _
  have hpwc : Continuous pw := continuous_apply _
  have hψφ (z : Space (n + 1)) : pφ (prop1Args φ b z) = fun i => φ i (Fin.init z) := by
    funext i; simp [pφ, prop1Args]
  have hψy (z : Space (n + 1)) : py (prop1Args φ b z) = z (Fin.last n) := by simp [py, prop1Args]
  have hψw (z : Space (n + 1)) : pw (prop1Args φ b z) = b (Fin.init z) / z (Fin.last n) := by
    simp [pw, prop1Args]
  have hloc : ∀ m : K, ∃ W : Set (Space (N + 2)), IsOpen W ∧ (m : Space (N + 2)) ∈ W ∧
      ∀ T : Set (Space (n + 1)), RSet (R (n + 1)) T → T ⊆ C →
        closure (prop1Args φ b '' T) ⊆ W → ReducedOn T (fun z => F (prop1Args φ b z)) := by
    rintro ⟨m, hm⟩
    by_cases hmw : pw m ≠ 0
    · -- the quotient stays away from zero: `y` is comparable to `± b`
      set σ : ℝ := if 0 < pw m then 1 else -1 with hσ
      have hσw : |pw m| = σ * pw m := by
        rcases lt_or_gt_of_ne hmw with h | h
        · simp [hσ, not_lt.mpr h.le, abs_of_neg h]
        · simp [hσ, h, abs_of_pos h]
      have hσσ : σ * σ = 1 := by by_cases h : 0 < pw m <;> simp [hσ, h]
      refine ⟨{v | |pw m| / 2 < σ * pw v}, isOpen_lt continuous_const (continuous_const.mul hpwc),
        ?_, fun T hT hTC hTW => ?_⟩
      · show |pw m| / 2 < σ * pw m
        rw [← hσw]; linarith [abs_pos.mpr hmw]
      refine prop1_comparable hA hB hT ?_ hφ hb (hbdd.subset (image_mono hTC)) hO hF
        ((closure_mono (image_mono hTC)).trans hcl)
      have hKw : ∀ z ∈ T, |b (Fin.init z) / z (Fin.last n)| ≤ Kb := fun z hz => by
        have := hKb _ (mem_image_of_mem _ (hTC hz)) (Fin.last (N + 1))
        simpa [prop1Args] using this
      have hpos : 0 < |pw m| / 2 := by linarith [abs_pos.mpr hmw]
      refine ⟨fun x => σ * b x, hB.mul _ _ (hB.const σ) hb, min (|pw m| / 2) (1 / (|Kb| + 1)),
        lt_min hpos (by positivity), fun z hz => ?_⟩
      have hzW : |pw m| / 2 < σ * (b (Fin.init z) / z (Fin.last n)) := by
        have := hTW (subset_closure (mem_image_of_mem _ hz))
        simpa [hψw] using this
      have hy := hne z (hTC hz)
      set w := b (Fin.init z) / z (Fin.last n) with hwdef
      have hwpos : 0 < σ * w := lt_trans hpos hzW
      have hq : z (Fin.last n) / (σ * b (Fin.init z)) = 1 / (σ * w) := by
        rw [hwdef]; field_simp
      have hσwle : σ * w ≤ |Kb| + 1 := by
        have h1 : σ * w ≤ |σ * w| := le_abs_self _
        have h2 : |σ * w| = |w| := by
          rw [abs_mul]
          rcases (show σ = 1 ∨ σ = -1 by by_cases h : 0 < pw m <;> simp [hσ, h]) with h | h <;>
            simp [h]
        linarith [hKw z hz, le_abs_self Kb]
      rw [hq]
      constructor
      · calc min (|pw m| / 2) (1 / (|Kb| + 1)) ≤ 1 / (|Kb| + 1) := min_le_right _ _
          _ ≤ 1 / (σ * w) := one_div_le_one_div_of_le hwpos hσwle
      · have h1 : 1 / (σ * w) ≤ 1 / (|pw m| / 2) := one_div_le_one_div_of_le hpos hzW.le
        have h2 : 1 / (|pw m| / 2) ≤ (min (|pw m| / 2) (1 / (|Kb| + 1)))⁻¹ := by
          rw [one_div]
          exact inv_anti₀ (lt_min hpos (by positivity)) (min_le_left _ _)
        linarith
    by_cases hmy : py m ≠ 0
    · -- the last coordinate stays away from zero
      refine ⟨{v | |py m| / 2 < |py v|}, isOpen_lt continuous_const hpyc.abs,
        by show |py m| / 2 < |py m|; linarith [abs_pos.mpr hmy], fun T hT hTC hTW => ?_⟩
      refine prop1_away hA hB hT hφ hb (hbdd.subset (image_mono hTC)) hO hF
        ((closure_mono (image_mono hTC)).trans hcl) (ε := |py m| / 2) (by positivity)
        (fun z hz => ?_)
      have := hTW (subset_closure (mem_image_of_mem _ hz))
      simp only [mem_setOf_eq, hψy] at this
      exact this.le
    · -- both vanish: split the Taylor series at `m`
      push_neg at hmw hmy
      have hmw' : m (Fin.last (N + 1)) = 0 := hmw
      have hmy' : m (Fin.castSucc (Fin.last N)) = 0 := hmy
      let Fm : Space (N + 2) → ℝ := fun v => F (v + m)
      have hFm : AnalyticOnNhd ℝ Fm ((fun v => v + m) ⁻¹' O) := fun v hv =>
        AnalyticAt.comp (g := F) (f := fun v => v + m) (hF _ hv)
          (analyticAt_id.add analyticAt_const)
      obtain ⟨ρ, hρ, G, H, hdom, hG, hH, hsplit⟩ :=
        taylor_split hFm (hO.preimage (continuous_id.add continuous_const)) (show (0 : Space (N + 2)) + m ∈ O by rw [zero_add]; exact hcl hm)
      let G' : Space (N + 2) → ℝ := fun v => G (v - m)
      let H' : Space (N + 2) → ℝ := fun v => H (v - m)
      let W : Set (Space (N + 2)) := {v | (∀ i, |pφ v i - pφ m i| < ρ) ∧ |py v| < ρ ∧ |pw v| < ρ}
      have hWo' : W = (⋂ i, {v : Space (N + 2) | |pφ v i - pφ m i| < ρ}) ∩
          ({v | |py v| < ρ} ∩ {v | |pw v| < ρ}) := by
        ext v; simp [W]
      have hWo : IsOpen W := by
        rw [hWo']
        refine (isOpen_iInter_of_finite fun i => ?_).inter
          ((isOpen_lt hpyc.abs continuous_const).inter (isOpen_lt hpwc.abs continuous_const))
        exact isOpen_lt (((continuous_apply i).comp hpφc).sub continuous_const).abs continuous_const
      refine ⟨W, hWo, ⟨fun i => by simp [hρ], by simp [py, hmy', hρ],
        by simp [pw, hmw', hρ]⟩, fun T hT hTC hTW => ?_⟩
      let OG : Set (Space (N + 2)) :=
        {v | (∀ i, |pφ v i - pφ m i| < ρ) ∧ |py v| < ρ ∧ |pw v| < ρ ^ 2}
      let OH : Set (Space (N + 2)) :=
        {v | (∀ i, |pφ v i - pφ m i| < ρ) ∧ |py v| < ρ ^ 2 ∧ |pw v| < ρ}
      have hOGo : IsOpen OG := by
        have : OG = (⋂ i, {v : Space (N + 2) | |pφ v i - pφ m i| < ρ}) ∩
            ({v | |py v| < ρ} ∩ {v | |pw v| < ρ ^ 2}) := by ext v; simp [OG]
        rw [this]
        exact (isOpen_iInter_of_finite fun i => isOpen_lt (((continuous_apply i).comp
          hpφc).sub continuous_const).abs continuous_const).inter
          ((isOpen_lt hpyc.abs continuous_const).inter (isOpen_lt hpwc.abs continuous_const))
      have hOHo : IsOpen OH := by
        have : OH = (⋂ i, {v : Space (N + 2) | |pφ v i - pφ m i| < ρ}) ∩
            ({v | |py v| < ρ ^ 2} ∩ {v | |pw v| < ρ}) := by ext v; simp [OH]
        rw [this]
        exact (isOpen_iInter_of_finite fun i => isOpen_lt (((continuous_apply i).comp
          hpφc).sub continuous_const).abs continuous_const).inter
          ((isOpen_lt hpyc.abs continuous_const).inter (isOpen_lt hpwc.abs continuous_const))
      have hsubm (v : Space (N + 2)) : v - m = unsnoc2 (fun i => pφ v i - pφ m i) (py v) (pw v) := by
        funext j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp [pw, hmw']
        · refine Fin.lastCases ?_ (fun i => ?_) j
          · simp [py, hmy']
          · simp [pφ]
      have hG' : AnalyticOnNhd ℝ G' OG := by
        intro v hv
        have := hG (fun i => pφ v i - pφ m i) hv.1 (py v) (pw v) hv.2.1 hv.2.2
        rw [← hsubm] at this
        exact AnalyticAt.comp (g := G) (f := fun v => v - m) this
          (analyticAt_id.sub analyticAt_const)
      have hH' : AnalyticOnNhd ℝ H' OH := by
        intro v hv
        have := hH (fun i => pφ v i - pφ m i) hv.1 (py v) (pw v) hv.2.1 hv.2.2
        rw [← hsubm] at this
        exact AnalyticAt.comp (g := H) (f := fun v => v - m) this
          (analyticAt_id.sub analyticAt_const)
      -- the two evaluation maps factor through the Proposition 1 map
      let ΨG : Space (N + 2) → Space (N + 2) := fun v => unsnoc2 (pφ v) (py v) (py v * pw v)
      let ΨH : Space (N + 2) → Space (N + 2) := fun v => unsnoc2 (pφ v) (py v * pw v) (pw v)
      have hΨGc : Continuous ΨG := continuous_unsnoc2.comp
        (hpφc.prodMk (hpyc.prodMk (hpyc.mul hpwc)))
      have hΨHc : Continuous ΨH := continuous_unsnoc2.comp
        (hpφc.prodMk ((hpyc.mul hpwc).prodMk hpwc))
      have hbddT := hbdd.subset (image_mono hTC)
      have hρ2 (a c : ℝ) (ha : |a| < ρ) (hc : |c| < ρ) : |a * c| < ρ ^ 2 := by
        rw [abs_mul, sq]
        exact mul_lt_mul'' ha hc (abs_nonneg _) (abs_nonneg _)
      refine (prop1_split hA hB hT hφ hb hbddT (fun z hz => hne z (hTC hz)) hOGo hOHo hG' hH'
        ?_ ?_).congr hT (fun z hz => ?_)
      · refine (closure_mono ?_).trans ((closure_image_subset_of_bounded hbddT hΨGc).trans ?_)
        · rintro _ ⟨z, hz, rfl⟩
          refine ⟨prop1Args φ b z, mem_image_of_mem _ hz, ?_⟩
          simp only [ΨG, hψφ, hψy, hψw]
          rw [mul_div_cancel₀ _ (hne z (hTC hz))]
        · rintro _ ⟨v, hv, rfl⟩
          have := hTW hv
          exact ⟨by simpa [ΨG, pφ] using this.1, by simpa [ΨG, py] using this.2.1,
            by simpa [ΨG, pw] using hρ2 _ _ this.2.1 this.2.2⟩
      · refine (closure_mono ?_).trans ((closure_image_subset_of_bounded hbddT hΨHc).trans ?_)
        · rintro _ ⟨z, hz, rfl⟩
          refine ⟨prop1Args φ b z, mem_image_of_mem _ hz, ?_⟩
          simp only [ΨH, hψφ, hψy, hψw]
          rw [mul_div_cancel₀ _ (hne z (hTC hz))]
        · rintro _ ⟨v, hv, rfl⟩
          have := hTW hv
          exact ⟨by simpa [ΨH, pφ] using this.1, by simpa [ΨH, py] using hρ2 _ _ this.2.1 this.2.2,
            by simpa [ΨH, pw] using this.2.2⟩
      · have hzW := hTW (subset_closure (mem_image_of_mem _ hz))
        have hy := hne z (hTC hz)
        have hx : ∀ i, |φ i (Fin.init z) - pφ m i| < ρ := by
          intro i; have := hzW.1 i; rwa [hψφ] at this
        have hyρ : |z (Fin.last n)| < ρ := by have := hzW.2.1; rwa [hψy] at this
        have hwρ : |b (Fin.init z) / z (Fin.last n)| < ρ := by have := hzW.2.2; rwa [hψw] at this
        have key := hsplit _ hx _ _ hyρ hwρ
        rw [mul_div_cancel₀ _ hy] at key
        have h1 : prop1Args φ b z = unsnoc2 (fun i => φ i (Fin.init z) - pφ m i)
            (z (Fin.last n)) (b (Fin.init z) / z (Fin.last n)) + m := by
          rw [← sub_eq_iff_eq_add, hsubm]
          simp only [hψφ, hψy, hψw]
        have h2 (y' w' : ℝ) : unsnoc2 (fun i => φ i (Fin.init z)) y' w' - m =
            unsnoc2 (fun i => φ i (Fin.init z) - pφ m i) y' w' := by
          rw [hsubm]; simp [pφ, py, pw]
        rw [eq_comm]
        simp only [G', H', h2]
        rw [h1]
        exact key
  choose W hWo hmW hWred using hloc
  have hcov : K ⊆ ⋃ m : K, W m := fun v hv => mem_iUnion.mpr ⟨⟨v, hv⟩, hmW ⟨v, hv⟩⟩
  obtain ⟨k, T, hT, hTC, hTcov, hTU⟩ :=
    localize (prop1Args φ b) (rset_prop1_box hB hC hφ hb) hbdd W hWo hcov
  refine ReducedOn.of_cover T hTcov (fun l => ?_)
  obtain ⟨i, hi⟩ := hTU l
  exact hWred i (T l) (hT l) (hTC l) hi

end Hilbert16.SetCells.Reduced
