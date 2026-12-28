import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.DependentColumnJets
import Hilbert16.CleanRoom.Calculus.FreeColumnJets
import Hilbert16.CleanRoom.Calculus.PreparedNonadjacentGapBounds
import Hilbert16.CleanRoom.Calculus.PreparedReferenceFloor
import Hilbert16.CleanRoom.Calculus.TrialRealColumn
import Hilbert16.PackageProofs.PathEstimates.Construction.AffineSum
import Hilbert16.PackageProofs.PathEstimates.Construction.CxAffine
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCalc
import Hilbert16.PackageProofs.PathEstimates.Construction.RealClasses
import Hilbert16.PackageProofs.PathEstimates.Construction.RealPaths
/-! # The real jets of the reference with a new background

The free logarithms and their gaps keep their finite real jets. The rows of the dependent nodes
and the signed rows of the dependent gaps carry them to the whole flag, with one constant and one
exponent for all paths and backgrounds.
Source: `02-flags.tex:366–387,409–505`; `04-calculus.tex:46–57`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open Hilbert16.PackageProofs.PathEstimates
open scoped ContDiff Topology

variable {m k : ℕ}

/-- The constant of the jets of one affine exponential row. -/
def affineRealConst (a : Fin m → ℝ) (c : Fin m) (K M : ℝ) (S p : ℕ) : ℝ :=
  (coeffMass a * ((S.factorial : ℝ) * 4 ^ S * (1 + K) ^ S) + M) * (2 ^ (S * (p + 1)) / min (a c / 4) 1)

theorem affineRealConst_nonneg {a : Fin m → ℝ} {c : Fin m} (positive : 0 < a c) {K M : ℝ} (hK : 0 ≤ K)
    (hM : 0 ≤ M) (S p : ℕ) : 0 ≤ affineRealConst a c K M S p := by
  have : 0 < min (a c / 4) 1 := lt_min (by linarith) one_pos
  have := coeffMass_nonneg a
  unfold affineRealConst
  positivity

/-- The jets of an affine exponential row, measured by a quantity which dominates its leading
scale. -/
theorem affine_real_jets {a : Fin m → ℝ} {c : Fin m} (positive : 0 < a c) (removed : ∀ l, l < c → a l = 0)
    {K M X u : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) {S p : ℕ} {f : Fin m → ℝ → ℝ} {β : ℝ → ℝ}
    (smooth : ∀ l, Smooth (f l)) (smoothβ : Smooth β) (one : ∀ l, c ≤ l → 1 ≤ f l u)
    (order : ∀ l, c ≤ l → f l u ≤ f c u) (lead : a c * Real.exp (f c u) / 4 ≤ X)
    (cut : 1 / min (a c / 4) 1 ≤ X) (jets : ∀ l, c ≤ l → JetsAt S K p (f l) u)
    (background : ∀ r, 1 ≤ r → r ≤ S → |iteratedDeriv r β u| ≤ M) :
    ∀ r, 1 ≤ r → r ≤ S → |iteratedDeriv r (affSum a f β) u| ≤
      affineRealConst a c K M S p * X * plog (S * (p + 1)) X := by
  intro r hr hrS
  have lam : 0 < min (a c / 4) 1 := lt_min (by linarith) one_pos
  have main := affSum_jets smooth smoothβ removed (show 0 ≤ (S.factorial : ℝ) * 4 ^ S * (1 + K) ^ S by positivity) hM
    (fun l h => (jets l h).exp (one l h) (smooth l) hK) order (fun l h => zero_le_one.trans (one l h)) background r hr hrS
  have Z1 : 1 ≤ Real.exp (f c u) := Real.one_le_exp (zero_le_one.trans (one c le_rfl))
  have low : min (a c / 4) 1 * Real.exp (f c u) ≤ X := by
    have := mul_le_mul_of_nonneg_right (min_le_left (a c / 4) 1) (Real.exp_pos (f c u)).le
    linarith only [this, lead]
  have scale := plog_scale (P := S * (p + 1)) lam (min_le_right _ _) low Z1 cut
  have mass : 0 ≤ coeffMass a * ((S.factorial : ℝ) * 4 ^ S * (1 + K) ^ S) + M := by
    have := coeffMass_nonneg a; positivity
  have h := mul_le_mul_of_nonneg_left scale mass
  refine main.trans ?_
  unfold affineRealConst
  calc _ = (coeffMass a * ((S.factorial : ℝ) * 4 ^ S * (1 + K) ^ S) + M) *
        (Real.exp (f c u) * plog (S * (p + 1)) (Real.exp (f c u))) := by ring
    _ ≤ _ := h
    _ = _ := by ring

variable {F : FlagSignature m k}

/-- The finite real data which the jets of the reference read at one column.
Source: `02-flags.tex:366–387,495–505`. -/
structure TrialJetData (P : FreePath F) (u K M : ℝ) (N p : ℕ) : Prop where
  free : ∀ l : Fin k, JetsAt N K p (P.referenceLog (F.freeNode l)) u
  freeGap : ∀ l l' : Fin k, F.freeNode l < F.freeNode l' →
    JetsAt N K p (fun t => P.referenceLog (F.freeNode l) t - P.referenceLog (F.freeNode l') t) u
  background : ∀ i r, 1 ≤ r → r ≤ N → |iteratedDeriv r (fun t => P.referenceBackground t i) u| ≤ M

/-- All reference logarithms and all their gaps have controlled finite real jets.
Source: `02-flags.tex:366–387,409–505`. -/
theorem trialReference_jets (F : FlagSignature m k) {K M : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M) (N p : ℕ) :
    ∃ (floor L : ℝ) (q : ℕ), 1 ≤ floor ∧ 0 ≤ L ∧ ∀ (P : FreePath F) (u : ℝ),
      TrialColumn P u floor K p → TrialJetData P u K M N p →
        (∀ i, JetsAt N L q (P.referenceLog i) u) ∧
        ∀ i j, i < j → JetsAt N L q (fun t => P.referenceLog i t - P.referenceLog j t) u := by
  classical
  have K0 : 0 ≤ K := zero_le_one.trans hK
  have sm (P : FreePath F) (i : Fin m) : Smooth (P.referenceLog i) := fun n => (P.referenceLog_smooth i).of_le (by exact_mod_cast le_top)
  have smβ (P : FreePath F) (i : Fin m) : Smooth (fun t => P.referenceBackground t i) := fun n =>
    (contDiff_pi.mp P.referenceBackground_smooth i).of_le (by exact_mod_cast le_top)
  have nodes : ∀ depth : ℕ, ∃ (floor L : ℝ) (q : ℕ), 1 ≤ floor ∧ 0 ≤ L ∧ ∀ (P : FreePath F) (u : ℝ),
      TrialColumn P u floor K p → TrialJetData P u K M N p → ∀ i, m - i.val ≤ depth →
        JetsAt N L q (P.referenceLog i) u := by
    intro depth
    induction depth with
    | zero =>
      refine ⟨1, 0, 0, le_rfl, le_rfl, ?_⟩
      intro P u _ _ i deep
      exact (by have := i.isLt; omega : False).elim
    | succ depth ih =>
      obtain ⟨floor₀, L₀, q₀, one₀, nonneg₀, older⟩ := ih
      let row (x : Fin m × Fin m) : ℝ :=
        if 0 < F.coefficient x.1 x.2 then affineRealConst (F.coefficient x.1) x.2 L₀ M N q₀ else 0
      let cut (x : Fin m × Fin m) : ℝ := if 0 < F.coefficient x.1 x.2 then 1 / min (F.coefficient x.1 x.2 / 4) 1 else 0
      have row0 (x : Fin m × Fin m) : 0 ≤ row x := by
        dsimp only [row]
        split
        · exact affineRealConst_nonneg ‹_› nonneg₀ hM N q₀
        · exact le_rfl
      have cut0 (x : Fin m × Fin m) : 0 ≤ cut x := by
        dsimp only [cut]
        split
        · have : 0 < min (F.coefficient x.1 x.2 / 4) 1 := lt_min (by linarith [‹0 < F.coefficient x.1 x.2›]) one_pos
          positivity
        · exact le_rfl
      have rows0 : 0 ≤ ∑ x, row x := Finset.sum_nonneg fun x _ => row0 x
      have cuts0 : 0 ≤ ∑ x, cut x := Finset.sum_nonneg fun x _ => cut0 x
      let floor := floor₀ + ∑ x, cut x
      let L := L₀ + K + ∑ x, row x
      let q := q₀ + p + N * (q₀ + 1)
      refine ⟨floor, L, q, by dsimp only [floor]; linarith only [one₀, cuts0], by dsimp only [L]; linarith only [nonneg₀, K0, rows0], ?_⟩
      intro P u column data i deep
      have column₀ : TrialColumn P u floor₀ K p :=
        { column with
          column := column.column.mono (by dsimp only [floor]; linarith only [cuts0])
          speed := fun i => le_trans (by dsimp only [floor]; linarith only [cuts0]) (column.speed i) }
      have f1 (j : Fin m) : 1 ≤ P.referenceLog j u := one₀.trans (column₀.column.value j)
      by_cases previous : m - i.val ≤ depth
      · exact (older P u column₀ data i previous).mono (by dsimp only [L]; linarith only [K0, rows0])
          (by dsimp only [q]; omega) (f1 i)
      by_cases free : i ∈ range F.freeNode
      · obtain ⟨l, rfl⟩ := free
        exact (data.free l).mono (by dsimp only [L]; linarith only [nonneg₀, rows0]) (by dsimp only [q]; omega) (f1 _)
      obtain ⟨c, after, positive, removed⟩ := F.leading i free
      have child : LeadingChild F i c := ⟨free, after, positive, removed⟩
      have cutBound : 1 / min (F.coefficient i c / 4) 1 ≤ P.referenceLog i u := by
        have single := Finset.single_le_sum (f := cut) (fun x _ => cut0 x) (Finset.mem_univ (i, c))
        have value : cut (i, c) = 1 / min (F.coefficient i c / 4) 1 := by simp only [cut, ite_eq_left positive]
        rw [value] at single
        refine single.trans (le_trans ?_ (column.column.value i))
        dsimp only [floor]; linarith only [one₀]
      have order (j : Fin m) (h : c ≤ j) : P.referenceLog j u ≤ P.referenceLog c u := by
        rcases h.lt_or_eq with strict | same
        · linarith only [column₀.column.gap c j strict, one₀]
        · rw [same]
      have result := affine_real_jets (S := N) (p := q₀) positive removed nonneg₀ hM (sm P) (smβ P i)
        (fun j _ => f1 j) order (column.column.lead i c child) cutBound
        (fun j h => older P u column₀ data j (by have := Fin.lt_def.mp (after.trans_le h); have := j.isLt; omega))
        (data.background i)
      have line : JetsAt N (affineRealConst (F.coefficient i) c L₀ M N q₀) (N * (q₀ + 1)) (P.referenceLog i) u := by
        intro r hr hrN
        rw [iteratedDeriv_eq_of_eqOn (g := affSum (F.coefficient i) P.referenceLog (fun t => P.referenceBackground t i))
          (fun t ht => P.dependent_agreement i t ht free) r column.column.free.started]
        exact result r hr hrN
      refine line.mono ?_ (by dsimp only [q]; omega) (f1 i)
      have single := Finset.single_le_sum (f := row) (fun x _ => row0 x) (Finset.mem_univ (i, c))
      have value : row (i, c) = affineRealConst (F.coefficient i) c L₀ M N q₀ := by simp only [row, ite_eq_left positive]
      rw [value] at single
      dsimp only [L]; linarith only [single, nonneg₀, K0]
  obtain ⟨floor₁, L₁, q₁, one₁, nonneg₁, node⟩ := nodes m
  let signed (x : Fin m × Fin m × Fin m) : ℝ := F.coefficient x.1 x.2.2 - F.coefficient x.2.1 x.2.2
  let row (x : Fin m × Fin m × Fin m) : ℝ :=
    if 0 < signed x then affineRealConst (fun l => F.coefficient x.1 l - F.coefficient x.2.1 l) x.2.2 L₁ (M + M) N q₁ else 0
  let cut (x : Fin m × Fin m × Fin m) : ℝ := if 0 < signed x then 1 / min (signed x / 4) 1 else 0
  have M2 : 0 ≤ M + M := add_nonneg hM hM
  have row0 (x) : 0 ≤ row x := by
    dsimp only [row]
    split
    · exact affineRealConst_nonneg (a := fun l => F.coefficient x.1 l - F.coefficient x.2.1 l) ‹0 < signed x› nonneg₁ M2 N q₁
    · exact le_rfl
  have cut0 (x) : 0 ≤ cut x := by
    dsimp only [cut]
    split
    · have : 0 < min (signed x / 4) 1 := lt_min (by linarith [‹0 < signed x›]) one_pos
      positivity
    · exact le_rfl
  have rows0 : 0 ≤ ∑ x, row x := Finset.sum_nonneg fun x _ => row0 x
  have cuts0 : 0 ≤ ∑ x, cut x := Finset.sum_nonneg fun x _ => cut0 x
  let comparable := 2 * (L₁ * (2 ^ q₁ / (1 / 6)))
  have comparable0 : 0 ≤ comparable := by positivity
  let floor := 6 + floor₁ + ∑ x, cut x
  let L := L₁ + K + comparable + ∑ x, row x
  let q := q₁ + p + N * (q₁ + 1)
  have L0 : 0 ≤ L := by dsimp only [L]; linarith only [nonneg₁, K0, comparable0, rows0]
  refine ⟨floor, L, q, by dsimp only [floor]; linarith only [one₁, cuts0], L0, ?_⟩
  intro P u column data
  have column₁ : TrialColumn P u floor₁ K p :=
    { column with
      column := column.column.mono (by dsimp only [floor]; linarith only [cuts0])
      speed := fun i => le_trans (by dsimp only [floor]; linarith only [cuts0]) (column.speed i) }
  have f1 (j : Fin m) : 1 ≤ P.referenceLog j u := one₁.trans (column₁.column.value j)
  have own (i : Fin m) : JetsAt N L₁ q₁ (P.referenceLog i) u := node P u column₁ data i (Nat.sub_le _ _)
  refine ⟨fun i => (own i).mono (by dsimp only [L]; linarith only [K0, comparable0, rows0]) (by dsimp only [q]; omega) (f1 i), ?_⟩
  have six (i j : Fin m) (o : i < j) : 6 ≤ P.referenceLog i u - P.referenceLog j u :=
    le_trans (by dsimp only [floor]; linarith only [one₁, cuts0]) (column.column.gap i j o)
  have adjacent (i j : Fin m) (next : j.val = i.val + 1) :
      JetsAt N L q (fun t => P.referenceLog i t - P.referenceLog j t) u := by
    have ij : i < j := Fin.lt_def.mpr (by omega)
    set g := P.referenceLog i u - P.referenceLog j u with hg
    have g6 : 6 ≤ g := six i j ij
    have g1 : 1 ≤ g := by linarith only [g6]
    rcases column.column.adjacent i j next with ⟨freeI, freeJ⟩ | ⟨iLe, jLe⟩ | ⟨depI, depJ, c, after, positive, removed, leading⟩
    · obtain ⟨l, rfl⟩ := freeI
      obtain ⟨l', rfl⟩ := freeJ
      exact (data.freeGap l l' ij).mono (by dsimp only [L]; linarith only [nonneg₁, comparable0, rows0])
        (by dsimp only [q]; omega) g1
    · have sub : JetsAt N comparable q₁ (fun t => P.referenceLog i t - P.referenceLog j t) u := by
        intro r hr hrN
        rw [iteratedDeriv_fun_sub ((sm P i).contDiffAt r u) ((sm P j).contDiffAt r u)]
        have scale (x : Fin m) (le : P.referenceLog x u ≤ 6 * g) :
            |iteratedDeriv r (P.referenceLog x) u| ≤ L₁ * (2 ^ q₁ / (1 / 6)) * (g * plog q₁ g) := by
          have h := plog_scale (P := q₁) (show (0 : ℝ) < 1 / 6 by norm_num) (by norm_num)
            (show 1 / 6 * P.referenceLog x u ≤ g by linarith only [le]) (f1 x) (by norm_num; exact g6)
          have := mul_le_mul_of_nonneg_left h nonneg₁
          have o := own x r hr hrN
          linarith only [this, o]
        have both := add_le_add (scale i iLe) (scale j jLe)
        refine (abs_sub _ _).trans (both.trans (le_of_eq ?_))
        dsimp only [comparable]; ring
      exact sub.mono (by dsimp only [L]; linarith only [nonneg₁, K0, rows0]) (by dsimp only [q]; omega) g1
    · have order (l : Fin m) (h : c ≤ l) : P.referenceLog l u ≤ P.referenceLog c u := by
        rcases h.lt_or_eq with strict | same
        · linarith only [six c l strict]
        · rw [same]
      have cutBound : 1 / min ((F.coefficient i c - F.coefficient j c) / 4) 1 ≤ g := by
        have single := Finset.single_le_sum (f := cut) (fun x _ => cut0 x) (Finset.mem_univ (i, j, c))
        have value : cut (i, j, c) = 1 / min ((F.coefficient i c - F.coefficient j c) / 4) 1 := by
          simp only [cut, signed, ite_eq_left positive]
        rw [value] at single
        refine single.trans (le_trans ?_ (column.column.gap i j ij))
        dsimp only [floor]; linarith only [one₁]
      have result := affine_real_jets (a := fun l => F.coefficient i l - F.coefficient j l) (c := c) (S := N) (p := q₁)
        (β := fun t => P.referenceBackground t i - P.referenceBackground t j) positive removed nonneg₁ M2 (sm P)
        ((smβ P i).sub (smβ P j)) (fun l _ => f1 l) order leading cutBound (fun l _ => own l) (fun r hr hrN => by
          rw [iteratedDeriv_fun_sub ((smβ P i).contDiffAt r u) ((smβ P j).contDiffAt r u)]
          exact (abs_sub _ _).trans (add_le_add (data.background i r hr hrN) (data.background j r hr hrN)))
      have line : JetsAt N (affineRealConst (fun l => F.coefficient i l - F.coefficient j l) c L₁ (M + M) N q₁)
          (N * (q₁ + 1)) (fun t => P.referenceLog i t - P.referenceLog j t) u := by
        intro r hr hrN
        rw [iteratedDeriv_eq_of_eqOn (g := affSum (fun l => F.coefficient i l - F.coefficient j l) P.referenceLog
          (fun t => P.referenceBackground t i - P.referenceBackground t j)) (fun t ht => by
            rw [P.dependent_agreement i t ht depI, P.dependent_agreement j t ht depJ]
            simp only [affSum, sub_mul, Finset.sum_sub_distrib]
            ring) r column.column.free.started]
        exact result r hr hrN
      refine line.mono ?_ (by dsimp only [q]; omega) g1
      have single := Finset.single_le_sum (f := row) (fun x _ => row0 x) (Finset.mem_univ (i, j, c))
      have value : row (i, j, c) = affineRealConst (fun l => F.coefficient i l - F.coefficient j l) c L₁ (M + M) N q₁ := by
        simp only [row, signed, ite_eq_left positive]
      rw [value] at single
      dsimp only [L]; linarith only [single, nonneg₁, K0, comparable0]
  intro i j ordered r hr hrN
  refine realGap_polylog_of_adjacent (fun l => P.referenceLog l u)
    (fun i j => |iteratedDeriv r (fun t => P.referenceLog i t - P.referenceLog j t) u|) L0 q
    (fun i j o => by linarith only [six i j o]) (fun i l j _ _ => ?_) (fun i j next => adjacent i j next r hr hrN) i j ordered
  have split : (fun t => P.referenceLog i t - P.referenceLog j t) =
      fun t => (P.referenceLog i t - P.referenceLog l t) + (P.referenceLog l t - P.referenceLog j t) := by
    funext t; ring
  rw [split, iteratedDeriv_fun_add (((sm P i).sub (sm P l)).contDiffAt r u) (((sm P l).sub (sm P j)).contDiffAt r u)]
  exact abs_add_le _ _

#print axioms trialReference_jets

end Hilbert16.CleanRoom
