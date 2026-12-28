import Mathlib.Topology.UnitInterval
import Mathlib.Order.Fin.Tuple
import Mathlib.Data.Set.Card
/-! # Bounded subdivisions from finitely many events -/

noncomputable section

namespace Hilbert16.BoundaryPassages

open Set

/-- A strictly ordered finite subdivision whose closed links satisfy `P`. -/
structure IntervalSubdivision (P : ℝ → ℝ → Prop) (a b : ℝ) (n : ℕ) where
  time : Fin (n + 1) → ℝ
  first : time 0 = a
  last : time (Fin.last n) = b
  increasing : StrictMono time
  valid : ∀ j : Fin n, P (time j.castSucc) (time j.succ)

/-- Repeated cuts in a weakly ordered subdivision can be removed. -/
theorem intervalSubdivision_of_monotone {P : ℝ → ℝ → Prop} {n : ℕ}
    (t : Fin (n + 1) → ℝ) (ht : Monotone t)
    (hP : ∀ j : Fin n, P (t j.castSucc) (t j.succ)) :
    ∃ m ≤ n, Nonempty (IntervalSubdivision P (t 0) (t (Fin.last n)) m) := by
  induction n with
  | zero =>
      refine ⟨0, le_rfl, ⟨⟨t, rfl, rfl, ?_, ?_⟩⟩⟩
      · intro i j hij
        have hi := i.isLt
        have hj := j.isLt
        have hijv : i.val < j.val := hij
        omega
      · intro j; exact Fin.elim0 j
  | succ n ih =>
      obtain ⟨m, hm, ⟨S⟩⟩ := ih (fun j => t j.succ)
        (ht.comp (Fin.strictMono_succ.monotone)) (fun j => hP j.succ)
      have h01 : t 0 ≤ t 1 := ht (Fin.zero_le _)
      rcases h01.eq_or_lt with heq | hlt
      · refine ⟨m, hm.trans (Nat.le_succ n), ⟨{ S with first := ?_ }⟩⟩
        exact S.first.trans heq.symm
      · refine ⟨m + 1, Nat.add_le_add_right hm 1, ⟨{
          time := Fin.cons (t 0) S.time
          first := by simp
          last := by simpa using S.last
          increasing := Fin.strictMono_cons.mpr ⟨?_, S.increasing⟩
          valid := ?_ }⟩⟩
        · intro j
          have hmin := S.increasing.monotone (Fin.zero_le j)
          rw [S.first] at hmin
          exact hlt.trans_le hmin
        · intro j
          refine Fin.cases ?_ (fun k => ?_) j
          · change P (t 0) (S.time 0)
            rw [S.first]
            exact hP 0
          · simpa only [Fin.castSucc_succ, Fin.cons_succ] using S.valid k

/-- Compactness gives an actual subdivision subordinate to any open cover. -/
theorem intervalSubdivision_of_open_cover {ι : Type*} {P : ℝ → ℝ → Prop}
    {a b : ℝ} (hab : a ≤ b) (c : ι → Set (Icc a b))
    (hc : ∀ i, IsOpen (c i)) (hcover : univ ⊆ ⋃ i, c i)
    (hP : ∀ i (x y : Icc a b), Icc x y ⊆ c i → P x y) :
    ∃ n, Nonempty (IntervalSubdivision P a b n) := by
  obtain ⟨t, ht0, hmono, ⟨m, hm⟩, hlinks⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hc hcover
  obtain ⟨n, _, ⟨S⟩⟩ := intervalSubdivision_of_monotone
    (fun j : Fin (m + 1) => (t j.val : ℝ))
    (fun i j hij => hmono hij) (fun j => by
      obtain ⟨i, hi⟩ := hlinks j.val
      exact hP i _ _ hi)
  refine ⟨n, ⟨{ S with first := ?_, last := ?_ }⟩⟩
  · exact S.first.trans ht0
  · exact S.last.trans (hm m le_rfl)

/-- Merging two adjacent links removes their common cut. -/
theorem IntervalSubdivision.merge {P : ℝ → ℝ → Prop} {a b : ℝ} {m : ℕ}
    (S : IntervalSubdivision P a b (m + 2)) (k : Fin (m + 1))
    (hmerge : P (S.time k.castSucc.castSucc) (S.time k.succ.succ)) :
    Nonempty (IntervalSubdivision P a b (m + 1)) := by
  let p : Fin (m + 3) := k.succ.castSucc
  refine ⟨{
    time := p.removeNth S.time
    first := ?_
    last := ?_
    increasing := S.increasing.removeNth p
    valid := ?_ }⟩
  · rw [Fin.removeNth_apply, Fin.succAbove_of_castSucc_lt _ _ (by simp_all only [p, Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last]; omega)]
    exact S.first
  · rw [Fin.removeNth_apply, Fin.succAbove_of_le_castSucc _ _ (by simp_all only [p, Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last]; omega)]
    exact S.last
  · intro j
    simp only [Fin.removeNth_apply]
    rcases lt_trichotomy j k with hj | rfl | hj
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp_all only [p, Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last]; omega),
        Fin.succAbove_of_castSucc_lt _ _ (by simp_all only [p, Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last]; omega)]
      exact S.valid j.castSucc
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp_all only [p, Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last]; omega),
        Fin.succAbove_of_le_castSucc _ _ (by simp_all only [p, Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last]; omega)]
      exact hmerge
    · rw [Fin.succAbove_of_le_castSucc _ _ (by simp_all only [p, Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last]; omega),
        Fin.succAbove_of_le_castSucc _ _ (by simp_all only [p, Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last]; omega)]
      exact S.valid j.succ

theorem IntervalSubdivision.merge_adjacent {P : ℝ → ℝ → Prop} {a b : ℝ} {n : ℕ}
    (S : IntervalSubdivision P a b n) (k : ℕ) (hk : k + 2 ≤ n)
    (hmerge : P (S.time ⟨k, by omega⟩) (S.time ⟨k + 2, by omega⟩)) :
    ∃ m < n, Nonempty (IntervalSubdivision P a b m) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ m => exact ⟨m + 1, by omega, S.merge ⟨k, by omega⟩ hmerge⟩

/-- A shortest subdivision has at most three links per event, with one extra link. -/
theorem exists_bounded_intervalSubdivision {P : ℝ → ℝ → Prop} {a b : ℝ}
    (E : Finset ℝ) (hexists : ∃ n, Nonempty (IntervalSubdivision P a b n))
    (hfree : ∀ x y, a ≤ x → x < y → y ≤ b →
      (∀ t ∈ E, t ∉ Icc x y) → P x y) :
    ∃ n ≤ 3 * E.card + 1, Nonempty (IntervalSubdivision P a b n) := by
  classical
  generalize hnval : Nat.find hexists = n
  have hspec : Nonempty (IntervalSubdivision P a b n) := hnval ▸ Nat.find_spec hexists
  obtain ⟨S⟩ := hspec
  have hminimal (m : ℕ) (hm : m < n) : ¬ Nonempty (IntervalSubdivision P a b m) :=
    Nat.find_min hexists (hm.trans_eq hnval.symm)
  refine ⟨n, ?_, ⟨S⟩⟩
  by_contra hn
  have hn' : 3 * E.card + 2 ≤ n := by omega
  let leftIndex (j : Fin (E.card + 1)) : Fin (n + 1) := ⟨3 * j.val, by omega⟩
  let rightIndex (j : Fin (E.card + 1)) : Fin (n + 1) := ⟨3 * j.val + 2, by omega⟩
  have hevent (j : Fin (E.card + 1)) : ∃ t ∈ E,
      t ∈ Icc (S.time (leftIndex j)) (S.time (rightIndex j)) := by
    by_contra h
    have hnone : ∀ t ∈ E,
        t ∉ Icc (S.time (leftIndex j)) (S.time (rightIndex j)) := by
      simpa only [not_exists, not_and] using h
    have hleft : a ≤ S.time (leftIndex j) := by
      exact S.first.symm.le.trans (S.increasing.monotone (Fin.zero_le _))
    have hright : S.time (rightIndex j) ≤ b := by
      exact (S.increasing.monotone (Fin.le_last _)).trans S.last.le
    have hP := hfree _ _ hleft (S.increasing (by change 3 * j.val < 3 * j.val + 2; omega))
      hright hnone
    obtain ⟨m, hm, hmS⟩ := S.merge_adjacent (3 * j.val) (by omega) hP
    exact hminimal m hm hmS
  choose f hfE hf using hevent
  let g : Fin (E.card + 1) → E := fun j => ⟨f j, hfE j⟩
  have hinj : Function.Injective g := by
    intro i j hij
    have heq : f i = f j := congrArg Subtype.val hij
    have hnot (hij' : i < j) : False := by
      have htime : S.time (rightIndex i) < S.time (leftIndex j) :=
        S.increasing (by change 3 * i.val + 2 < 3 * j.val; omega)
      have hi := (hf i).2
      have hj := (hf j).1
      linarith
    rcases lt_trichotomy i j with hij' | hij' | hij'
    · exact (hnot hij').elim
    · exact hij'
    · have htime : S.time (rightIndex j) < S.time (leftIndex i) :=
        S.increasing (by change 3 * j.val + 2 < 3 * i.val; omega)
      have hi := (hf i).1
      have hj := (hf j).2
      exfalso
      linarith
  have hcard := Fintype.card_le_of_injective g hinj
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  omega

end Hilbert16.BoundaryPassages
