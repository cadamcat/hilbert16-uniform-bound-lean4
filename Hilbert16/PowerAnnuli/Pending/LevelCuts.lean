import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.LevelCut
import Hilbert16.PowerAnnuli.PieceCut
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.DerivativeDefinability
import Hilbert16.Preparation.Statements
/-!
# Cuts of a piece at finitely many levels

The open ranges between increasing levels `c₀ < c₁ < … < c_{n-1}` of a
definable magnitude that is continuous on physical fibers and varies on them
cut a piece into `n + 1` definable parts, open and dense in every fiber.
Source: 10-terminal.tex:9-19, 1135-1145.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The `l`-th open range of the levels `c`: above the levels of index below
`l`, below the levels of index at least `l`. -/
def levelRanges {n : ℕ} (c : Fin n → ℝ) (l : Fin (n + 1)) : Set ℝ :=
  {t | (∀ i : Fin n, (i : ℕ) < l → c i < t) ∧ (∀ i : Fin n, (l : ℕ) ≤ i → t < c i)}

private theorem levelRanges_open {n : ℕ} (c : Fin n → ℝ) (l : Fin (n + 1)) :
    IsOpen (levelRanges c l) := by
  have hlow : IsOpen (⋂ i : Fin n, if (i : ℕ) < l then Ioi (c i) else univ) := by
    have hfin : IsOpen (⋂ i ∈ (Finset.univ : Finset (Fin n)),
        if (i : ℕ) < l then Ioi (c i) else univ) :=
      isOpen_biInter_finset (s := (Finset.univ : Finset (Fin n))) (f := fun i : Fin n =>
        if (i : ℕ) < l then Ioi (c i) else univ) (by
          intro i hi
          split_ifs <;> simp [isOpen_Ioi])
    convert hfin using 1 <;> ext x <;> simp
  have hhigh : IsOpen (⋂ i : Fin n, if (l : ℕ) ≤ i then Iio (c i) else univ) := by
    have hfin : IsOpen (⋂ i ∈ (Finset.univ : Finset (Fin n)),
        if (l : ℕ) ≤ i then Iio (c i) else univ) :=
      isOpen_biInter_finset (s := (Finset.univ : Finset (Fin n))) (f := fun i : Fin n =>
        if (l : ℕ) ≤ i then Iio (c i) else univ) (by
          intro i hi
          split_ifs <;> simp [isOpen_Iio])
    convert hfin using 1 <;> ext x <;> simp
  have hEq : levelRanges c l =
      (⋂ i : Fin n, if (i : ℕ) < l then Ioi (c i) else univ) ∩
        (⋂ i : Fin n, if (l : ℕ) ≤ i then Iio (c i) else univ) := by
    ext t
    simp [levelRanges]
  rw [hEq]
  exact hlow.inter hhigh

private theorem levelRanges_definable {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {g : Space (a + 2) → ℝ}
    (hdef : Preparation.GloballySubanalyticOn P.region g)
    {n : ℕ} (c : Fin n → ℝ) (l : Fin (n + 1)) :
    Preparation.GloballySubanalytic (P.region ∩ {x | g x ∈ levelRanges c l}) := by
  have hlt (r : ℝ) :
      Preparation.GloballySubanalytic (P.region ∩ {x | g x < r}) := by
    have h := ((Preparation.GloballySubanalyticOn.const P.region_definable r).sub hdef
      P.region_definable).positive
    convert h using 1
    ext x
    simp [sub_pos]
  have hgt (r : ℝ) :
      Preparation.GloballySubanalytic (P.region ∩ {x | r < g x}) := by
    have h := (hdef.sub (Preparation.GloballySubanalyticOn.const P.region_definable r)
      P.region_definable).positive
    convert h using 1
    ext x
    simp [sub_pos]
  let T : Option (Fin n) → Set (Space (a + 2)) := fun oi =>
    match oi with
    | none => P.region
    | some i => {x | x ∈ P.region ∧ ((i : ℕ) < l → c i < g x) ∧
        ((l : ℕ) ≤ i → g x < c i)}
  have hT (oi : Option (Fin n)) : Preparation.GloballySubanalytic (T oi) := by
    cases oi with
    | none => exact P.region_definable
    | some i =>
      change Preparation.GloballySubanalytic
        {x | x ∈ P.region ∧ ((i : ℕ) < l → c i < g x) ∧
          ((l : ℕ) ≤ i → g x < c i)}
      by_cases hil : (i : ℕ) < l
      · have hnot : ¬ (l : ℕ) ≤ i := by omega
        convert hgt (c i) using 1
        ext x
        simp [hil, hnot]
      · have hli : (l : ℕ) ≤ i := by omega
        convert hlt (c i) using 1
        ext x
        simp [hil, hli]
  have hEq : P.region ∩ {x | g x ∈ levelRanges c l} = ⋂ oi : Option (Fin n), T oi := by
    ext x
    simp only [Set.mem_iInter, T, Set.mem_setOf_eq, Set.mem_inter_iff, levelRanges]
    constructor
    · rintro ⟨hx, hlow, hhigh⟩ oi
      cases oi with
      | none => exact hx
      | some i => exact ⟨hx, hlow i, hhigh i⟩
    · intro h
      refine ⟨h none, ?_, ?_⟩
      · intro i
        exact (h (some i)).2.1
      · intro i
        exact (h (some i)).2.2
  have hAll : Preparation.GloballySubanalytic (⋂ oi : Option (Fin n), T oi) :=
    Preparation.GloballySubanalytic.iInter hT
  rw [hEq]
  exact hAll

private theorem levelRanges_or_level {n : ℕ} (c : Fin n → ℝ) (hc : StrictMono c)
    (y : ℝ) : (∃ l : Fin (n + 1), y ∈ levelRanges c l) ∨ ∃ i : Fin n, y = c i := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun i => y ≤ c i
  by_cases hs : s.Nonempty
  · let i : Fin n := s.min' hs
    have hi : y ≤ c i := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
    have hbelow (j : Fin n) (hj : (j : ℕ) < (i : ℕ)) : c j < y := by
      have hji : j < i := by omega
      by_contra hnot
      have hjmem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_of_not_gt hnot⟩
      have hmin : i ≤ j := Finset.min'_le s j hjmem
      omega
    rcases lt_or_eq_of_le hi with hyi | hyi
    · let l : Fin (n + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      refine Or.inl ⟨l, ?_⟩
      constructor
      · intro j hj
        have hj' : (j : ℕ) < (i : ℕ) := by simpa [l] using hj
        exact hbelow j hj'
      · intro j hj
        have hij : i ≤ j := by omega
        rcases eq_or_lt_of_le hij with heq | hlt
        · subst j
          exact hyi
        · exact lt_trans hyi (hc hlt)
    · exact Or.inr ⟨i, hyi⟩
  · let l : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    refine Or.inl ⟨l, ?_⟩
    constructor
    · intro i hi
      have hnot : ¬ y ≤ c i := by
        intro hle
        have himem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩
        exact hs ⟨i, himem⟩
      exact lt_of_not_ge hnot
    · intro i hi
      have hi' : (i : ℕ) < n := i.isLt
      have hln : n ≤ (i : ℕ) := by simpa [l] using hi
      omega

/- Proof sketch. As in `cutCatalogs_of_two_levels`. Each range is a finite
intersection of open half-lines, so the cut sets are open in fibers
(`ContinuousOn.isOpen_inter_preimage`) and definable (finite intersections of
the strict super- and sub-level sets, as in `twoLevel_definable`). Density: a
fiber value `y = g x` that lies in no range equals some level `c i` (for strictly
increasing levels, the ranges and the levels partition `ℝ`); by `hvar` every
neighbourhood of the fiber point contains a fiber point with a different
value, and points with value within `r = min gap / 2` of `y` but `≠ y` lie in a
range, so the point is in the closure of the union of the cuts. Each cut has
the given cover. -/
theorem cutCatalogs_of_levels {P : ScalarIdentityPiece A} (g : Space (a + 2) → ℝ)
    (hcont : ∀ p, ContinuousOn (fun z : Plane => g (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region})
    (hdef : Preparation.GloballySubanalyticOn P.region g) (hvar : VariesOnFibers P g)
    {n : ℕ} (c : Fin n → ℝ) (hc : StrictMono c)
    (h : ∀ l : Fin (n + 1), CoversClass P (StaysIn (A := A) {x | g x ∈ levelRanges c l})) :
    CutCatalogs P := by
  let S : Fin (n + 1) → Set (Space (a + 2)) := fun l => {x | g x ∈ levelRanges c l}
  have hfib : ∀ l p, IsOpen {z : Plane |
      Fin.append p (planeCoordinates z) ∈ P.region ∩ S l} := fun l p => by
    change IsOpen {z : Plane |
      Fin.append p (planeCoordinates z) ∈ P.region ∩ {x | g x ∈ levelRanges c l}}
    exact (hcont p).isOpen_inter_preimage (P.region_fiber_open p) (levelRanges_open c l)
  have hdef' : ∀ l, Preparation.GloballySubanalytic (P.region ∩ S l) := fun l => by
    change Preparation.GloballySubanalytic
      (P.region ∩ {x | g x ∈ levelRanges c l})
    exact levelRanges_definable hdef c l
  refine ⟨n + 1, S, hfib, hdef', ?_, ?_⟩
  · intro p z hz
    simp only [mem_ofPred_eq] at hz
    set y := g (Fin.append p (planeCoordinates z)) with hy
    by_cases hin : ∃ l, y ∈ levelRanges c l
    · obtain ⟨l, hl⟩ := hin
      exact mem_iUnion.mpr ⟨l, subset_closure ⟨hz, hl⟩⟩
    · push Not at hin
      obtain hrange | ⟨i, hyi⟩ := levelRanges_or_level c hc y
      · obtain ⟨l, hl⟩ := hrange
        exact (hin l hl).elim
      let D : Finset (Fin n) := Finset.univ.erase i
      let values : Finset ℝ := insert 1 (D.image fun j => |c j - y|)
      have hvalues : values.Nonempty := by simp [values]
      let m : ℝ := values.min' hvalues
      have hmpos : 0 < m := by
        change 0 < values.min' hvalues
        have hmem := Finset.min'_mem values hvalues
        simp only [values, Finset.mem_insert] at hmem
        rcases hmem with hone | hdist
        · have hone' : values.min' hvalues = 1 := by simpa [values] using hone
          rw [hone']
          norm_num
        · obtain ⟨j, hj, hdist⟩ := Finset.mem_image.mp hdist
          have hdist' : |c j - y| = values.min' hvalues := by simpa [values] using hdist
          rw [← hdist']
          apply abs_pos.mpr
          intro heq
          have hcEq : c j = c i := by
            calc
              c j = y := sub_eq_zero.mp heq
              _ = c i := hyi
          exact (Finset.mem_erase.mp hj).1 (hc.injective hcEq)
      let r : ℝ := m / 2
      have hrpos : 0 < r := by
        dsimp [r]
        exact div_pos hmpos (by norm_num)
      have hrle (j : Fin n) (hji : j ≠ i) : r ≤ |c j - y| := by
        have hjD : j ∈ D := by simp [D, hji]
        have hjv : |c j - y| ∈ values := by
          apply Finset.mem_insert_of_mem
          exact Finset.mem_image.mpr ⟨j, hjD, rfl⟩
        have hmin := Finset.min'_le values |c j - y| hjv
        dsimp [r, m]
        calc
          values.min' hvalues / 2 ≤ |c j - y| / 2 := by gcongr
          _ ≤ |c j - y| := by nlinarith [abs_nonneg (c j - y)]
      have hpunct : ∀ y', |y' - y| < r → y' ≠ y → ∃ l, y' ∈ levelRanges c l := by
        intro y' hy' hne
        have hnotLevel : ∀ j : Fin n, y' ≠ c j := by
          intro j
          by_cases hji : j = i
          · subst j
            intro heq
            exact hne (heq.trans hyi.symm)
          · intro heq
            have hdist := hrle j hji
            rw [heq] at hy'
            linarith
        rcases levelRanges_or_level c hc y' with hrange | ⟨j, hj⟩
        · exact hrange
        · exact (hnotLevel j hj).elim
      have hO : IsOpen ({w : Plane | Fin.append p (planeCoordinates w) ∈ P.region} ∩
          (fun w : Plane => g (Fin.append p (planeCoordinates w))) ⁻¹' Metric.ball y r) :=
        (hcont p).isOpen_inter_preimage (P.region_fiber_open p) Metric.isOpen_ball
      have hcl : z ∈ closure (⋃ l, {w : Plane |
          Fin.append p (planeCoordinates w) ∈ P.region ∩ S l}) := by
        rw [mem_closure_iff]
        intro o ho hzo
        obtain ⟨w, hwo, hw, hne⟩ := hvar p z hz (o ∩ ({w : Plane |
          Fin.append p (planeCoordinates w) ∈ P.region} ∩
          (fun w : Plane => g (Fin.append p (planeCoordinates w))) ⁻¹' Metric.ball y r))
          ((ho.inter hO).mem_nhds ⟨hzo, hz, Metric.mem_ball_self hrpos⟩)
        have hball : |g (Fin.append p (planeCoordinates w)) - y| < r := by
          have := hwo.2.2
          simpa [Real.dist_eq] using this
        obtain ⟨l, hl⟩ := hpunct _ hball hne
        exact ⟨w, hwo.1, mem_iUnion.mpr ⟨l, hw, hl⟩⟩
      rw [closure_iUnion_of_finite] at hcl
      exact hcl
  · intro l
    simpa [S] using h l

end Hilbert16.PowerAnnuli
