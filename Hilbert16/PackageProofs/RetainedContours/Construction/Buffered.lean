import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Contour
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
import Hilbert16.PackageProofs.RetainedContours.Construction.Nesting
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
/-!
# Buffered contours for compatible band determinations

For a single finite request, every estimate of the contour construction holds
sufficiently far along the path. Provided consecutive band determinations are
compatible far out, the nested good contours and buffered sides exist, with
the original lifted band determinations retained.
-/

noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- A side weight dominating every leading triangular coefficient. -/
def dominanceWeight (F : FlagSignature m k) : ℝ :=
  2 + ∑ r, ∑ j, (∑ l, |F.coefficient r l|) / |F.coefficient r j|

theorem dominanceWeight_ge (F : FlagSignature m k) : 2 ≤ dominanceWeight F := by
  unfold dominanceWeight
  have : 0 ≤ ∑ r, ∑ j, (∑ l, |F.coefficient r l|) / |F.coefficient r j| := by positivity
  linarith

theorem dominanceWeight_dom (F : FlagSignature m k) (r j : Fin m)
    (hpos : 0 < F.coefficient r j) :
    2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ dominanceWeight F := by
  unfold dominanceWeight
  have h1 : (∑ l, |F.coefficient r l|) / F.coefficient r j ≤
      ∑ j', (∑ l, |F.coefficient r l|) / |F.coefficient r j'| := by
    rw [show (∑ l, |F.coefficient r l|) / F.coefficient r j =
      (∑ l, |F.coefficient r l|) / |F.coefficient r j| by rw [abs_of_pos hpos]]
    exact Finset.single_le_sum (f := fun j' => (∑ l, |F.coefficient r l|) / |F.coefficient r j'|)
      (fun _ _ => by positivity) (Finset.mem_univ j)
  have h2 : ∑ j', (∑ l, |F.coefficient r l|) / |F.coefficient r j'| ≤
      ∑ r', ∑ j', (∑ l, |F.coefficient r' l|) / |F.coefficient r' j'| :=
    Finset.single_le_sum (f := fun r' => ∑ j', (∑ l, |F.coefficient r' l|) / |F.coefficient r' j'|)
      (fun _ _ => by positivity) (Finset.mem_univ r)
  linarith

/-- A positive lower bound for finitely many positive numbers, at most `1/2`. -/
def posMin (ε : Fin m → ℝ) : ℝ := 1 / (2 + ∑ j, 1 / ε j)

theorem posMin_spec {ε : Fin m → ℝ} (hε : ∀ j, 0 < ε j) :
    0 < posMin ε ∧ posMin ε ≤ 1 / 2 ∧ ∀ j, posMin ε ≤ ε j := by
  have hs : 0 ≤ ∑ j, 1 / ε j := Finset.sum_nonneg fun j _ => (one_div_pos.2 (hε j)).le
  refine ⟨by unfold posMin; positivity, ?_, fun j => ?_⟩
  · unfold posMin
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  · unfold posMin
    have h1 : 1 / ε j ≤ ∑ j', 1 / ε j' :=
      Finset.single_le_sum (f := fun j' => 1 / ε j') (fun j' _ => (one_div_pos.2 (hε j')).le)
        (Finset.mem_univ j)
    rw [div_le_iff₀ (by positivity)]
    have := hε j
    have : ε j * (1 / ε j) = 1 := by field_simp
    nlinarith

variable {P : FreePath F} {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}

/-- The sum of all gap ratios at one real part. -/
def gapSum (C : ℝ) (Pw : ℕ) (P : FreePath F) (u : ℝ) : ℝ :=
  ∑ p : Fin m × Fin m, if p.1 < p.2 then
    |gapRatio C Pw (P.referenceLog p.1 u - P.referenceLog p.2 u)| else 0

theorem gapSum_nonneg (C : ℝ) (Pw : ℕ) (P : FreePath F) (u : ℝ) : 0 ≤ gapSum C Pw P u :=
  Finset.sum_nonneg fun p _ => by split_ifs <;> positivity

theorem gapRatio_le_gapSum (C : ℝ) (Pw : ℕ) (P : FreePath F) (u : ℝ) {i l : Fin m}
    (hil : i < l) : gapRatio C Pw (P.referenceLog i u - P.referenceLog l u) ≤ gapSum C Pw P u := by
  unfold gapSum
  have h := Finset.single_le_sum (f := fun p : Fin m × Fin m => if p.1 < p.2 then
      |gapRatio C Pw (P.referenceLog p.1 u - P.referenceLog p.2 u)| else 0)
    (fun p _ => by split_ifs <;> positivity) (Finset.mem_univ (i, l))
  simp only [hil, if_true] at h
  exact (le_abs_self _).trans h

/-- The error modulus of a single request. -/
def requestError (H : PathEstimates P D N width start) (C : ℝ) (Pw : ℕ) (hC : 0 ≤ C) :
    VanishingModulus where
  value u := H.error.value u + (H.exceptional_error 8).value u + gapSum C Pw P u
  nonnegative u := by
    have := H.error.nonnegative u; have := (H.exceptional_error 8).nonnegative u
    have := gapSum_nonneg C Pw P u; linarith
  tends_zero := by
    have h1 := H.error.tends_zero
    have h2 := (H.exceptional_error 8).tends_zero
    have h3 : Tendsto (gapSum C Pw P) atTop (𝓝 0) := by
      have hterm : ∀ p : Fin m × Fin m, Tendsto (fun u => if p.1 < p.2 then
          |gapRatio C Pw (P.referenceLog p.1 u - P.referenceLog p.2 u)| else 0) atTop (𝓝 0) := by
        intro p
        by_cases hp : p.1 < p.2
        · simp only [hp, if_true]
          have h := (tendsto_gapRatio hC Pw).comp (H.gap_diverges p.1 p.2 hp)
          have := (continuous_abs.tendsto (0 : ℝ)).comp h
          simpa [Function.comp_def] using this
        · simp only [hp, if_false]; exact tendsto_const_nhds
      have hs := tendsto_finsetSum (Finset.univ : Finset (Fin m × Fin m)) (fun p _ => hterm p)
      simp only [Finset.sum_const_zero] at hs
      exact hs
    simpa using (h1.add h2).add h3

/-- Far along the path the quantitative regime holds. -/
theorem eventually_regime (H : PathEstimates P D N width start) {C w εmin : ℝ} (hC : 0 ≤ C)
    (hw : 0 < w) (hε : 0 < εmin) (Pw : ℕ) :
    ∀ᶠ u in atTop, Regime H C Pw w εmin u := by
  have h1 : ∀ᶠ u in atTop, ∀ i : Fin m, Qf m C w εmin Pw (P.referenceLog i u) :=
    Filter.eventually_all.2 fun i => (H.diverges i).eventually (eventually_Qf m hC hε Pw)
  have h2 : ∀ᶠ u in atTop, ∀ i l : Fin m, i < l →
      Qg m C w εmin Pw (P.referenceLog i u - P.referenceLog l u) := by
    apply Filter.eventually_all.2; intro i
    apply Filter.eventually_all.2; intro l
    by_cases hil : i < l
    · filter_upwards [(H.gap_diverges i l hil).eventually (eventually_Qg m hC hw hε Pw)]
        with u hu _ using hu
    · exact Filter.Eventually.of_forall fun u h => absurd h hil
  have h3 : ∀ᶠ u in atTop, H.error.value u ≤ 1 / 100 :=
    H.error.tends_zero.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [h1, h2, h3, eventually_gt_atTop start] with u hu1 hu2 hu3 hu4
  exact ⟨hu4, hu3, hu1, hu2⟩

/-- Nested good contours and buffered sides, for band determinations that are compatible
far out. -/
theorem buffered_contours_of_compatible {P : FreePath F} {D : Bool → Fin m → BandDetermination P}
    {N : ℕ} {width start : ℝ} (H : PathEstimates P D N width start)
    (hwidth : 4 ≤ width) (A K : ℝ) (hA : 0 < A) (hK : 2 ≤ K ∧ K ≤ 4)
    (epsilonCeiling : Fin m → ℝ) (hepsilon : ∀ j, 0 < epsilonCeiling j)
    (hcompat : ∃ S1 : ℝ, BandCompatible H S1) :
    Nonempty (ContourConstruction H A K epsilonCeiling) := by
  obtain ⟨S1, hS1⟩ := hcompat
  set ε : Fin m → ℝ := fun j => min (epsilonCeiling j) (1 / 2) with hεdef
  have hεpos : ∀ j, 0 < ε j := fun j => by
    simp only [hεdef]; have := hepsilon j; positivity
  obtain ⟨hmin0, hminh, hminle⟩ := posMin_spec hεpos
  set w := max A (dominanceWeight F) with hwdef
  have hw2 : 2 ≤ w := le_trans (dominanceWeight_ge F) (le_max_right _ _)
  have hC0 : 0 ≤ H.constant := H.constant_positive.le
  obtain ⟨S2, hS2⟩ := eventually_atTop.1
    (eventually_regime H (w := w) hC0 (by linarith) hmin0 H.polylogPower)
  set S0 := max (max S1 S2) start with hS0
  let T : Setup H :=
    { C := H.constant, Pw := H.polylogPower, w := w, K := K, ε := ε, εmin := posMin ε,
      S0 := S0, hC := le_refl _, hP := le_refl _, hw := hwidth, hwt := hw2, hK2 := hK.1,
      hK4 := hK.2, hεmin := hmin0, hεh := hminh,
      hε := fun j => ⟨hminle j, join_of_half hmin0 hminh (min_le_right _ _)⟩,
      hS0 := le_max_right _ _,
      regime := fun u hu => hS2 u (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
        hu.le) }
  have hc : BandCompatible H T.S0 := fun σ j h u hu => hS1 σ j h u
    (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hu)
  set S := max S0 P.start + 1 with hS
  have hSS : T.S0 < S := by
    show S0 < S; have := le_max_left S0 P.start; linarith
  have hSP : P.start ≤ S := by have := le_max_right S0 P.start; linarith
  have hE : ErrorControl T (requestError H H.constant H.polylogPower hC0) :=
    { angular := fun u _ => by
        show H.error.value u ≤ H.error.value u + (H.exceptional_error 8).value u +
          gapSum H.constant H.polylogPower P u
        have := (H.exceptional_error 8).nonnegative u
        have := gapSum_nonneg H.constant H.polylogPower P u; linarith
      exceptional := fun u _ => by
        show (H.exceptional_error 8).value u ≤ H.error.value u +
          (H.exceptional_error 8).value u + gapSum H.constant H.polylogPower P u
        have := H.error.nonnegative u
        have := gapSum_nonneg H.constant H.polylogPower P u; linarith
      ratio := fun u _ i l hil => by
        show gapRatio H.constant H.polylogPower (P.referenceLog i u - P.referenceLog l u) ≤
          H.error.value u + (H.exceptional_error 8).value u + gapSum H.constant H.polylogPower P u
        have := H.error.nonnegative u; have := (H.exceptional_error 8).nonnegative u
        have := gapRatio_le_gapSum H.constant H.polylogPower P u hil; linarith }
  have hdom : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ T.w := fun r j hpos _ =>
    (dominanceWeight_dom F r j hpos).trans (le_max_right _ _)
  exact ⟨T.contour hc hSS hSP hdom _ hE A (le_max_left _ _) epsilonCeiling (fun j => min_le_left _ _)
    (fun j hj => min_eq_left hj)⟩

end Hilbert16.PackageProofs.RetainedContours
