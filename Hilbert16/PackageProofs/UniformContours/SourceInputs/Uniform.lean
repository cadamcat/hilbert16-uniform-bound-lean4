import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimates.Construction.RealGood
import Hilbert16.PackageProofs.PathEstimates.Construction.RealInduction
import Hilbert16.PackageProofs.PathEstimates.Construction.RealPaths
import Hilbert16.PackageProofs.PathEstimates.Construction.Tail
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Buffered
import Hilbert16.PackageProofs.RetainedContours.Construction.Contour
import Hilbert16.PackageProofs.RetainedContours.Construction.Geometry
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
import Hilbert16.PackageProofs.RetainedContours.Construction.Nesting
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.PackageProofs.UniformContours.SourceInputs.Compat
import Hilbert16.PackageProofs.UniformContours.SourceInputs.UniformError
import Hilbert16.PackageProofs.UniformContours.SourceInputs.UniformRegime
import Hilbert16.PackageProofs.UniformContours.SourceInputs.UniformRows
/-!
# Uniform contours over a tail of anchors

For controlled variations of the explicit paths of a saturated sequence, with
backgrounds controlled to Taylor order at least two, the contour construction
holds on every path of a tail of anchors with common constants, powers and
error modulus, and the first room contains each anchor.
-/

noncomputable section

namespace Hilbert16.PackageProofs.UniformContours

open Hilbert16.PackageProofs.RetainedContours
open Hilbert16.Blueprint Hilbert16.PackageProofs.PathEstimates
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J N : ℕ} {V : ControlledPathVariations X J}

/-- Node values are eventually large enough for the background comparison. -/
theorem uniform_num (hA : Saturated A) (hJ : 1 ≤ J) (c : ℝ) :
    Tail (startOf V) (fun q u => ∀ i : Fin m,
      c * Real.sqrt ((V.path q).referenceLog i u) ≤ (V.path q).referenceLog i u) := by
  have hall : ∀ i, Good V 1 i := good_all hA le_rfl hJ
  have hexp : Tail (startOf V) (fun q u => ∀ i, Real.exp u ≤ pathLog V q i u) :=
    Tail.all fun i => (hall i).exp_le
  refine (hexp.and (Tail.start_ge (tendsto_startOf V) (c ^ 2 + 1))).mono
    fun q u _ ⟨he, hs⟩ i => ?_
  have hf : c ^ 2 + 1 ≤ (V.path q).referenceLog i u := by
    have := Real.add_one_le_exp u; have := he i; simp only [pathLog] at this; linarith
  have hf0 : 0 ≤ (V.path q).referenceLog i u := by nlinarith
  have hs := Real.sqrt_nonneg ((V.path q).referenceLog i u)
  have hss := Real.sq_sqrt hf0
  have hcs : c ≤ Real.sqrt ((V.path q).referenceLog i u) := by
    rcases le_or_gt c 0 with h | h
    · linarith
    · rw [show c = Real.sqrt (c ^ 2) from (Real.sqrt_sq h.le).symm]
      exact Real.sqrt_le_sqrt (by linarith)
  calc c * Real.sqrt ((V.path q).referenceLog i u)
      ≤ Real.sqrt ((V.path q).referenceLog i u) * Real.sqrt ((V.path q).referenceLog i u) :=
        mul_le_mul_of_nonneg_right hcs hs
    _ = (V.path q).referenceLog i u := Real.mul_self_sqrt hf0

end Hilbert16.PackageProofs.UniformContours

namespace Hilbert16.PackageProofs.UniformContours

open Hilbert16.PackageProofs.RetainedContours
open Hilbert16.Blueprint Hilbert16.PackageProofs.PathEstimates
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J N : ℕ} {V : ControlledPathVariations X J}

/-- The common error modulus of a tail. -/
def tailError (U : UniformPathEstimates V N) (first : ℕ) (hfirst : U.first ≤ first)
    (hgaps : ∀ M, Tail (startOf V) (fun q u => ∀ i l : Fin m, i < l →
      M ≤ (V.path q).referenceLog i u - (V.path q).referenceLog l u)) : VanishingModulus where
  value u := U.error.value u + (U.exceptional_error 8).value u +
    gapSup V U.constant U.polylogPower first u
  nonnegative u := by
    have := U.error.nonnegative u; have := (U.exceptional_error 8).nonnegative u
    have := gapSup_nonneg (V := V) U.constant U.polylogPower first u; linarith
  tends_zero := by
    have h1 := U.error.tends_zero
    have h2 := (U.exceptional_error 8).tends_zero
    have h3 := tendsto_gapSup U U.constant_positive.le U.polylogPower hfirst hgaps
    simpa using (h1.add h2).add h3

/-- Uniform contours for a saturated sequence and Taylor order at least two. -/
theorem uniform_contours_of_saturated (U : UniformPathEstimates V N) (hB : 0 < B)
    (weight power : ℝ) (hweight : 0 < weight) (hpower : 2 ≤ power ∧ power ≤ 4)
    (epsilonCeiling : Fin m → ℝ) (hepsilon : ∀ j, 0 < epsilonCeiling j)
    (hA : Saturated A) (hJ : 2 ≤ J) :
    Nonempty (UniformContourConstruction U weight power epsilonCeiling) := by
  have hJ1 : 1 ≤ J := by omega
  set ε : Fin m → ℝ := fun j => min (epsilonCeiling j) (1 / 2) with hεdef
  have hεpos : ∀ j, 0 < ε j := fun j => by
    simp only [hεdef]; have := hepsilon j; positivity
  obtain ⟨hmin0, hminh, hminle⟩ := posMin_spec hεpos
  have hεle : ∀ j, ε j ≤ 1 / 2 := fun j => min_le_right _ _
  have hεc : ∀ j, ε j ≤ epsilonCeiling j := fun j => min_le_left _ _
  set w := max weight (dominanceWeight F) with hwdef
  have hw2 : 2 ≤ w := le_trans (dominanceWeight_ge F) (le_max_right _ _)
  set β0 := 2 * V.constant with hβ0
  have hβ00 : 0 ≤ β0 := by have := V.constant_positive; rw [hβ0]; positivity
  have tR := uniform_regime hA hJ1 U (w := w) (by linarith) hmin0
  have tRow := uniform_rows (V := V) hA hJ1
  have tNum := uniform_num (V := V) hA hJ1 (8 * β0 * 4 ^ (J + 1))
  obtain ⟨q1, hq1⟩ := (tR.and tRow).and tNum
  have hall : ∀ i, Good V 1 i := good_all hA le_rfl hJ1
  have hgaps : ∀ M, Tail (startOf V) (fun q u => ∀ i l : Fin m, i < l →
      M ≤ (V.path q).referenceLog i u - (V.path q).referenceLog l u) := by
    intro M
    have : Tail (startOf V) (fun q u => ∀ p : Fin m × Fin m, p.1 < p.2 →
        M ≤ gapFun V q p.1 p.2 u) := by
      apply Tail.all; intro p
      by_cases hp : p.1 < p.2
      · exact ((hall p.1).gap_large p.2 hp M).mono fun q u _ h _ => h
      · exact Tail.of_forall fun q u _ h => absurd h hp
    exact this.mono fun q u _ h i l hil => h (i, l) hil
  set first := max U.first q1 with hfirstdef
  have hfirst : U.first ≤ first := le_max_left _ _
  have hfq1 : ∀ q, first ≤ q → q1 ≤ q := fun q h => (le_max_right _ _).trans h
  set E := tailError U first hfirst hgaps with hE
  -- the standing setup of each path of the tail
  let T : ∀ q (h : first ≤ q), Setup (U.estimate q (hfirst.trans h)) := fun q h =>
    { C := U.constant, Pw := U.polylogPower, w := w, K := power, ε := ε, εmin := posMin ε,
      S0 := startOf V q, hC := U.bound q _, hP := U.polylog_bound q _, hw := V.width_large,
      hwt := hw2, hK2 := hpower.1, hK4 := hpower.2, hεmin := hmin0, hεh := hminh,
      hε := fun j => ⟨hminle j, join_of_half hmin0 hminh (hεle j)⟩, hS0 := le_refl _,
      regime := fun u hu => (hq1 q (hfq1 q h) u hu).1.1 (hfirst.trans h) }
  have hcompat : ∀ q (h : first ≤ q), BandCompatible (U.estimate q (hfirst.trans h)) (T q h).S0 := by
    intro q h
    refine compat_of_backgrounds V.width_large hJ hβ00 (rowConst_nonneg F)
      (fun u hu => (T q h).regime u hu) (fun u hu => (hq1 q (hfq1 q h) u hu).1.2)
      (fun u hu => (hq1 q (hfq1 q h) u hu).2) ?_
    intro σ j hj u hu t ht0 ht2 i hji hfr
    have hR := (T q h).regime u hu
    have hΛ := hR.rate_pos' j
    set j' : Fin m := ⟨j.val + 1, hj⟩
    have hjj' : j < j' := by simp [j', Fin.lt_def]
    have hΛ' := hR.rate_lt hjj'
    have hΛ'0 := hR.rate_pos' j'
    have hta : |t| ≤ 2 / (V.path q).rate j u := by rw [abs_of_nonneg ht0]; exact ht2
    have hr : atHeight σ u t ∈ angularRange (V.path q) j V.width ((V.path q).anchor - B) :=
      (mem_angularRange_atHeight σ).2 ⟨hR.start_lt, in_range hR V.width_large hta⟩
    have hta' : |t| ≤ 2 / (V.path q).rate j' u :=
      hta.trans (div_le_div_of_nonneg_left (by norm_num) hΛ'0 hΛ'.le)
    have hr' : atHeight σ u t ∈ angularRange (V.path q) j' V.width ((V.path q).anchor - B) :=
      (mem_angularRange_atHeight σ).2 ⟨hR.start_lt, in_range hR V.width_large hta'⟩
    have := background_close V q (U.first_after.trans (hfirst.trans h)) σ hr hr' i
    rw [abs_of_nonneg ht0] at this
    exact this
  have hdom : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ w := fun r j hpos _ =>
    (dominanceWeight_dom F r j hpos).trans (le_max_right _ _)
  have hEc : ∀ q (h : first ≤ q), ErrorControl (T q h) E := by
    intro q h
    refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu i l hil => ?_⟩
    · show (U.estimate q _).error.value u ≤ U.error.value u + (U.exceptional_error 8).value u +
        gapSup V U.constant U.polylogPower first u
      have := U.error_bound q (hfirst.trans h) u
      have := (U.exceptional_error 8).nonnegative u
      have := gapSup_nonneg (V := V) U.constant U.polylogPower first u
      linarith
    · show ((U.estimate q _).exceptional_error 8).value u ≤ U.error.value u +
        (U.exceptional_error 8).value u + gapSup V U.constant U.polylogPower first u
      have := U.exceptional_error_bound q (hfirst.trans h) 8 u
      have := U.error.nonnegative u
      have := gapSup_nonneg (V := V) U.constant U.polylogPower first u
      linarith
    · show gapRatio U.constant U.polylogPower ((V.path q).referenceLog i u -
          (V.path q).referenceLog l u) ≤ U.error.value u + (U.exceptional_error 8).value u +
        gapSup V U.constant U.polylogPower first u
      have h1 := gapRatio_le_gapSum U.constant U.polylogPower (V.path q) u hil
      have h2 := le_gapSup (V := V) (C := U.constant) (Pw := U.polylogPower) h hu
      have := U.error.nonnegative u
      have := (U.exceptional_error 8).nonnegative u
      linarith
  have hS : ∀ q (h : first ≤ q), (T q h).S0 < (V.path q).anchor - B / 2 := by
    intro q h; show (V.path q).anchor - B < (V.path q).anchor - B / 2; linarith
  have hSP : ∀ q (h : first ≤ q), (V.path q).start ≤ (V.path q).anchor - B / 2 := by
    intro q h; have := V.backstep q; linarith
  exact ⟨{
    first := first
    first_after := hfirst
    construction := fun q h => (T q h).contour (hcompat q h) (hS q h) (hSP q h) hdom E (hEc q h)
      weight (le_max_left _ _) epsilonCeiling hεc (fun j hj => min_eq_left hj)
    constant := U.constant + V.width + 100
    constant_positive := by have := U.constant_positive; have := V.width_large; linarith
    bound := fun q h => le_refl _
    error := E
    error_bound := fun q h u => le_refl _
    polylogPower := U.polylogPower
    bufferPower := 8
    polylog_bound := fun q h => le_refl _
    buffer_bound := fun q h => le_refl _
    anchor_room := fun q h σ j hj => by
      have := ((T q h).geometry (hcompat q h) (hS q h) (hSP q h) hdom E (hEc q h)).root_ray j hj σ
        (V.path q).anchor (by show (V.path q).anchor - B / 2 < (V.path q).anchor; linarith)
      exact this }⟩

end Hilbert16.PackageProofs.UniformContours

#print axioms Hilbert16.PackageProofs.UniformContours.uniform_contours_of_saturated
