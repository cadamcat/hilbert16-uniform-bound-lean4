import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Calculus.RegularBlocks
import Hilbert16.CleanRoom.Calculus.RegularPathEstimates
import Hilbert16.CleanRoom.Calculus.RegularRealControl
import Hilbert16.FlagContours.Band
import Hilbert16.FlagContours.Buffered
import Hilbert16.FlagContours.Compat
import Hilbert16.FlagContours.Contour
import Hilbert16.FlagContours.Geometry
import Hilbert16.FlagContours.Nesting
import Hilbert16.FlagContours.Propagation
import Hilbert16.FlagContours.Regime
import Hilbert16.FlagContours.Room
import Hilbert16.FlagContours.RoomEst
import Hilbert16.FlagContours.Slice
import Hilbert16.FlagContours.Uniform
import Hilbert16.FlagContours.UniformError
import Hilbert16.FlagContours.UniformRegime
import Hilbert16.FlagContours.UniformRows
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Tail
import Hilbert16.OneRateLayers.PathSupply.SeedContours
import Hilbert16.OneRateLayers.PathSupply.SeedKinds
/-! # Uniform contours of the paths of a regular sequence

The contour construction and the common far comparisons read the uniform real control of the paths only.
Source: `02-flags.tex:581–727`; `03-separation.tex:91–109`; `04-calculus.tex:59–72`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FlagPaths.RegularBlocks

open Hilbert16.Blueprint Hilbert16.FlagContours Hilbert16.OneRateLayers.PathSupply
open Set Filter
open scoped Topology

section Regime

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J N : ℕ} {V : ControlledPathVariations X J}

/-- The regime holds uniformly on a tail of anchors. -/
theorem uniform_regime (hA : RegularBlocks A) (hJ : 1 ≤ J) (U : UniformPathEstimates V N)
    {w εmin : ℝ} (hw : 0 < w) (hε : 0 < εmin) :
    Tail (startOf V) (fun q u => ∀ h : U.first ≤ q,
      Regime (U.estimate q h) U.constant U.polylogPower w εmin u) := by
  have hall : ∀ i, Good V 1 i := good_all hA le_rfl hJ
  have hC0 : 0 ≤ U.constant := U.constant_positive.le
  obtain ⟨F0, hF0⟩ := eventually_atTop.1 (eventually_Qf m hC0 hε U.polylogPower (w := w))
  obtain ⟨G0, hG0⟩ := eventually_atTop.1 (eventually_Qg m hC0 hw hε U.polylogPower)
  obtain ⟨u0, hu0⟩ := eventually_atTop.1 (U.error.tends_zero.eventually
    (ge_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num)))
  obtain ⟨u1, hu1⟩ := eventually_atTop.1 (eventually_exp_ge F0)
  have h1 : Tail (startOf V) (fun q u => ∀ i, Real.exp u ≤ pathLog V q i u) :=
    Tail.all fun i => (hall i).exp_le
  have h2 : Tail (startOf V) (fun q u => ∀ p : Fin m × Fin m, p.1 < p.2 →
      G0 ≤ gapFun V q p.1 p.2 u) := by
    apply Tail.all
    intro p
    by_cases hp : p.1 < p.2
    · exact ((hall p.1).gap_large p.2 hp G0).mono fun q u _ h _ => h
    · exact Tail.of_forall fun q u _ h => absurd h hp
  have h3 := Tail.start_ge (tendsto_startOf V) (max u0 u1)
  refine ((h1.and h2).and h3).mono fun q u hu ⟨⟨hexp, hgap⟩, hst⟩ hq => ?_
  refine ⟨hu, ?_, fun i => ?_, fun i l hil => ?_⟩
  · exact ((U.error_bound q hq u).trans (hu0 u (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hst))))
  · apply hF0
    exact (hu1 u (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hst))).trans (hexp i)
  · exact hG0 _ (hgap (i, l) hil)

/-- Row bounds hold uniformly on a tail of anchors. -/
theorem uniform_rows (hA : RegularBlocks A) (hJ : 1 ≤ J) :
    Tail (startOf V) (fun q u => RowBounds F (V.path q) (rowConst F) u) := by
  have hall : ∀ i, Good V 1 i := good_all hA le_rfl hJ
  set a := invLeadMass F + 1 with ha
  have ha0 : 0 < a := by have := invLeadMass_nonneg F; linarith
  obtain ⟨X1, hX1⟩ := eventually_atTop.1 (eventually_wt_log_le a (4 * rowConst F) ha0)
  -- uniform facts
  have hlead : Tail (startOf V) (fun q u => ∀ i (hi : i ∉ Set.range F.freeNode),
      3 / 4 * F.coefficient i (leadingOf i hi) * Real.exp (pathLog V q (leadingOf i hi) u) ≤
        pathLog V q i u) := by
    apply Tail.all; intro i
    by_cases hi : i ∉ Set.range F.freeNode
    · exact ((hall i).leading hi).mono fun q u _ h hi' => h.1
    · exact Tail.of_forall fun q u _ hi' => absurd hi' hi
  have hgap : Tail (startOf V) (fun q u => ∀ p : Fin m × Fin m, p.1 < p.2 →
      0 ≤ gapFun V q p.1 p.2 u) := by
    apply Tail.all; intro p
    by_cases hp : p.1 < p.2
    · exact ((hall p.1).gap_large p.2 hp 0).mono fun q u _ h _ => h
    · exact Tail.of_forall fun q u _ h => absurd h hp
  have hexp : Tail (startOf V) (fun q u => ∀ i, Real.exp u ≤ pathLog V q i u) :=
    Tail.all fun i => (hall i).exp_le
  have hst := Tail.start_ge (tendsto_startOf V) (max X1 1)
  refine (((hlead.and hgap).and hexp).and hst).mono fun q u hu ⟨⟨⟨hl, hg⟩, he⟩, hs⟩ => ?_
  intro i hi l hcl
  set ld := leadingOf i hi with hld
  have hLC : LeadingChild F i ld := leadingChild_leadingOf hi
  have hcpos : 0 < F.coefficient i ld := hLC.2.2.1
  have hlel : ld ≤ l := by
    by_contra h
    exact hcl (hLC.2.2.2 l (lt_of_not_ge h))
  have hfl_le : (V.path q).referenceLog l u ≤ (V.path q).referenceLog ld u := by
    rcases hlel.lt_or_eq with h | h
    · have := hg (ld, l) h; simp only [gapFun, pathLog] at this; linarith
    · rw [h]
  have hfx : ∀ i', max X1 1 ≤ (V.path q).referenceLog i' u := by
    intro i'
    have h1 := he i'
    have h2 : max X1 1 ≤ Real.exp u := by
      have := Real.add_one_le_exp u; linarith
    exact h2.trans h1
  have hfi1 : 1 ≤ (V.path q).referenceLog i u := (le_max_right _ _).trans (hfx i)
  have hfl1 : 1 ≤ (V.path q).referenceLog l u := (le_max_right _ _).trans (hfx l)
  have hli := hl i hi
  simp only [pathLog] at hli
  rw [← hld] at hli
  -- `e^{f_ld} ≤ (4/(3c)) f_i`
  have hexpld : Real.exp ((V.path q).referenceLog ld u) ≤
      4 / (3 * F.coefficient i ld) * (V.path q).referenceLog i u := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hinv := inv_lead_le F hcpos
  have hmass := row_mass_le F i
  have hmass0 : 0 ≤ ∑ l', |F.coefficient i l'| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  constructor
  · -- `e^{f_l + 1} Σ|c| ≤ rowConst f_i`
    have h1 : Real.exp ((V.path q).referenceLog l u + 1) ≤
        Real.exp 1 * (4 / (3 * F.coefficient i ld) * (V.path q).referenceLog i u) := by
      rw [Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 hfl_le).trans hexpld) (by positivity)
    unfold rowConst
    calc Real.exp ((V.path q).referenceLog l u + 1) * (∑ l', |F.coefficient i l'|)
        ≤ Real.exp 1 * (4 / (3 * F.coefficient i ld) * (V.path q).referenceLog i u) *
          (∑ i', ∑ l', |F.coefficient i' l'|) :=
          mul_le_mul h1 hmass hmass0 (by positivity)
      _ ≤ Real.exp 1 * (invLeadMass F * (V.path q).referenceLog i u) *
          (∑ i', ∑ l', |F.coefficient i' l'|) := by
          apply mul_le_mul_of_nonneg_right _ (le_trans hmass0 hmass)
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
          exact mul_le_mul_of_nonneg_right hinv (by linarith)
      _ = _ := by ring
  · -- `4 rowConst wt(f_l) ≤ √f_i`
    apply hX1 _ ((le_max_left _ _).trans (hfx i)) _ hfl1
    calc (V.path q).referenceLog l u ≤ (V.path q).referenceLog ld u := hfl_le
      _ ≤ Real.log (4 / (3 * F.coefficient i ld) * (V.path q).referenceLog i u) := by
          rw [← Real.exp_le_exp, Real.exp_log (by positivity)]; exact hexpld
      _ ≤ Real.log (a * (V.path q).referenceLog i u) := by
          apply Real.log_le_log (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          rw [ha]; linarith

/-- Node values are eventually large enough for the background comparison. -/
theorem uniform_num (hA : RegularBlocks A) (hJ : 1 ≤ J) (c : ℝ) :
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

end Regime

/-- The uniform contour construction of a regular sequence, with its rooms
starting at `anchor - B / 2` and the side weight `max weight (dominanceWeight F)`. -/
theorem exists_uniformContours {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F}
    {B : ℝ} {X : ExplicitFlagPaths A B} {J N : ℕ} {V : ControlledPathVariations X J}
    (U : UniformPathEstimates V N) (hB : 0 < B)
    (weight power : ℝ) (hweight : 0 < weight) (hpower : 2 ≤ power ∧ power ≤ 4)
    (epsilonCeiling : Fin m → ℝ) (hepsilon : ∀ j, 0 < epsilonCeiling j)
    (hA : RegularBlocks A) (hJ : 2 ≤ J) :
    ∃ W : UniformContourConstruction U weight power epsilonCeiling,
      ∀ q h, (W.construction q h).geometry.commonStart = (V.path q).anchor - B / 2 ∧
        (W.construction q h).geometry.sideWeight = max weight (dominanceWeight F) := by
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
      hε := fun j => ⟨hminle j, hεle j⟩, hS0 := le_refl _,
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
      exact this }, fun q h => ⟨rfl, rfl⟩⟩

/-- Rate and gap comparisons are uniformly large on the full estimate ranges of a tail of
controlled variations. -/
theorem standardKind_tail_large {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
    {X : ExplicitFlagPaths A B} {J : ℕ} (V : ControlledPathVariations X J) (hA : RegularBlocks A)
    (hJ : 1 ≤ J) {e : RateExpression m} (he : StandardKind e) (c : ℝ) :
    Tail (startOf V) (fun q u => c ≤ e.eval (V.path q) u) := by
  have hall : ∀ i : Fin m, Good V 1 i :=
    good_all (V := V) (S := 1) hA le_rfl hJ
  change (∃ j, e = .logarithm j) ∨ (∃ j, e = .speed j) ∨
    (∃ i j : Fin m, i < j ∧ e = .add (.logarithm i) (.mul (.constant (-1)) (.logarithm j))) ∨
    ∃ i j : Fin m, i < j ∧ e = .add (.speed i) (.mul (.constant (-1)) (.speed j)) at he
  rcases he with hlog | hrest
  · rcases hlog with ⟨j, rfl⟩
    refine ((hall j).exp_le.and (Tail.start_ge (tendsto_startOf V) c)).mono ?_
    intro q u hu ⟨hexp, huc⟩
    change c ≤ pathLog V q j u
    have hu_le_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    linarith
  · rcases hrest with hspeed | hrest
    · rcases hspeed with ⟨j, rfl⟩
      refine (((hall j).growth.and (hall j).exp_le).and
        (Tail.start_ge (tendsto_startOf V) (2 * |c|))).mono ?_
      intro q u hu ⟨⟨hgrowth, hexp⟩, hu_large⟩
      change pathLog V q j u / 2 ≤ deriv (pathLog V q j) u at hgrowth
      change Real.exp u ≤ pathLog V q j u at hexp
      have hu_exp : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
      change c ≤ deriv (pathLog V q j) u
      linarith [le_abs_self c]
    · rcases hrest with hgap | hrest
      · rcases hgap with ⟨i, j, hij, rfl⟩
        exact ((hall i).gap_large j hij c).mono fun q u hu hgap => by
          change c ≤ (V.path q).referenceLog i u +
            (-1) * (V.path q).referenceLog j u
          change c ≤ (V.path q).referenceLog i u - (V.path q).referenceLog j u at hgap
          linarith
      · rcases hrest with ⟨i, j, hij, rfl⟩
        have hlarge := (hall i).gap_large j hij (2 * c)
        have hgrowth := (hall i).gap_growth j hij
        refine (hlarge.and hgrowth).mono ?_
        intro q u hu ⟨hlarge, hgrowth⟩
        change c ≤ deriv ((V.path q).referenceLog i) u +
          (-1) * deriv ((V.path q).referenceLog j) u
        change 2 * c ≤ (V.path q).referenceLog i u - (V.path q).referenceLog j u at hlarge
        change ((V.path q).referenceLog i u - (V.path q).referenceLog j u) / 2 ≤
          deriv (gapFun V q i j) u at hgrowth
        have hderiv := deriv_gapFun (V := V) q i j u
        have hderiv' : deriv (gapFun V q i j) u =
            deriv ((V.path q).referenceLog i) u - deriv ((V.path q).referenceLog j) u := by
          simpa only [pathLog] using hderiv
        rw [hderiv'] at hgrowth
        linarith

/-- Every threshold of rate and gap comparisons is ready on the full estimate ranges of a tail of
controlled variations. -/
theorem tail_ready {m k : ℕ} {F : FlagSignature m k} {A' : FlagSequence F} {B : ℝ} {X₀ : ExplicitFlagPaths A' B} {J : ℕ}
    (V : ControlledPathVariations X₀ J) (hA : RegularBlocks A') (hJ : 1 ≤ J) (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, StandardKind e.1) :
    Tail (startOf V)
      (fun q u => H.Ready (V.path q) u) := by
  haveI : Finite {e | e ∈ H.comparisons} := (List.finite_toSet H.comparisons).to_subtype
  have h := Tail.all (s := startOf V)
    (fun e : {e | e ∈ H.comparisons} =>
      standardKind_tail_large V hA hJ (hH e.1 e.2) e.1.2)
  exact h.mono fun q u _ hq e he => hq ⟨e, he⟩

#print axioms exists_uniformContours
#print axioms tail_ready

end Hilbert16.FlagPaths.RegularBlocks
