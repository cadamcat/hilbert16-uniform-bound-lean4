import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OldDemands
import Hilbert16.CleanRoom.Calculus.RateDemands
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SheetDemands
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.StagedOrder
import Hilbert16.CleanRoom.Calculus.StepOrder
import Hilbert16.Retest.PrefixSupport
/-! # The step of a node has the order of the first exponent of the equations

At a node the equations of the two depths differ by their cleaned zero-prefix transition. Its terms have the positive
exponents of finitely many children. So the difference of the two sheets has the order of the smallest of them, with all
derivatives, as soon as the sheets, the rate and the equations have derivatives with small powers of the scale, and the
unknown derivatives of the equations stay close to one isomorphism on the segment.
Source: `04-calculus.tex:494–537,889–925,943–996`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.Retest (FlagExponent)
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {symbols : OwningDerivativeSymbols S.context} {A : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean sign : Bool} {j : Fin m}

namespace NodePoint

/-- The difference of the equations of the two depths. -/
def gap (z : NodePoint symbols A sign j) (r : Fin q) (x : ComplexSpace ((n + q) + k)) : ℂ :=
  Reading.value (.equation r) 0 z.here x - Reading.value (.equation r) 0 z.next x

/-- The estimates of a node before the order of its step is known: `N` derivatives with a small power of the scale, the defects
of the equations and their cleaned zero-prefix transitions with the order `p`, and the unknown derivatives of the equations near
one isomorphism. Source: `04-calculus.tex:46–77,95–127,494–537,889–925`. -/
structure Crude (z : NodePoint symbols A sign j) (clean : Bool) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) (β p c : ℝ) (N : ℕ) : Prop where
  far : (N : ℝ) ≤ z.scale
  outer_smooth : ∀ l, SmoothAt (fun y => z.outer y l) z.point
  outer : ∀ l s, ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
    ‖complexIndependentJet w (slotD s fun y => z.outer y l) z.point‖ ≤ Real.exp (1 / ((N : ℝ) + 1) * z.scale)
  step_smooth : ∀ r, SmoothAt (z.step r) z.point
  step : ∀ r s, ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
    ‖complexIndependentJet w (slotD s (z.step r)) z.point‖ ≤ Real.exp (1 / ((N : ℝ) + 1) * z.scale)
  rate_smooth : SmoothAt z.rate (z.inner z.point)
  rate : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
    ‖complexIndependentJet w z.rate (z.inner z.point)‖ ≤ Real.exp (1 / ((N : ℝ) + 1) * z.scale)
  raw_smooth : ∀ r, ∀ a ∈ kids symbols A clean sign j (.equation r) 0 (max 0 β + 1), ∀ t ∈ Icc (0 : ℝ) 1,
    SmoothAt (Reading.value (.equation r) (prefixOf j.succ (0 + unit j a)) z.next) (z.between t z.point)
  raw : ∀ r, ∀ a ∈ kids symbols A clean sign j (.equation r) 0 (max 0 β + 1), ∀ t ∈ Icc (0 : ℝ) 1,
    ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
      ‖complexIndependentJet w (Reading.value (.equation r) (prefixOf j.succ (0 + unit j a)) z.next) (z.between t z.point)‖ ≤
        Real.exp (1 / ((N : ℝ) + 1) * z.scale)
  anti : ∀ r l, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
    ‖complexIndependentJet w (wirtBar l (Reading.value (.equation r) 0 z.next)) (z.between t z.point)‖ ≤
      Real.exp (-(p - 1 / ((N : ℝ) + 1)) * z.scale)
  transition : ∀ r, ∃ T : Finset ℝ, z.Between clean (.equation r) 0 β (max 0 β + 1) T ∧
    SmoothAt (z.cutRemainder (.equation r) 0 T) (z.inner z.point) ∧
    ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
      ‖complexIndependentJet w (z.cutRemainder (.equation r) 0 T) (z.inner z.point)‖ ≤ Real.exp (-(p - 1 / ((N : ℝ) + 1)) * z.scale)
  low : c ≤ ‖zeroJacobian symbols A sign j.succ z.next (z.inner z.point)‖
  margin : ∀ t ∈ Icc (0 : ℝ) 1, ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - J.symm.toContinuousLinearMap.comp
    ((fderiv ℝ (fun x r => Reading.value (.equation r) 0 z.next x) (z.between t z.point)).comp (unknownInclusion n k q))‖ ≤ 1 / 2

variable {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {β p c : ℝ}

theorem Crude.mono {z : NodePoint symbols A sign j} {N N' : ℕ} (h : z.Crude clean J β p c N') (le : N ≤ N') :
    z.Crude clean J β p c N := by
  have x0 : 0 ≤ z.scale := (Nat.cast_nonneg N').trans h.far
  have up := Real.exp_le_exp.mpr (StepData.power_mono le x0)
  have down : Real.exp (-(p - 1 / ((N' : ℝ) + 1)) * z.scale) ≤ Real.exp (-(p - 1 / ((N : ℝ) + 1)) * z.scale) :=
    Real.exp_le_exp.mpr (by linarith [StepData.power_mono le x0])
  refine ⟨le_trans (by exact_mod_cast le) h.far, h.outer_smooth, fun l s w hw => (h.outer l s w (hw.trans le)).trans up,
    h.step_smooth, fun r s w hw => (h.step r s w (hw.trans le)).trans up, h.rate_smooth, fun w hw => (h.rate w (hw.trans le)).trans up,
    h.raw_smooth, fun r a ha t ht w hw => (h.raw r a ha t ht w (hw.trans le)).trans up,
    fun r l t ht w hw => (h.anti r l t ht w (hw.trans le)).trans down, fun r => ?_, h.low, h.margin⟩
  obtain ⟨T, between, smooth, bound⟩ := h.transition r
  exact ⟨T, between, smooth, fun w hw => (bound w (hw.trans le)).trans down⟩

variable (symbols A sign j) in
theorem zero_kid (r : Fin q) {B : ℝ} (B0 : 0 < B) : (0 : ℝ) ∈ kids symbols A clean sign j (.equation r) 0 B := by
  refine (kids_finite symbols A clean sign j _ 0 B).mem_toFinset.mpr ⟨B0, cut_zero _, ?_⟩
  rw [unit_zero, add_zero]
  exact ⟨zero_reached _ _ _, (nonnegExponents m).zero_mem⟩

/-- The difference of the equations at the inner sheet has the order of the smallest positive child.
Source: `04-calculus.tex:494–537,943–961`. -/
theorem gap_payment (β0 : 0 < β) (p0 : 0 < p)
    (least : ∀ r, ∀ a ∈ kids symbols A clean sign j (.equation r) 0 (max 0 β + 1), a = 0 ∨ p ≤ a) (N : ℕ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ N' : ℕ, ∀ z : NodePoint symbols A sign j, z.Exact → z.Crude clean J β p c N' → ∀ r,
      ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N → Small (z.gap r) (z.inner z.point) w (p - ε) z.scale := by
  classical
  let I := NodePoint symbols A sign j
  let Λ : I → ℝ := fun z => z.scale
  let C (r : ℕ) : Set I := {z | z.Exact ∧ z.Crude clean J β p c r}
  have anti : Antitone C := fun r r' le z hz => ⟨hz.1, hz.2.mono le⟩
  let H : Filter I := ⨅ r, 𝓟 (C r)
  have ev (r : ℕ) : ∀ᶠ z in H, z ∈ C r := mem_iInf_of_mem r (mem_principal_self _)
  have large : Tendsto Λ H atTop := tendsto_atTop.mpr fun T => by
    obtain ⟨r, hr⟩ := exists_nat_ge T
    exact (ev r).mono fun z hz => hr.trans hz.2.far
  have late {L L' : ℝ} (lt : L' < L) (n' : ℕ) : ∃ r : ℕ, n' ≤ r ∧ ∀ z ∈ C r,
      Real.exp (-(L - 1 / ((r : ℝ) + 1)) * Λ z) ≤ Real.exp (-L' * Λ z) := by
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt (sub_pos.mpr lt)
    refine ⟨max n' r, le_max_left _ _, fun z hz => Real.exp_le_exp.mpr ?_⟩
    have x0 : 0 ≤ Λ z := (Nat.cast_nonneg _).trans hz.2.far
    have small := StepData.power_mono (le_max_right n' r) x0
    have := mul_le_mul_of_nonneg_right hr.le x0
    linarith
  let X : I → ComplexSpace ((n + q) + k) := fun z => z.inner z.point
  have order {T : ℝ} {v : I → ComplexSpace ((n + q) + k) → ℂ} (smooth : ∀ z ∈ C 0, SmoothAt (v z) (X z))
      (bound : ∀ r, ∀ z ∈ C r, ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ r →
        ‖complexIndependentJet w (v z) (X z)‖ ≤ Real.exp (-(T - 1 / ((r : ℝ) + 1)) * Λ z)) (n' : ℕ) : JetOrder H Λ X n' T v := by
    refine ⟨(ev 0).mono smooth, fun w hw L hL => ?_⟩
    obtain ⟨r, hn, hr⟩ := late hL n'
    exact (ev r).mono fun z hz => (bound r z hz w (hw.trans hn)).trans (hr z hz)
  have pos (r : ℕ) (x : ℝ) : Real.exp (1 / ((r : ℝ) + 1) * x) = Real.exp (-(0 - 1 / ((r : ℝ) + 1)) * x) := by
    congr 1
    ring
  have rate : JetOrder H Λ X N 0 fun z => z.rate := order (fun z hz => hz.2.rate_smooth) (fun r z hz w hw => by
    rw [← pos]
    exact hz.2.rate w hw) N
  let term (r : Fin q) (a : ℝ) (z : I) (x : ComplexSpace ((n + q) + k)) : ℂ :=
    Complex.exp (-(a : ℂ) * z.rate x) * Reading.value (.equation r) (prefixOf j.succ (0 + unit j a)) z.next x
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have terms (r : Fin q) (a : ℝ) (ha : a ∈ kids symbols A clean sign j (.equation r) 0 (max 0 β + 1)) :
      JetOrder H Λ X N a (term r a) := by
    have raw : JetOrder H Λ X N 0 fun z => Reading.value (.equation r) (prefixOf j.succ (0 + unit j a)) z.next :=
      order (fun z hz => hz.2.raw_smooth r a ha 1 one) (fun r' z hz w hw => by
        rw [← pos]
        exact hz.2.raw r a ha 1 one w hw) N
    have := (rate.exp large ((ev 0).mono fun z hz => hz.1.rate_value) a).mul large raw
    rwa [add_zero] at this
  have B0 : (0 : ℝ) < max 0 β + 1 := by positivity
  suffices all : ∀ r, ∀ᶠ z in H, ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
      Small (z.gap r) (z.inner z.point) w (p - ε) z.scale by
    obtain ⟨N', hN⟩ := eventually_antitone anti (eventually_all.mpr all)
    exact ⟨N', fun z exact crude r w hw => hN z ⟨exact, crude⟩ r w hw⟩
  intro r
  let cut (z : I) : Finset ℝ := if h : z ∈ C 0 then (h.2.transition r).choose else ∅
  have chosen (z : I) (h : z ∈ C 0) : cut z = (h.2.transition r).choose := dite_eq_left h
  -- the bounds of every stage hold at one truncation
  suffices key : ∀ T : I → Finset ℝ, ∀ H' ≤ H, (∀ᶠ z in H', z.Between clean (.equation r) 0 β (max 0 β + 1) (T z)) →
      JetOrder H' Λ X N p (fun z => z.cutRemainder (.equation r) 0 (T z)) → ∀ᶠ z in H',
        ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N → Small (z.gap r) (z.inner z.point) w (p - ε) z.scale by
    obtain ⟨r₀, hn, hr₀⟩ := late (show p - ε / 2 < p by linarith) N
    have moved := fun (T : I → Finset ℝ) (H' : Filter I) (le' : H' ≤ H) between order => key T H' le' between order
    -- one truncation for each stage: the property is read along the whole filter
    by_contra not
    rw [Filter.not_eventually] at not
    let bad : Set I := {z | ¬ ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
      Small (z.gap r) (z.inner z.point) w (p - ε) z.scale}
    have ne : (H ⊓ 𝓟 bad).NeBot := by
      rw [← frequently_mem_iff_neBot]
      exact not
    -- at each point take the truncation of the latest stage which it meets
    let stage (z : I) : ℕ := Nat.floor z.scale
    let top (z : I) : ℕ := Nat.findGreatest (fun r => z ∈ C r) (stage z)
    let T (z : I) : Finset ℝ := if h : z ∈ C (top z) then (h.2.transition r).choose else ∅
    have reach (r' : ℕ) (z : I) (hz : z ∈ C r') : r' ≤ top z ∧ z ∈ C (top z) := by
      have le : r' ≤ stage z := Nat.le_floor hz.2.far
      exact ⟨Nat.le_findGreatest le hz, Nat.findGreatest_spec (P := fun r => z ∈ C r) le hz⟩
    have spec (r' : ℕ) (z : I) (hz : z ∈ C r') : z.Between clean (.equation r) 0 β (max 0 β + 1) (T z) ∧
        SmoothAt (z.cutRemainder (.equation r) 0 (T z)) (z.inner z.point) ∧
        ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ r' →
          ‖complexIndependentJet w (z.cutRemainder (.equation r) 0 (T z)) (z.inner z.point)‖ ≤
            Real.exp (-(p - 1 / ((r' : ℝ) + 1)) * z.scale) := by
      obtain ⟨le, here⟩ := reach r' z hz
      have e : T z = (here.2.transition r).choose := dite_eq_left here
      rw [e]
      obtain ⟨b, s, w⟩ := (here.2.transition r).choose_spec
      refine ⟨b, s, fun w' hw' => (w w' (hw'.trans le)).trans (Real.exp_le_exp.mpr ?_)⟩
      have x0 : 0 ≤ z.scale := (Nat.cast_nonneg _).trans hz.2.far
      linarith [StepData.power_mono le x0]
    have good := key T (H ⊓ 𝓟 bad) inf_le_left ((ev 0).filter_mono inf_le_left |>.mono fun z hz => (spec 0 z hz).1)
      ((order (fun z hz => (spec 0 z hz).2.1) (fun r' z hz w hw => (spec r' z hz).2.2 w hw) N).at_filter inf_le_left)
    obtain ⟨z, h1, h2⟩ := (good.and (mem_inf_of_right (mem_principal_self bad))).exists
    exact h2 h1
  intro T H' le' between given
  have large' : Tendsto Λ H' atTop := large.mono_left le'
  have extra : JetOrder H' Λ X N p (∑ a ∈ kids symbols A clean sign j (.equation r) 0 (max 0 β + 1),
      fun z => if a ∈ T z ∧ a ≠ 0 then term r a z else 0) := by
    refine JetOrder.sum large' _ fun a ha => ?_
    rcases least r a ha with rfl | le
    · refine (JetOrder.zero N p).congr (Eventually.of_forall fun z => ?_)
      rw [ite_eq_right fun h' => h'.2 rfl]
      exact Eventually.of_forall fun _ => rfl
    · exact (((terms r a ha).mono le).at_filter le').switch _
  refine ((given.add large' extra).congr ?_).small (by linarith)
  filter_upwards [between] with z hz
  refine Eventually.of_forall fun x => ?_
  have zero {a : ℝ} (h : Reading.value (.equation r) (prefixOf j.succ (0 + unit j a)) z.next = 0) : term r a z x = 0 := by
    change _ * Reading.value (.equation r) (prefixOf j.succ (0 + unit j a)) z.next x = 0
    rw [h]
    exact mul_zero _
  have value (a : ℝ) : (if a ∈ T z ∧ a ≠ 0 then term r a z else 0) x = if a ∈ T z ∧ a ≠ 0 then term r a z x else 0 := by
    split_ifs <;> rfl
  have first : term r 0 z x = Reading.value (.equation r) 0 z.next x := by
    change Complex.exp (-((0 : ℝ) : ℂ) * z.rate x) * Reading.value (.equation r) (prefixOf j.succ (0 + unit j 0)) z.next x = _
    rw [unit_zero, add_zero, prefixOf_zero, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul]
  have split : ∑ a ∈ T z, term r a z x = Reading.value (.equation r) 0 z.next x +
      ∑ a ∈ kids symbols A clean sign j (.equation r) 0 (max 0 β + 1), if a ∈ T z ∧ a ≠ 0 then term r a z x else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter_add_sum_filter_not (T z) (· = 0)]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases h : (0 : ℝ) ∈ T z
      · rw [show (T z).filter (· = 0) = {0} by ext a; simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨fun h => h.2, fun e => ⟨e ▸ h, e⟩⟩,
          Finset.sum_singleton, first]
      · rw [show (T z).filter (· = 0) = ∅ by
          ext a
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          exact fun e => h (e.2 ▸ e.1), Finset.sum_empty, ← first]
        exact (zero (hz.complete 0 (zero_kid symbols A sign j r β0) h)).symm
    · refine (Finset.sum_subset (fun a ha => ?_) fun a ha out => zero (hz.bounded a (Finset.mem_filter.mp ha).1 fun h => ?_)).symm
      · exact Finset.mem_filter.mpr (Finset.mem_filter.mp ha).2
      · exact out (Finset.mem_filter.mpr ⟨h, Finset.mem_filter.mp ha⟩)
  rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_congr rfl fun a _ => value a]
  change (Reading.value (.equation r) (prefixOf j.castSucc 0) z.here x - ∑ a ∈ T z, term r a z x) + _ =
    Reading.value (.equation r) 0 z.here x - Reading.value (.equation r) 0 z.next x
  rw [split, prefixOf_zero]
  ring

/-- The step of a node has the order of the smallest positive child of the equations, with all derivatives.
Source: `04-calculus.tex:889–925,943–996`. -/
theorem step_order_payment (β0 : 0 < β) (p0 : 0 < p) (c0 : 0 < c)
    (least : ∀ r, ∀ a ∈ kids symbols A clean sign j (.equation r) 0 (max 0 β + 1), a = 0 ∨ p ≤ a) (N : ℕ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ N' : ℕ, ∀ z : NodePoint symbols A sign j, z.Exact → z.Crude clean J β p c N' → ∀ r,
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        ‖complexIndependentJet w (z.step r) z.point‖ ≤ Real.exp (-(p - ε) * z.scale) := by
  obtain ⟨N₁, pay⟩ := StepData.step_payment (n + k) (unknownCoordinate n k (q := q)) (M := p) (c := c) p0.le c0 N ε0
  let η : ℝ := 1 / ((N₁ : ℝ) + 1)
  have η0 : 0 < η := by positivity
  obtain ⟨N₂, small⟩ := gap_payment (symbols := symbols) (A := A) (clean := clean) (sign := sign) (j := j) (J := J) (c := c) β0 p0 least N₁
    (half_pos η0)
  let D : ℝ := 2 * ‖J.symm.toContinuousLinearMap‖
  obtain ⟨far, hfar⟩ := exists_far D (M := p - η) (B := p - η / 2) (by linarith)
  obtain ⟨N₃, hN₃⟩ := exists_nat_ge far
  refine ⟨max N₁ (max N₂ N₃), fun z exact crude r w hw => ?_⟩
  have crude₁ := crude.mono (le_max_left N₁ (max N₂ N₃))
  have gaps := small z exact (crude.mono ((le_max_left N₂ N₃).trans (le_max_right N₁ _)))
  have distance : far ≤ z.scale := hN₃.trans (crude.mono ((le_max_right N₂ N₃).trans (le_max_right N₁ _))).far
  have x0 : 0 ≤ z.scale := (Nat.cast_nonneg _).trans crude.far
  have weaker : Real.exp (-(p - η / 2) * z.scale) ≤ Real.exp (-(p - η) * z.scale) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have zeroKid (r : Fin q) := zero_kid symbols A (clean := clean) sign j r (B := max 0 β + 1) (by positivity)
  have label : prefixOf j.succ ((0 : FlagExponent m) + unit j 0) = 0 := by rw [unit_zero, add_zero, prefixOf_zero]
  let f : ComplexSpace ((n + q) + k) → ComplexSpace q := fun x r => Reading.value (.equation r) 0 z.next x
  have smooth (r : Fin q) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : SmoothAt (Reading.value (.equation r) 0 z.next) (z.between t z.point) := by
    have := crude₁.raw_smooth r 0 (zeroKid r) t ht
    rwa [label] at this
  -- the step at the point
  have direct (t : ℝ) : z.between t z.point = z.outer z.point + t • unknownInclusion n k q (fun r => z.step r z.point) := by
    refine congrArg (z.outer z.point + t • ·) ?_
    rw [unknownInclusion_coordinates]
    funext l
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : unknownCoordinate n k r = l
    · subst h
      rw [ite_eq_left rfl, Pi.single_eq_same]
    · rw [ite_eq_right h, Pi.single_eq_of_ne (Ne.symm h)]
  have value : ‖(fun r => z.step r z.point : ComplexSpace q)‖ ≤ Real.exp (-(p - η) * z.scale) := by
    have moved := step_value J (f := f) (x := z.outer z.point) (v := fun r => z.step r z.point) (ι := unknownInclusion n k q)
      (fun t ht => by
        rw [← direct]
        exact differentiableAt_pi.mpr fun r => (smooth r t ht).differentiableAt (by simp))
      (fun t ht => by
        rw [← direct]
        exact crude₁.margin t ht)
    have end1 : z.outer z.point + unknownInclusion n k q (fun r => z.step r z.point) = z.inner z.point := by
      have := direct 1
      rw [one_smul] at this
      exact this.symm
    rw [end1] at moved
    refine moved.trans (le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hfar _ distance))
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun r => ?_
    have h0 := (exact.outer_equation r).self_of_nhds
    have h1 := (exact.inner_equation r).self_of_nhds
    have e : (f (z.inner z.point) - f (z.outer z.point)) r = -z.gap r (z.inner z.point) := by
      change Reading.value (.equation r) 0 z.next (z.inner z.point) - Reading.value (.equation r) 0 z.next (z.outer z.point) =
        -(Reading.value (.equation r) 0 z.here (z.inner z.point) - Reading.value (.equation r) 0 z.next (z.inner z.point))
      rw [h0, h1]
      ring
    rw [e, norm_neg]
    exact (gaps r [] (Nat.zero_le _)).2
  let y : StepData (n + k) ((n + q) + k) q :=
    { scale := z.scale, point := z.point, outer := z.outer, step := z.step
      field := fun r => Reading.value (.equation r) 0 z.next, gap := z.gap }
  have good : y.Good (unknownCoordinate n k) p c N₁ :=
    { far := crude₁.far
      outer_smooth := crude₁.outer_smooth
      outer := crude₁.outer
      step_smooth := crude₁.step_smooth
      step := crude₁.step
      field_smooth := smooth
      field := fun r t ht w hw => by
        have := crude₁.raw r 0 (zeroKid r) t ht w hw
        rwa [label] at this
      anti := crude₁.anti
      gap_smooth := fun r => (gaps r [] (Nat.zero_le _)).1
      gap := fun r w hw => (gaps r w hw).2.trans weaker
      inner_zero := fun r => (exact.inner_equation r).mono fun y hy => by
        change Reading.value (.equation r) 0 z.next (z.inner y) +
          (Reading.value (.equation r) 0 z.here (z.inner y) - Reading.value (.equation r) 0 z.next (z.inner y)) = 0
        rw [hy]
        ring
      outer_zero := exact.outer_equation
      low := by
        have := crude₁.low
        rwa [zeroJacobian_value] at this
      value := fun r => (norm_le_pi_norm (fun r => z.step r z.point : ComplexSpace q) r).trans value }
  exact pay y good r w hw

end NodePoint

#print axioms NodePoint.gap_payment
#print axioms NodePoint.step_order_payment

end Hilbert16.CleanRoom.Series
