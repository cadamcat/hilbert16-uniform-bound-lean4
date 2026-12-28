import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.FormulaGerms
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SheetExpansion
import Hilbert16.CleanRoom.Calculus.SolvedNode
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.Calculus.StagedOrder
import Hilbert16.Retest.PrefixSupport
/-! # The estimates of the old raw functions pay the demands

At a point of a test the jets of an evaluated old raw function are the jets of the reading with all representatives of
its determination, and its anti-Cauchy–Riemann derivatives are the evaluated defects. The jets of an evaluated old
transition are those of its remainder in these readings. A remainder with any truncation between a budget and a larger
one differs from the one with the children below the budget by finitely many terms of the order of the budget; these are
paid by the raw functions of the next depth.
Source: `03-separation.tex:115–147,174–205`; `04-calculus.tex:95–127,280–306,356–402,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

/-! ### Jets of one function -/

section Jets

variable {d : ℕ}

theorem SmoothAt.jet {f : ComplexSpace d → ℂ} {x : ComplexSpace d} (h : SmoothAt f x) (w : List (ComplexDerivativeSlot d)) :
    SmoothAt (complexIndependentJet w f) x := by
  induction w with
  | nil => exact h
  | cons s w ih =>
    rw [jet_cons]
    exact ih.slotD s

/-- An inner derivative of a jet is an outer one. -/
theorem jet_slotD {f : ComplexSpace d → ℂ} {x : ComplexSpace d} (h : SmoothAt f x) (w : List (ComplexDerivativeSlot d))
    (s : ComplexDerivativeSlot d) : complexIndependentJet w (slotD s f) =ᶠ[𝓝 x] complexIndependentJet (s :: w) f := by
  induction w with
  | nil => exact Eventually.of_forall fun y => (congrFun (jet_cons s [] f) y).symm
  | cons t w ih =>
    rw [jet_cons, jet_cons, jet_cons]
    refine (slotD_congr ih t).trans ?_
    rw [jet_cons]
    exact slotD_comm (h.jet w) t s

theorem jet_combination {f g : ComplexSpace d → ℂ} {x : ComplexSpace d} (hf : SmoothAt f x) (hg : SmoothAt g x) (a c : ℂ)
    (w : List (ComplexDerivativeSlot d)) : complexIndependentJet w (fun y => a * f y + c * g y) =ᶠ[𝓝 x]
      fun y => a * complexIndependentJet w f y + c * complexIndependentJet w g y := by
  induction w with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons s w ih =>
    rw [jet_cons, jet_cons, jet_cons]
    refine (slotD_congr ih s).trans ?_
    filter_upwards [(hf.jet w).near, (hg.jet w).near] with y h1 h2
    have e := ((h1.hasFDerivAt.const_mul a).add (h2.hasFDerivAt.const_mul c)).fderiv
    change fderiv ℝ (fun y => a * complexIndependentJet w f y + c * complexIndependentJet w g y) y _ = _
    rw [show (fun y => a * complexIndependentJet w f y + c * complexIndependentJet w g y) =
      (fun y => a * complexIndependentJet w f y) + fun y => c * complexIndependentJet w g y from rfl, e]
    rfl

/-- The jets of an anti-Cauchy–Riemann derivative. -/
theorem jet_wirtBar {f : ComplexSpace d → ℂ} {x : ComplexSpace d} (h : SmoothAt f x) (w : List (ComplexDerivativeSlot d))
    (c : Fin d) : complexIndependentJet w (wirtBar c f) x =
      Complex.I / 2 * (complexIndependentJet ((c, true) :: w) f x - Complex.I * complexIndependentJet ((c, false) :: w) f x) := by
  have form : wirtBar c f = fun y => (1 / 2 : ℂ) * slotD (c, false) f y + (Complex.I / 2) * slotD (c, true) f y := by
    funext y
    unfold wirtBar
    ring
  rw [form, (jet_combination (h.slotD _) (h.slotD _) _ _ w).eq_of_nhds, (jet_slotD h w (c, false)).eq_of_nhds,
    (jet_slotD h w (c, true)).eq_of_nhds]
  linear_combination ((1 / 2 : ℂ) * complexIndependentJet ((c, false) :: w) f x) * Complex.I_sq

end Jets

/-! ### Evaluated old raw functions -/

section Evaluated

variable {Tag : Type} {m k N : ℕ} {F : FlagSignature m k} {b : Space N} {σ : Type} {At : σ → PacketAtlas Tag F N b}
  {sign : Bool} {p : Fin (m + 1)} {s : σ} {α : Space p.val} {D : Set ℂ} {input : ℂ → ComplexSpace (N + k)}

/-- The jets of an evaluated raw function are those of the reading. Source: `04-calculus.tex:95–109`. -/
theorem reading_jet (e : LiftedEvaluation ((At s).raw sign ⟨p, α⟩) D input) {z : ℂ} (hz : z ∈ D)
    (w : List (ComplexDerivativeSlot (N + k))) :
    SmoothAt (Reading.value s α (.full (At := At) (sign := sign) e.lift)) (input z) ∧
      complexIndependentJet w (Reading.value s α (.full (At := At) (sign := sign) e.lift)) (input z) = e.jet w z := by
  obtain ⟨W, r, _, zW, tag, read⟩ := e.locally_represented z hz
  obtain ⟨dom, jet⟩ := read z ⟨zW, hz⟩
  have near := Reading.value_full (At := At) (sign := sign) (s := s) (α := α) ⟨r, dom, tag⟩
  exact ⟨Reading.value_smooth (Reading.mem_full (At := At) ⟨r, dom, tag⟩), ((jet_germ w near).eq_of_nhds).trans (jet w).symm⟩

/-- An estimate of an evaluated raw function is one of the reading. -/
theorem reading_small (e : LiftedEvaluation ((At s).raw sign ⟨p, α⟩) D input) {z : ℂ} (hz : z ∈ D)
    {w : List (ComplexDerivativeSlot (N + k))} {M scale : ℝ} (bound : ‖e.jet w z‖ ≤ Real.exp (-M * scale)) :
    Small (Reading.value s α (.full (At := At) (sign := sign) e.lift)) (input z) w M scale :=
  ⟨(reading_jet e hz w).1, by rw [(reading_jet e hz w).2]; exact bound⟩

/-- An estimate of a defect in one independent coordinate is one of the anti-Cauchy–Riemann derivative of the reading.
Source: `03-separation.tex:174–205`; `04-calculus.tex:101–127`. -/
theorem reading_anti (e : LiftedEvaluation ((At s).raw sign ⟨p, α⟩) D input) {z : ℂ} (hz : z ∈ D) (c : Fin (N + k))
    {w : List (ComplexDerivativeSlot (N + k))} {M scale : ℝ}
    (bound : ‖liftedDefect e w (.independent c) z‖ ≤ Real.exp (-M * scale)) :
    Small (wirtBar c (Reading.value s α (.full (At := At) (sign := sign) e.lift))) (input z) w M scale := by
  have smooth := (reading_jet e hz w).1
  refine ⟨smooth.wirtBar c, ?_⟩
  rw [jet_wirtBar smooth w c, (reading_jet e hz _).2, (reading_jet e hz _).2]
  change ‖Complex.I / 2 * liftedDefect e w (.independent c) z‖ ≤ _
  have half : ‖Complex.I / 2‖ = 1 / 2 := by
    rw [norm_div, Complex.norm_I]
    norm_num
  rw [norm_mul, half]
  linarith [norm_nonneg (liftedDefect e w (.independent c) z)]

end Evaluated

/-! ### Evaluated old transitions -/

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {symbols : OwningDerivativeSymbols S.context} {A : PacketAtlas Tag F (n + q) (Fin.append b u)} (clean : Bool) {sign : Bool}
  {j : Fin m}

/-- The remainder of a source with a given truncation. -/
def NodePoint.cutRemainder (z : NodePoint symbols A sign j) (s : Source m q) (ν : FlagExponent m) (T : Finset ℝ) :
    ComplexSpace ((n + q) + k) → ℂ := fun x => Reading.value s (prefixOf j.castSucc ν) z.here x -
  ∑ a ∈ T, Complex.exp (-(a : ℂ) * z.rate x) * Reading.value s (prefixOf j.succ (ν + unit j a)) z.next x

/-- A truncation between two budgets: it contains the children below the first one and only children below the second one.
Children whose raw function vanishes do not count. Source: `04-calculus.tex:288–306`. -/
structure NodePoint.Between (z : NodePoint symbols A sign j) (s : Source m q) (ν : FlagExponent m) (B B' : ℝ) (T : Finset ℝ) :
    Prop where
  complete : ∀ a ∈ kids symbols A clean sign j s ν B, a ∉ T → Reading.value s (prefixOf j.succ (ν + unit j a)) z.next = 0
  bounded : ∀ a ∈ T, a ∉ kids symbols A clean sign j s ν B' → Reading.value s (prefixOf j.succ (ν + unit j a)) z.next = 0

theorem JetOrder.switch {I : Type*} {d N : ℕ} {H : Filter I} {Λ : I → ℝ} {X : I → ComplexSpace d} {M : ℝ}
    {u : I → ComplexSpace d → ℂ} (h : JetOrder H Λ X N M u) (φ : I → Prop) [DecidablePred φ] :
    JetOrder H Λ X N M fun i => if φ i then u i else 0 := by
  have z := JetOrder.zero (H := H) (Λ := Λ) (X := X) N M
  refine ⟨?_, fun w hw L hL => ?_⟩
  · filter_upwards [h.smooth, z.smooth] with i h1 h2
    split_ifs
    · exact h1
    · exact h2
  · filter_upwards [h.word w hw L hL, z.word w hw L hL] with i h1 h2
    split_ifs
    · exact h1
    · exact h2

variable (A symbols) in
/-- Finitely many labels of the next depth, and then for every number of derivatives finitely many demands on the sheets, the rate and the
raw functions at these labels, change the truncation of an old transition to the children below the budget.
Source: `04-calculus.tex:288–306`. -/
theorem truncation_demands {gain : ℝ} (c : ℝ) (gain0 : 0 < gain) {s : Source m q} (hs : Source.At (j.val + 1) s)
    (ν : FlagExponent m) (B B' : ℝ) :
    ∃ t : Finset (OldItem m q),
    (∀ o ∈ t, ∃ a ∈ kids symbols A clean sign j s ν B', o = .raw s (ν + unit j a)) ∧
    ∀ {M M' : ℝ}, M < M' → M' ≤ B → ∀ N : ℕ,
    ∃ D : Finset (Demand m n k q), (∀ d ∈ D, d.Primitive ∧ d.Within t) ∧
      ∀ z : NodePoint symbols A sign j, z.Exact → (∀ d ∈ D, z.Meets clean gain c d) → ∀ T : Finset ℝ, z.Between clean s ν B B' T →
        (∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
          Small (z.cutRemainder s ν T) (z.inner z.point) w M' z.scale) →
        ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
          Small (z.remainder clean s ν B) (z.inner z.point) w M z.scale := by
  classical
  let Hs := stageFilter (symbols := symbols) (A := A) (sign := sign) (j := j) clean Demand.Primitive gain c
  have anti : Antitone Hs := stage_anti clean gain c
  let sheets := paidSheets (clean := clean) (H := Hs) gain0 anti (stage_demanded clean gain c)
  let Λ : NodePoint symbols A sign j → ℝ := fun z => z.scale
  let X : NodePoint symbols A sign j → ComplexSpace ((n + q) + k) := fun z => z.inner z.point
  let term (a : ℝ) (z : NodePoint symbols A sign j) (x : ComplexSpace ((n + q) + k)) : ℂ :=
    Complex.exp (-(a : ℂ) * z.rate x) * Reading.value s (prefixOf j.succ (ν + unit j a)) z.next x
  let t := (kids symbols A clean sign j s ν B').image fun a => OldItem.raw s (ν + unit j a)
  refine ⟨t, fun o h => ?_, fun {M M'} lt le N => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    exact ⟨a, ha, rfl⟩
  let H := Hs t
  have order {a : ℝ} (ha : a ∈ kids symbols A clean sign j s ν B') : JetOrder H Λ X N a (term a) := by
    have mem := ((kids_finite symbols A clean sign j s ν B').mem_toFinset.mp ha).2.2
    have raw : JetOrder H Λ X N 0
        (fun z => Reading.value s (prefixOf j.succ (ν + unit j a)) z.next) := by
      refine .of_small fun w _ M lt => ?_
      have within : (Demand.raw s (ν + unit j a) w M (n := n) (k := k)).Within t := by
        intro o ho
        obtain rfl := Option.some.inj ho
        exact Finset.mem_image_of_mem _ ha
      exact (stage_demanded (symbols := symbols) (A := A) (sign := sign) (j := j) (C := Demand.Primitive)
        clean gain c t (.raw s (ν + unit j a) w M) trivial within).mono fun _ h => h.2 lt hs mem 1 ⟨zero_le_one, le_rfl⟩
    have weight := ((sheets.rate_tame N).exp sheets.stages.first_large sheets.rate_value a).at_filter
      (anti (show (⊥ : Finset (OldItem m q)) ≤ t from bot_le))
    have both := weight.mul (sheets.stages.large t) raw
    rw [add_zero] at both
    exact both
  let Good (z : NodePoint symbols A sign j) (T : Finset ℝ) : Prop := z.Between clean s ν B B' T ∧
    ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N → Small (z.cutRemainder s ν T) (z.inner z.point) w M' z.scale
  suffices key : ∀ᶠ z in H, (∃ T, Good z T) → ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
      Small (z.remainder clean s ν B) (z.inner z.point) w M z.scale by
    obtain ⟨D, primitive, hD⟩ := exists_of_stage clean key
    exact ⟨D, primitive, fun z exact meets T between small => hD z exact meets ⟨T, between, small⟩⟩
  refine eventually_inf_principal.mp ?_
  let H' : Filter (NodePoint symbols A sign j) := H ⊓ 𝓟 {z | ∃ T, Good z T}
  have le' : H' ≤ H := inf_le_left
  have large : Tendsto Λ H' atTop := (sheets.stages.large t).mono_left le'
  let cut (z : NodePoint symbols A sign j) : Finset ℝ := if h : ∃ T, Good z T then h.choose else ∅
  have good : ∀ᶠ z in H', Good z (cut z) := by
    filter_upwards [mem_inf_of_right (mem_principal_self {z | ∃ T, Good z T})] with z hz
    have e : cut z = hz.choose := dite_eq_left hz
    rw [e]
    exact hz.choose_spec
  -- the given remainder has the order of its budget
  have given : JetOrder H' Λ X N M' fun z => z.cutRemainder s ν (cut z) := by
    refine .of_small fun w hw L hL => ?_
    filter_upwards [good, large.eventually_ge_atTop 0] with z hz pos
    refine ⟨(hz.2 w hw).1, (hz.2 w hw).2.trans (Real.exp_le_exp.mpr ?_)⟩
    have := mul_le_mul_of_nonneg_right hL.le pos
    linarith
  -- the additional terms
  have extra : JetOrder H' Λ X N M' (∑ a ∈ kids symbols A clean sign j s ν B',
      fun z => if a ∈ cut z ∧ a ∉ kids symbols A clean sign j s ν B then term a z else 0) := by
    refine JetOrder.sum large _ fun a ha => ?_
    by_cases h : a < B
    · have : a ∈ kids symbols A clean sign j s ν B := by
        have mem := (kids_finite symbols A clean sign j s ν B').mem_toFinset.mp ha
        exact (kids_finite symbols A clean sign j s ν B).mem_toFinset.mpr ⟨h, mem.2⟩
      refine (JetOrder.zero N M').congr (Eventually.of_forall fun z => ?_)
      rw [ite_eq_right fun h' => h'.2 this]
      exact Eventually.of_forall fun _ => rfl
    · exact (((order ha).mono (le.trans (not_lt.mp h))).at_filter le').switch _
  refine ((given.add large extra).congr ?_).small lt
  filter_upwards [good] with z hz
  refine Eventually.of_forall fun x => ?_
  have zero {a : ℝ} (h : Reading.value s (prefixOf j.succ (ν + unit j a)) z.next = 0) : term a z x = 0 := by
    change _ * Reading.value s (prefixOf j.succ (ν + unit j a)) z.next x = 0
    rw [h]
    exact mul_zero _
  have split : ∑ a ∈ cut z, term a z x = ∑ a ∈ kids symbols A clean sign j s ν B, term a z x +
      ∑ a ∈ kids symbols A clean sign j s ν B', if a ∈ cut z ∧ a ∉ kids symbols A clean sign j s ν B then term a z x else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter_add_sum_filter_not (cut z) (· ∈ kids symbols A clean sign j s ν B)]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_subset (fun a ha => (Finset.mem_filter.mp ha).2) fun a ha out => zero (hz.1.complete a ha fun h => ?_)
      exact out (Finset.mem_filter.mpr ⟨h, ha⟩)
    · refine (Finset.sum_subset (fun a ha => ?_) fun a ha out => zero (hz.1.bounded a (Finset.mem_filter.mp ha).1 fun h => ?_)).symm
      · exact Finset.mem_filter.mpr (Finset.mem_filter.mp ha).2
      · exact out (Finset.mem_filter.mpr ⟨h, Finset.mem_filter.mp ha⟩)
  have value (a : ℝ) : (if a ∈ cut z ∧ a ∉ kids symbols A clean sign j s ν B then term a z else 0) x =
      if a ∈ cut z ∧ a ∉ kids symbols A clean sign j s ν B then term a z x else 0 := by
    split_ifs <;> rfl
  rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_congr rfl fun a _ => value a]
  change (Reading.value s (prefixOf j.castSucc ν) z.here x - ∑ a ∈ cut z, term a z x) + _ =
    Reading.value s (prefixOf j.castSucc ν) z.here x - ∑ a ∈ kids symbols A clean sign j s ν B, term a z x
  rw [split]
  ring

#print axioms reading_small
#print axioms reading_anti
#print axioms truncation_demands

end Hilbert16.CleanRoom.Series
