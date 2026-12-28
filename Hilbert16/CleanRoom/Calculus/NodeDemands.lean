import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawTransition
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SeriesTransition
import Hilbert16.CleanRoom.Calculus.SheetExpansion
import Hilbert16.CleanRoom.Calculus.StagedOrder
import Hilbert16.Retest.PrefixSupport
/-! # The transitions of the re-expanded raw functions from finitely many old estimates

A point of a node carries two adjacent sheets over one input, the rate of the current symbol, and readings of the old
raw functions at the two depths. A demand is one old estimate at such a point: a distance from the origin, one derivative
of a sheet, of the difference of the sheets, of the rate, of an old raw function on the segment between the sheets, or of
one finite old transition at the inner sheet. Each asks one derivative and one budget. The labels and transitions which are
asked are the old items. The demands at finitely many items generate a filter on the points, the stage of these items, and a
property holds along it when finitely many demands give it at every point. So for every budget of a new transition there are
finitely many old items, and then for every number of derivatives finitely many demands at these items which pay it,
uniformly in the points; the constants of the old estimates are absorbed by the distance, which is asked last.
Source: `04-calculus.tex:46–77,95–109,291–306,494–537,1005–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

/-- One derivative of a function at a point has a size. -/
def Small {d : ℕ} (f : ComplexSpace d → ℂ) (x : ComplexSpace d) (w : List (ComplexDerivativeSlot d)) (M scale : ℝ) : Prop :=
  SmoothAt f x ∧ ‖complexIndependentJet w f x‖ ≤ Real.exp (-M * scale)

theorem JetOrder.of_small {I : Type*} {d N : ℕ} {H : Filter I} {Λ : I → ℝ} {X : I → ComplexSpace d} {M : ℝ}
    {u : I → ComplexSpace d → ℂ}
    (h : ∀ w : List (ComplexDerivativeSlot d), w.length ≤ N → ∀ M' < M, ∀ᶠ i in H, Small (u i) (X i) w M' (Λ i)) :
    JetOrder H Λ X N M u where
  smooth := (h [] (Nat.zero_le _) (M - 1) (by linarith)).mono fun _ hi => hi.1
  word w hw M' lt := (h w hw M' lt).mono fun _ hi => hi.2

theorem JetOrder.small {I : Type*} {d N : ℕ} {H : Filter I} {Λ : I → ℝ} {X : I → ComplexSpace d} {M M' : ℝ}
    {u : I → ComplexSpace d → ℂ} (h : JetOrder H Λ X N M u) (lt : M' < M) :
    ∀ᶠ i in H, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ N → Small (u i) (X i) w M' (Λ i) := by
  have words : {w : List (ComplexDerivativeSlot d) | w.length ≤ N}.Finite := List.finite_length_le _ _
  filter_upwards [h.smooth, words.eventually_all.mpr fun w hw => h.word w hw M' lt] with i a b w hw
  exact ⟨a, b w hw⟩

/-- A constant before an estimate of a larger budget is absorbed far away. -/
theorem exists_far (K : ℝ) {M B : ℝ} (lt : M < B) : ∃ T : ℝ, ∀ Λ ≥ T, K * Real.exp (-B * Λ) ≤ Real.exp (-M * Λ) :=
  eventually_atTop.mp (absorb (Λ := id) tendsto_id K lt)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean sign : Bool) (j : Fin m)

/-! ### Points of a node -/

/-- One point of a node: the outer sheet over the inputs, the difference of the sheets, the rate of the current symbol,
and readings of the old raw functions at the two depths. Source: `04-calculus.tex:943–1017`. -/
structure NodePoint where
  scale : ℝ
  point : ComplexSpace (n + k)
  outer : ComplexSpace (n + k) → ComplexSpace ((n + q) + k)
  step : Fin q → ComplexSpace (n + k) → ℂ
  rate : ComplexSpace ((n + q) + k) → ℂ
  here : Reading (sourceAtlas symbols A) sign j.castSucc
  next : Reading (sourceAtlas symbols A) sign j.succ

variable {symbols A sign j}

namespace NodePoint

/-- The segment between the sheets, from the outer to the inner one. -/
def between (z : NodePoint symbols A sign j) (t : ℝ) (y : ComplexSpace (n + k)) : ComplexSpace ((n + q) + k) :=
  segmentPoint (fun z : NodePoint symbols A sign j => z.outer) (unknownCoordinate n k) (fun r z => z.step r) z t y

/-- The inner sheet. -/
def inner (z : NodePoint symbols A sign j) : ComplexSpace (n + k) → ComplexSpace ((n + q) + k) := z.between 1

/-- The identities of a point: the scale is the real part of the rate, the symbol of the node is the logarithmic
derivative of its extracted monomial, and the sheets solve the equations of their depths.
Source: `04-calculus.tex:95–109,943–977`. -/
structure Exact (z : NodePoint symbols A sign j) : Prop where
  rate_value : (z.rate (z.inner z.point)).re = z.scale
  rate_deriv : ∀ l, ∀ᶠ x in 𝓝 (z.inner z.point), wirt (unknownCoordinate n k l) z.rate x =
    -((1 / 2) * (Reading.value (.symbol j l false) 0 z.here x - Complex.I * Reading.value (.symbol j l true) 0 z.here x))
  inner_equation : ∀ r, ∀ᶠ y in 𝓝 z.point, Reading.value (.equation r) 0 z.here (z.inner y) = 0
  outer_equation : ∀ r, ∀ᶠ y in 𝓝 z.point, Reading.value (.equation r) 0 z.next (z.outer y) = 0

end NodePoint

/-! ### Demands -/

/-- One old estimate, with one derivative and one budget. Source: `04-calculus.tex:46–77,291–306`. -/
inductive Demand (m n k q : ℕ)
  | far (T : ℝ)
  | outer (l : Fin ((n + q) + k)) (s : ComplexDerivativeSlot (n + k)) (w : List (ComplexDerivativeSlot (n + k))) (M : ℝ)
  | step (r : Fin q) (w : List (ComplexDerivativeSlot (n + k))) (M : ℝ)
  | rate (w : List (ComplexDerivativeSlot ((n + q) + k))) (M : ℝ)
  | raw (s : Source m q) (ν : FlagExponent m) (w : List (ComplexDerivativeSlot ((n + q) + k))) (M : ℝ)
  | anti (s : Source m q) (ν : FlagExponent m) (r : Fin q) (w : List (ComplexDerivativeSlot ((n + q) + k))) (M : ℝ)
  | transition (s : Source m q) (ν : FlagExponent m) (B : ℝ) (w : List (ComplexDerivativeSlot ((n + q) + k))) (M : ℝ)
  | regular

theorem child_step {T : PacketTree m (n + q) (Fin.append b u)} {ν : FlagExponent m} {a : ℝ}
    (h : ν + unit j a ∈ reachable T sign (j.val + 1)) (hν : cut j.val ν = ν) :
    a ∈ steps T sign j (PacketLabel.takePrefix (exponentCoordinates m ν) j) := by
  have := h.2 j (Nat.lt_succ_self _)
  rw [coordinates_add, unit_coordinates, ite_eq_left rfl, coordinate_of_cut hν le_rfl, zero_add] at this
  convert this using 1
  refine congrArg _ (funext fun i => ?_)
  rw [PacketLabel.takePrefix, PacketLabel.takePrefix, coordinates_add, unit_coordinates,
    ite_eq_right fun e => i.isLt.ne (congrArg Fin.val e), add_zero]

variable (symbols A sign j) in
theorem kids_finite (s : Source m q) (ν : FlagExponent m) (B : ℝ) :
    {a : ℝ | a < B ∧ cut j.val ν = ν ∧ ν + unit j a ∈ readLabels symbols A clean sign s (j.val + 1)}.Finite :=
  (steps_finite (sourceAtlas symbols A s).tree sign j (PacketLabel.takePrefix (exponentCoordinates m ν) j) B).subset
    fun _ h => ⟨child_step h.2.2.1 h.2.1, h.1.le⟩

variable (symbols A sign j) in
/-- The children of an old label below a budget: all children, the zero child of a zero prefix, and no negative child at
the zero prefix of an equation, of the symbol of this node, or of a positive scalar.
Source: `04-calculus.tex:291–306,494–537`. -/
def kids (s : Source m q) (ν : FlagExponent m) (B : ℝ) : Finset ℝ := (kids_finite symbols A clean sign j s ν B).toFinset

/-- The remainder of a finite old transition. -/
def NodePoint.remainder (z : NodePoint symbols A sign j) (s : Source m q) (ν : FlagExponent m) (B : ℝ) :
    ComplexSpace ((n + q) + k) → ℂ := fun x => Reading.value s (prefixOf j.castSucc ν) z.here x -
  ∑ a ∈ kids symbols A clean sign j s ν B, Complex.exp (-(a : ℂ) * z.rate x) *
    Reading.value s (prefixOf j.succ (ν + unit j a)) z.next x

/-- A point meets a demand. The step between the sheets has the order `gain`, and `c` bounds the Jacobian below. -/
def NodePoint.Meets (gain c : ℝ) (z : NodePoint symbols A sign j) : Demand m n k q → Prop
  | .far T => T ≤ z.scale
  | .outer l s w M => M < 0 → SmoothAt (fun y => z.outer y l) z.point ∧ Small (slotD s fun y => z.outer y l) z.point w M z.scale
  | .step r w M => M < gain → Small (z.step r) z.point w M z.scale
  | .rate w M => M < 0 → Small z.rate (z.inner z.point) w M z.scale
  | .raw s ν w M => M < 0 → Source.At (j.val + 1) s → ν ∈ readLabels symbols A clean sign s (j.val + 1) →
      ∀ t ∈ Icc (0 : ℝ) 1, Small (Reading.value s (prefixOf j.succ ν) z.next) (z.between t z.point) w M z.scale
  | .anti s ν r w M => Source.At (j.val + 1) s → ν ∈ readLabels symbols A clean sign s (j.val + 1) →
      ∀ t ∈ Icc (0 : ℝ) 1, Small (wirtBar (unknownCoordinate n k r) (Reading.value s (prefixOf j.succ ν) z.next))
        (z.between t z.point) w M z.scale
  | .transition s ν B w M => M < B → Source.At (j.val + 1) s → ν ∈ readLabels symbols A clean sign s j.val →
      Small (z.remainder clean s ν B) (z.inner z.point) w M z.scale
  | .regular => c ≤ ‖zeroJacobian symbols A sign j.castSucc z.here (z.inner z.point)‖ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, c ≤ ‖zeroJacobian symbols A sign j.succ z.next (z.between t z.point)‖

/-! ### Stages -/

/-- The labels and the transitions which a demand asks of the old list. A raw function is asked at one label, with any
derivatives; a transition at one label with one budget. The demands on the sheets, on the rate and on the distance ask none.
Source: `03-separation.tex:91–112,1107–1115`; `04-calculus.tex:46–77`. -/
inductive OldItem (m q : ℕ)
  | raw (s : Source m q) (ν : FlagExponent m)
  | transition (s : Source m q) (ν : FlagExponent m) (B : ℝ)

instance : DecidableEq (OldItem m q) := Classical.decEq _

/-- The item of a demand. -/
def Demand.item : Demand m n k q → Option (OldItem m q)
  | .raw s ν _ _ => some (.raw s ν)
  | .anti s ν _ _ _ => some (.raw s ν)
  | .transition s ν B _ _ => some (.transition s ν B)
  | _ => none

/-- A demand which asks one of finitely many items, with any derivatives. -/
def Demand.Within (t : Finset (OldItem m q)) (d : Demand m n k q) : Prop := ∀ x ∈ d.item, x ∈ t

theorem Demand.Within.mono {t t' : Finset (OldItem m q)} (le : t ≤ t') {d : Demand m n k q} (h : d.Within t) : d.Within t' :=
  fun x hx => le (h x hx)

/-- The demands on the sheets, on the rate and on the old raw functions, without the old transitions. -/
def Demand.Primitive : Demand m n k q → Prop
  | .transition _ _ _ _ _ => False
  | _ => True

/-- The points which meet finitely many demands of a class at finitely many old items. Source: `04-calculus.tex:46–77`. -/
def stageFilter (C : Demand m n k q → Prop) (gain c : ℝ) (t : Finset (OldItem m q)) : Filter (NodePoint symbols A sign j) :=
  ⨅ d : {d : Demand m n k q // C d ∧ d.Within t}, 𝓟 {z | z.Exact ∧ z.Meets clean gain c d.val}

variable {C : Demand m n k q → Prop}

theorem stage_demanded (gain c : ℝ) (t : Finset (OldItem m q)) (d : Demand m n k q) (hC : C d) (hd : d.Within t) :
    ∀ᶠ z in stageFilter (symbols := symbols) (A := A) (sign := sign) (j := j) clean C gain c t, z.Exact ∧ z.Meets clean gain c d :=
  mem_iInf_of_mem (⟨d, hC, hd⟩ : {d : Demand m n k q // C d ∧ d.Within t}) (mem_principal_self _)

theorem stage_anti (gain c : ℝ) :
    Antitone (stageFilter (symbols := symbols) (A := A) (sign := sign) (j := j) clean C gain c) := fun _ _ le =>
  le_iInf fun d => iInf_le_of_le ⟨d.val, d.property.1, d.property.2.mono le⟩ le_rfl

/-- A property along the filter of a stage is paid by finitely many demands at the items of the stage, for all points at once.
Source: `04-calculus.tex:46–77`. -/
theorem exists_of_stage {gain c : ℝ} {t : Finset (OldItem m q)} {φ : NodePoint symbols A sign j → Prop}
    (h : ∀ᶠ z in stageFilter clean C gain c t, φ z) :
    ∃ D : Finset (Demand m n k q), (∀ d ∈ D, C d ∧ d.Within t) ∧
      ∀ z : NodePoint symbols A sign j, z.Exact → (∀ d ∈ D, z.Meets clean gain c d) → φ z := by
  classical
  obtain ⟨D, hD⟩ := (mem_iInf_finite {z | φ z}).mp h
  rw [iInf_principal_finset, mem_principal] at hD
  refine ⟨D.image Subtype.val, fun d hd => ?_, fun z exact meets => hD (mem_iInter₂.mpr fun d hd =>
    ⟨exact, meets d.val (Finset.mem_image_of_mem _ hd)⟩)⟩
  obtain ⟨d', _, rfl⟩ := Finset.mem_image.mp hd
  exact d'.property

/-! ### The demands without old transitions -/

variable {clean} in
/-- Along stages at which the demands on the sheets are met there is a pair of adjacent sheets.
Source: `04-calculus.tex:978–1017`. -/
def paidSheets {gain c : ℝ} (gain0 : 0 < gain) {H : Finset (OldItem m q) → Filter (NodePoint symbols A sign j)} (anti : Antitone H)
    (paid : ∀ t, ∀ d : Demand m n k q, d.Primitive → d.Within t → ∀ᶠ z in H t, z.Exact ∧ z.Meets clean gain c d) :
    SheetPair H (fun z => z.scale) (fun z => z.point) (unknownCoordinate n k (q := q)) :=
  have base (d : Demand m n k q) (h : d.Primitive) (free : d.item = none) : ∀ᶠ z in H ⊥, z.Exact ∧ z.Meets clean gain c d :=
    paid ⊥ d h fun x hx => by
      rw [free] at hx
      exact absurd hx (by simp)
  { stages := ⟨anti, tendsto_atTop.mpr fun T => (base (.far T) trivial rfl).mono fun _ h => h.2⟩
    outer := fun z => z.outer
    outer_smooth := eventually_all.mpr fun l => by
      by_cases h : Nonempty (ComplexDerivativeSlot (n + k))
      · obtain ⟨s⟩ := h
        exact (base (.outer l s [] (-1)) trivial rfl).mono fun _ h => (h.2 (by norm_num)).1
      · refine Eventually.of_forall fun z => ?_
        have : IsEmpty (Fin (n + k)) := ⟨fun i => h ⟨(i, false)⟩⟩
        have same : (fun y => z.outer y l) = fun _ => z.outer z.point l :=
          funext fun y => congrArg (fun y => z.outer y l) (Subsingleton.elim y z.point)
        rw [same]
        exact contDiffAt_const
    outer_tame := fun l s N => .of_small fun w _ M lt => (base (.outer l s w M) trivial rfl).mono fun _ h => (h.2 lt).2
    step := fun r z => z.step r
    gain := gain
    gain_pos := gain0
    step_small := fun r N => .of_small fun w _ M lt => (base (.step r w M) trivial rfl).mono fun _ h => h.2 lt
    rate := fun z => z.rate
    rate_tame := fun N => .of_small fun w _ M lt => (base (.rate w M) trivial rfl).mono fun _ h => h.2 lt
    rate_value := (base .regular trivial rfl).mono fun _ h => h.1.rate_value }

variable {clean} in
/-- Along such stages the old raw functions of the next depth have order zero on the segments, each at the stage of its label. -/
theorem paid_tube {gain c : ℝ} (gain0 : 0 < gain) {H : Finset (OldItem m q) → Filter (NodePoint symbols A sign j)} (anti : Antitone H)
    (paid : ∀ t, ∀ d : Demand m n k q, d.Primitive → d.Within t → ∀ᶠ z in H t, z.Exact ∧ z.Meets clean gain c d) (s : Source m q)
    (ν : FlagExponent m) (hs : Source.At (j.val + 1) s) (hν : ν ∈ readLabels symbols A clean sign s (j.val + 1)) :
    (paidSheets gain0 anti paid).Tube fun z => Reading.value s (prefixOf j.succ ν) z.next := by
  have own (d : Demand m n k q) (h : d.Primitive) (item : d.item = some (.raw s ν)) :
      ∀ᶠ z in H {.raw s ν}, z.Exact ∧ z.Meets clean gain c d := paid _ d h fun x hx => by
    rw [item] at hx
    obtain rfl := Option.some.inj hx
    exact Finset.mem_singleton_self _
  refine ⟨⟨{.raw s ν}, fun N => .of_small fun w _ M lt => ?_⟩, fun r => ⟨{.raw s ν}, fun N M => .of_small fun w _ M' _ => ?_⟩⟩
  · exact eventually_segments.mpr ((own (.raw s ν w M) trivial rfl).mono fun _ h => h.2 lt hs hν)
  · exact eventually_segments.mpr ((own (.anti s ν r w M') trivial rfl).mono fun _ h => h.2 hs hν)

/-! ### The family of all points -/

/-- The points of a node along the stages of the demands are a family of the node.
Source: `04-calculus.tex:95–109,494–537,978–1017`. -/
def demandFamily {gain c : ℝ} (gain0 : 0 < gain) (c0 : 0 < c)
    (low : ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g) :
    NodeFamily symbols A clean sign j (stageFilter (symbols := symbols) (A := A) (sign := sign) (j := j) clean (fun _ => True) gain c)
      (fun z => z.scale) fun z => z.point where
  sheets := paidSheets gain0 (stage_anti clean gain c) fun t d _ hd => stage_demanded clean gain c t d trivial hd
  here z := z.here
  next z := z.next
  low := low
  tube := paid_tube gain0 (stage_anti clean gain c) fun t d _ hd => stage_demanded clean gain c t d trivial hd
  transition s ν hs hν B := by
    refine ⟨kids symbols A clean sign j s ν B, fun a lt h => ?_, fun a h => ?_, {.transition s ν B}, fun N => .of_small fun w _ M lt => ?_⟩
    · exact (kids_finite symbols A clean sign j s ν B).mem_toFinset.mpr ⟨lt, hν.1.1, h⟩
    · exact ((kids_finite symbols A clean sign j s ν B).mem_toFinset.mp h).2.2
    · exact (stage_demanded clean gain c _ (.transition s ν B w M) trivial fun x hx => by
        obtain rfl := Option.some.inj hx
        exact Finset.mem_singleton_self _).mono fun _ h => h.2 lt hs hν
  rate l := (stage_demanded clean gain c _ .regular trivial (fun _ hx => absurd hx (by simp [Demand.item]))).mono fun _ h => h.1.rate_deriv l
  inner_equation := (stage_demanded clean gain c _ .regular trivial (fun _ hx => absurd hx (by simp [Demand.item]))).mono fun _ h => h.1.inner_equation
  outer_equation := (stage_demanded clean gain c _ .regular trivial (fun _ hx => absurd hx (by simp [Demand.item]))).mono fun _ h => h.1.outer_equation
  inner_regular := ⟨c, c0, (stage_demanded clean gain c _ .regular trivial (fun _ hx => absurd hx (by simp [Demand.item]))).mono fun _ h => h.2.1⟩
  outer_regular := ⟨c, c0, eventually_segments.mpr
    ((stage_demanded clean gain c _ .regular trivial (fun _ hx => absurd hx (by simp [Demand.item]))).mono fun _ h => h.2.2)⟩

/-! ### Finite requests -/

section Requests

variable {gain c : ℝ} (gain0 : 0 < gain) (c0 : 0 < c) (low : ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g)

include gain0 c0 low

/-- Finitely many old labels and transitions, fixed before the budget, and then for every budget below the cutoff and every number of
derivatives finitely many demands at them on the old raw functions, the equations and the owning symbols, which pay the transition of
a re-expanded raw function at every point which meets them. Source: `03-separation.tex:1107–1115`; `04-calculus.tex:46–77,291–306,1060–1105`. -/
theorem transition_demands_below (α : Space j.castSucc.val) {cutoff : ℝ} {G : Finset ℝ}
    (complete : ∀ a < cutoff, seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 ≠ 0 → a ∈ G) :
    ∃ t : Finset (OldItem m q), ∀ B : ℝ, B < cutoff → ∀ N : ℕ, ∃ D : Finset (Demand m n k q), (∀ d ∈ D, d.Within t) ∧
      ∀ z : NodePoint symbols A sign j, z.Exact → (∀ d ∈ D, z.Meets clean gain c d) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          Small (fun y => seriesValue symbols A clean sign j.castSucc α z.here (z.inner y) -
            ∑ a ∈ G, Complex.exp (-(a : ℂ) * z.rate (z.inner y)) *
              seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 z.next (z.outer y)) z.point w B z.scale := by
  obtain ⟨t, h⟩ := (demandFamily (A := A) clean gain0 c0 low).series_truncated α complete
  refine ⟨t, fun B deeper N => ?_⟩
  obtain ⟨D, within, pays⟩ := exists_of_stage clean ((h N).small deeper)
  exact ⟨D, fun d hd => (within d hd).2, pays⟩

/-- For every budget there are finitely many old labels and transitions, and then for every number of derivatives finitely many
demands at them on the old raw functions, the equations and the owning symbols, which pay the transition of a re-expanded raw
function at every point which meets them. Source: `03-separation.tex:1107–1115`; `04-calculus.tex:46–77,291–306,1060–1105`. -/
theorem transition_demands (α : Space j.castSucc.val) {B cutoff : ℝ} (deeper : B < cutoff) {G : Finset ℝ}
    (complete : ∀ a < cutoff, seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 ≠ 0 → a ∈ G) :
    ∃ t : Finset (OldItem m q), ∀ N : ℕ, ∃ D : Finset (Demand m n k q), (∀ d ∈ D, d.Within t) ∧
      ∀ z : NodePoint symbols A sign j, z.Exact → (∀ d ∈ D, z.Meets clean gain c d) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          Small (fun y => seriesValue symbols A clean sign j.castSucc α z.here (z.inner y) -
            ∑ a ∈ G, Complex.exp (-(a : ℂ) * z.rate (z.inner y)) *
              seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 z.next (z.outer y)) z.point w B z.scale := by
  obtain ⟨t, h⟩ := transition_demands_below clean gain0 c0 low α complete
  exact ⟨t, h B deeper⟩

/-- Finitely many labels and transitions, and then finitely many demands at them, bound a re-expanded raw function of the next
depth, with a given number of derivatives, on the outer sheet by every positive power.
Source: `04-calculus.tex:95–109,1018–1049`. -/
theorem raw_demands (α : Space j.succ.val) {ε : ℝ} (pos : 0 < ε) :
    ∃ t : Finset (OldItem m q), ∀ N : ℕ, ∃ D : Finset (Demand m n k q), (∀ d ∈ D, d.Within t) ∧
      ∀ z : NodePoint symbols A sign j, z.Exact → (∀ d ∈ D, z.Meets clean gain c d) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          Small (fun y => seriesValue symbols A clean sign j.succ α z.next (z.outer y)) z.point w (-ε) z.scale := by
  obtain ⟨t, h⟩ := (demandFamily (A := A) clean gain0 c0 low).series_outer α
  refine ⟨t, fun N => ?_⟩
  obtain ⟨D, within, pays⟩ := exists_of_stage clean ((h N).small (neg_lt_zero.mpr pos))
  exact ⟨D, fun d hd => (within d hd).2, pays⟩

end Requests

variable (P sign j) in
/-- A step of some order has one below all increments of the node. Source: `04-calculus.tex:978–1004`. -/
theorem exists_gain {p : ℝ} (pos : 0 < p) :
    ∃ gain : ℝ, 0 < gain ∧ gain ≤ p ∧ ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g := by
  classical
  let T := (closureValues_finite (fullOwningSeeds P sign j) p).toFinset
  obtain ⟨g, hg, least⟩ := (insert p T).exists_min_image id ⟨p, Finset.mem_insert_self _ _⟩
  have le (x : ℝ) (hx : x ∈ closureValues (fullOwningSeeds P sign j)) : g ≤ x := by
    rcases le_total x p with h | h
    · exact least x (Finset.mem_insert_of_mem ((closureValues_finite _ p).mem_toFinset.mpr ⟨hx, h⟩))
    · exact (least p (Finset.mem_insert_self _ _)).trans h
  refine ⟨g, ?_, least p (Finset.mem_insert_self _ _), le⟩
  rcases Finset.mem_insert.mp hg with rfl | h
  · exact pos
  · exact closureValues_pos _ ((closureValues_finite _ p).mem_toFinset.mp h).1

#print axioms exists_of_stage
#print axioms demandFamily
#print axioms transition_demands_below
#print axioms transition_demands
#print axioms raw_demands
#print axioms exists_gain

end Hilbert16.CleanRoom.Series
