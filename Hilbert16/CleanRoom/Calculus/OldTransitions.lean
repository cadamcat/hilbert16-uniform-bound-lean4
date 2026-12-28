import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.FormulaGerms
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OldDemands
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawRules
import Hilbert16.CleanRoom.Calculus.SolvedNode
import Hilbert16.Retest.PrefixSupport
/-! # The transitions of the old list pay the demands

An old transition is estimated with a truncation of the tree of its source. The terms which are read are those whose
label is read: all terms, except at the zero prefix of an equation, of the owning symbol of the node and of a positive
scalar, where the negative terms are deleted. In any representatives of the old raw functions and of the logarithm at the
inner sheet, the estimate of the read terms pays the demand of the transition.
Source: `04-calculus.tex:95–109,280–306,356–402,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean : Bool) {sign : Bool}
  {j : Fin m}

theorem cut_later {p p' : ℕ} {ν : FlagExponent m} (h : cut p ν = ν) (le : p ≤ p') : cut p' ν = ν :=
  coordinates_ext fun l => by
    rw [cut_coordinates]
    split_ifs with hl
    · rfl
    · exact (coordinate_of_cut h (le.trans (not_lt.mp hl))).symm

theorem unit_order {a : ℝ} : 0 ≤ unit j a ↔ 0 ≤ a := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := coordinate_nonneg (p := j) h (cut_unit_ge le_rfl a)
    rwa [unit_coordinates, ite_eq_left rfl] at this
  · rcases h.eq_or_lt with rfl | pos
    · rw [unit_zero]
    · refine (lt_of_first_difference j (fun i hi => ?_) ?_).le
      · rw [unit_coordinates, coordinates_zero, ite_eq_right hi.ne]
      · rwa [unit_coordinates, coordinates_zero, ite_eq_left rfl]

/-- The label of a child as the label of its exponent. -/
theorem child_label (α : Space j.castSucc.val) (a : ℝ) :
    prefixOf j.succ (ofPrefix j.castSucc α + unit j a) = (PacketLabel.child j α a).2 := by
  rw [← child_exponent j α a]
  exact prefixOf_ofPrefix j.succ (PacketLabel.child j α a).2

theorem cut_ofPrefix (α : Space j.castSucc.val) : cut j.val (ofPrefix j.castSucc α) = ofPrefix j.castSucc α :=
  ofPrefix_cut j.castSucc α

theorem takePrefix_ofPrefix (α : Space j.castSucc.val) :
    PacketLabel.takePrefix (exponentCoordinates m (ofPrefix j.castSucc α)) j = α := prefixOf_ofPrefix j.castSucc α

/-- The raw function of an absent child vanishes under every reading. -/
theorem value_absent {s : Source m q} {α : Space j.castSucc.val} {a : ℝ} (out : a ∉ (sourceAtlas symbols A s).tree.children sign j α)
    (ρ : Reading (sourceAtlas symbols A) sign j.succ) : Reading.value s (PacketLabel.child j α a).2 ρ = 0 := by
  funext x
  by_cases h : x ∈ Reading.domain s (PacketLabel.child j α a).2 ρ
  · obtain ⟨r, hr, hx⟩ := h
    rw [Reading.value_eq hr hx]
    exact (sourceAtlas symbols A s).absent_raw sign j α a out r x hx
  · classical
    exact dite_eq_right h

open Classical in
/-- The terms of a truncation whose labels are read. Source: `04-calculus.tex:494–537`. -/
def readTerms (s : Source m q) (α : Space j.castSucc.val) (T : Finset ℝ) : Finset ℝ :=
  T.filter fun a => ofPrefix j.castSucc α + unit j a ∈ sourceLabels clean s

variable {symbols A}

/-- The read terms of a truncation with cutoff between two budgets. Source: `04-calculus.tex:288–306`. -/
theorem read_between {s : Source m q} {α : Space j.castSucc.val} {B B' : ℝ}
    (reached : ofPrefix j.castSucc α ∈ readLabels symbols A clean sign s j.val)
    (T : PrefixTruncation (sourceAtlas symbols A s).tree sign j α B) (small : ∀ a ∈ T.terms, a < B') (z : NodePoint symbols A sign j) :
    z.Between clean s (ofPrefix j.castSucc α) B B' (readTerms clean s α T.terms) where
  complete a ha out := by
    classical
    obtain ⟨lt, _, mem⟩ := (kids_finite symbols A clean sign j s _ B).mem_toFinset.mp ha
    rw [child_label]
    refine value_absent symbols A (fun h => out ?_) z.next
    exact Finset.mem_filter.mpr ⟨(T.exact_terms a).mpr ⟨h, lt.trans T.deeper⟩, mem.2⟩
  bounded a ha out := by
    classical
    refine (out ((kids_finite symbols A clean sign j s _ B').mem_toFinset.mpr ⟨small a (Finset.mem_filter.mp ha).1, cut_ofPrefix α, ?_,
      (Finset.mem_filter.mp ha).2⟩)).elim
    have child := ((T.exact_terms a).mp (Finset.mem_filter.mp ha).1).1
    refine ⟨by rw [cut_add, cut_unit_lt (Nat.lt_succ_self _)]; exact congrArg (· + unit j a) (cut_later (cut_ofPrefix α) (Nat.le_succ _)), fun l hl => ?_⟩
    rcases Nat.lt_or_ge l.val j.val with lt | ge
    · have same (i : Fin m) (hi : i.val < j.val) :
          exponentCoordinates m (ofPrefix j.castSucc α + unit j a) i = exponentCoordinates m (ofPrefix j.castSucc α) i := by
        rw [coordinates_add, unit_coordinates, ite_eq_right fun e => by rw [e] at hi; exact lt_irrefl _ hi, add_zero]
      have := reached.1.2 l lt
      rw [same l lt]
      convert this using 1
      exact congrArg _ (funext fun i => same ⟨i.val, i.isLt.trans l.isLt⟩ (i.isLt.trans lt))
    · obtain rfl : l = j := Fin.ext (le_antisymm (Nat.lt_succ_iff.mp hl) ge)
      rw [coordinates_add, unit_coordinates, ite_eq_left rfl, coordinate_of_cut (cut_ofPrefix α) le_rfl, zero_add]
      refine Or.inl ?_
      convert child using 1
      refine congrArg _ ?_
      rw [← takePrefix_ofPrefix α]
      funext i
      rw [PacketLabel.takePrefix, PacketLabel.takePrefix, coordinates_add, unit_coordinates,
        ite_eq_right fun e => i.isLt.ne (congrArg Fin.val e), add_zero, takePrefix_ofPrefix]

/-- At a nonzero label all terms are read. -/
theorem readTerms_nonzero {s : Source m q} {α : Space j.castSucc.val} (reached : ofPrefix j.castSucc α ∈ sourceLabels clean s)
    (nz : α ≠ 0) (T : Finset ℝ) : readTerms clean s α T = T := by
  classical
  have ne : ofPrefix j.castSucc α ≠ 0 := fun e => nz (by rw [← prefixOf_ofPrefix j.castSucc α, e, prefixOf_zero])
  refine Finset.filter_true_of_mem fun a _ => ?_
  have nonneg (h : 0 ≤ ofPrefix j.castSucc α) : 0 ≤ ofPrefix j.castSucc α + unit j a := by
    obtain ⟨i, before, at'⟩ := first_difference (lt_of_le_of_ne h (Ne.symm ne))
    have lt : i.val < j.val := by
      by_contra ge
      rw [coordinate_of_cut (cut_ofPrefix α) (not_lt.mp ge), coordinates_zero] at at'
      exact lt_irrefl _ at'
    have same (l : Fin m) (hl : l.val < j.val) :
        exponentCoordinates m (ofPrefix j.castSucc α + unit j a) l = exponentCoordinates m (ofPrefix j.castSucc α) l := by
      rw [coordinates_add, unit_coordinates, ite_eq_right fun e => by rw [e] at hl; exact lt_irrefl _ hl, add_zero]
    refine (lt_of_first_difference i (fun l hl => ?_) ?_).le
    · rw [same l ((show l.val < i.val from hl).trans lt)]
      exact before l hl
    · rw [same i lt]
      exact at'
  cases s with
  | main =>
    cases clean with
    | false => trivial
    | true => exact nonneg reached
  | equation r => exact nonneg reached
  | symbol i l im =>
    obtain ⟨h1, h2⟩ := reached
    have lt : i.val < j.val := by
      by_contra ge
      refine ne ?_
      rw [← h1]
      refine coordinates_ext fun c => ?_
      rw [cut_coordinates]
      split_ifs with hc
      · rfl
      · exact coordinate_of_cut (cut_ofPrefix α) ((not_lt.mp ge).trans (not_lt.mp hc))
    refine ⟨?_, ?_⟩
    · rw [cut_add, h1, cut_unit_ge lt.le, add_zero]
    · rw [coordinates_add, unit_coordinates, ite_eq_right fun e => by rw [e] at lt; exact lt_irrefl _ lt, add_zero]
      exact h2

/-- An arbitrary scalar is read at all terms. -/
theorem readTerms_main (α : Space j.castSucc.val) (T : Finset ℝ) :
    readTerms (q := q) false .main α T = T := by
  classical
  exact Finset.filter_true_of_mem fun a _ => trivial

/-- At the zero prefix of an equation, of the symbol of the node, and of a positive scalar the read terms are the
nonnegative ones. Source: `04-calculus.tex:494–537`. -/
theorem readTerms_zero {s : Source m q} (T : Finset ℝ) (kind : (s = .main ∧ clean = true) ∨ (∃ r, s = .equation r) ∨
    ∃ l im, s = .symbol j l im) : readTerms clean s (0 : Space j.castSucc.val) T = T.filter (0 ≤ ·) := by
  classical
  unfold readTerms
  refine Finset.filter_congr fun a _ => ?_
  rw [ofPrefix_zero, zero_add]
  rcases kind with ⟨rfl, rfl⟩ | ⟨r, rfl⟩ | ⟨l, im, rfl⟩
  · exact unit_order
  · exact unit_order
  · change (cut j.val (unit j a) = 0 ∧ 0 ≤ exponentCoordinates m (unit j a) j) ↔ 0 ≤ a
    rw [unit_coordinates, ite_eq_left rfl]
    exact and_iff_right (cut_unit_ge le_rfl a)

/-! ### Representatives at a point of the graph -/

variable {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

/-- The remainder of an old transition in representatives at the inner sheet is the remainder of the node.
Source: `04-calculus.tex:95–109,280–304,356–402`. -/
theorem representative_remainder (g : GraphNode G sign j) (s : Source m q) (α : Space j.castSucc.val) (T : Finset ℝ)
    {x : ComplexSpace ((n + q) + k)}
    (parent : RepresentativeAt ((sourceAtlas symbols A s).raw sign ⟨j.castSucc, α⟩) (G.erase g.lift) x)
    (child : ∀ a : T, RepresentativeAt ((sourceAtlas symbols A s).raw sign (PacketLabel.child j α a.val)) (G.erase g.nextLift) x)
    (log : RepresentativeAt (S.context.logarithm sign j j) (G.erase g.lift) x) (at' : x = (g.toNode symbols A).inner g.point) :
    (fun y => ((sourceAtlas symbols A s).raw sign ⟨j.castSucc, α⟩).value parent.representative y -
      ∑ a : T, Complex.exp (-(a.val : ℂ) * Complex.exp ((S.context.logarithm sign j j).value log.representative y)) *
        ((sourceAtlas symbols A s).raw sign (PacketLabel.child j α a.val)).value (child a).representative y) =ᶠ[𝓝 x]
      (g.toNode symbols A).cutRemainder s (ofPrefix j.castSucc α) T := by
  have h0 := Reading.value_full (At := sourceAtlas symbols A) (sign := sign) (p := j.castSucc) (s := s) (α := α) parent
  have h1 : ∀ a : T, Reading.value s (PacketLabel.child j α a.val).2 (.full (At := sourceAtlas symbols A) (sign := sign) (G.erase g.nextLift))
      =ᶠ[𝓝 x] ((sourceAtlas symbols A s).raw sign (PacketLabel.child j α a.val)).value (child a).representative := fun a =>
    Reading.value_full (At := sourceAtlas symbols A) (sign := sign) (p := j.succ) (s := s) (α := (PacketLabel.child j α a.val).2) (child a)
  have h2 : (S.context.logarithm sign j j).value log.representative =ᶠ[𝓝 x] (S.context.logarithm sign j j).value g.log.representative := by
    have dom : x ∈ (S.context.logarithm sign j j).domain g.log.representative := by
      rw [at', GraphNode.toNode_inner]
      exact g.log.contains
    filter_upwards [(((S.context.logarithm sign j j).domain_open log.representative).inter
      ((S.context.logarithm sign j j).domain_open g.log.representative)).mem_nhds ⟨log.contains, dom⟩] with y hy
    exact (S.context.logarithm sign j j).overlap _ _ (log.same_lift.trans g.log.same_lift.symm) hy
  filter_upwards [h0, eventually_all.mpr h1, h2] with y e0 e1 e2
  unfold NodePoint.cutRemainder
  rw [prefixOf_ofPrefix, ← Finset.sum_coe_sort T]
  refine congrArg₂ (· - ·) e0.symm (Finset.sum_congr rfl fun a _ => ?_)
  rw [child_label, e2]
  exact congrArg (_ * ·) (e1 a).symm

variable (symbols A) in
/-- For every old transition there are finitely many labels of the next depth, and then finitely many demands on the sheets, the
rate and the raw functions at these labels and one distance, such that the estimate of its read terms, in any representatives at
the inner sheet, pays the demands of the node for this transition. Source: `04-calculus.tex:95–109,280–306,494–537`. -/
theorem transition_payment {gain : ℝ} (c : ℝ) (gain0 : 0 < gain) {s : Source m q} (hs : Source.At (j.val + 1) s)
    (α : Space j.castSucc.val) (B : ℝ) : ∃ t : Finset (OldItem m q), ∀ {M : ℝ}, M < B → ∀ (N : ℕ) (K : ℝ),
    ∃ (D : Finset (Demand m n k q)) (far : ℝ), (∀ d ∈ D, d.Primitive ∧ d.Within t) ∧ ∀ g : GraphNode G sign j, g.Solves symbols A →
      (∀ d ∈ D, (g.toNode symbols A).Meets clean gain c d) → far ≤ (g.toNode symbols A).scale →
      ∀ (T : PrefixTruncation (sourceAtlas symbols A s).tree sign j α B), (∀ a ∈ T.terms, a < max 0 B + 1) →
        ∀ (parent : RepresentativeAt ((sourceAtlas symbols A s).raw sign ⟨j.castSucc, α⟩) (G.erase g.lift)
            ((g.toNode symbols A).inner g.point))
          (child : ∀ a : readTerms clean s α T.terms, RepresentativeAt ((sourceAtlas symbols A s).raw sign (PacketLabel.child j α a.val))
            (G.erase g.nextLift) ((g.toNode symbols A).inner g.point))
          (log : RepresentativeAt (S.context.logarithm sign j j) (G.erase g.lift) ((g.toNode symbols A).inner g.point)),
        (∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
          ‖complexIndependentJet w (fun y => ((sourceAtlas symbols A s).raw sign ⟨j.castSucc, α⟩).value parent.representative y -
            ∑ a : readTerms clean s α T.terms,
              Complex.exp (-(a.val : ℂ) * Complex.exp ((S.context.logarithm sign j j).value log.representative y)) *
                ((sourceAtlas symbols A s).raw sign (PacketLabel.child j α a.val)).value (child a).representative y)
            ((g.toNode symbols A).inner g.point)‖ ≤ K * Real.exp (-B * (g.toNode symbols A).scale)) →
        ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
          (g.toNode symbols A).Meets clean gain c (.transition s (ofPrefix j.castSucc α) B w M) := by
  classical
  obtain ⟨t, _, stage⟩ := truncation_demands symbols A clean c gain0 hs (ofPrefix j.castSucc α) B (max 0 B + 1)
  refine ⟨t, fun {M} lt N K => ?_⟩
  obtain ⟨D, primitive, hD⟩ := stage (M := M) (M' := (M + B) / 2) (by linarith) (by linarith) N
  obtain ⟨far, hfar⟩ := exists_far K (M := (M + B) / 2) (B := B) (by linarith)
  refine ⟨D, far, primitive, fun g solves meets distance T small parent child log bound w hw _ _ reached => ?_⟩
  refine hD (g.toNode symbols A) solves.exact meets _ (read_between clean reached T small _) (fun w hw => ?_) w hw
  have near := representative_remainder (symbols := symbols) (A := A) g s α (readTerms clean s α T.terms) parent child log rfl
  refine ⟨?_, ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq ?_ near.symm
    refine ContDiffAt.sub ?_ (ContDiffAt.sum fun a _ => ContDiffAt.mul ?_ ?_)
    · exact (((sourceAtlas symbols A s).raw sign ⟨j.castSucc, α⟩).smooth _).contDiffAt
        ((((sourceAtlas symbols A s).raw sign ⟨j.castSucc, α⟩).domain_open _).mem_nhds parent.contains)
    · refine SmoothAt.cexp (contDiffAt_const.mul (SmoothAt.cexp ?_))
      exact ((S.context.logarithm sign j j).smooth _).contDiffAt (((S.context.logarithm sign j j).domain_open _).mem_nhds log.contains)
    · exact (((sourceAtlas symbols A s).raw sign (PacketLabel.child j α a.val)).smooth _).contDiffAt
        ((((sourceAtlas symbols A s).raw sign (PacketLabel.child j α a.val)).domain_open _).mem_nhds (child a).contains)
  · have := (bound w hw).trans (hfar _ distance)
    rw [(jet_germ w near).eq_of_nhds] at this
    exact this

#print axioms read_between
#print axioms readTerms_nonzero
#print axioms readTerms_zero
#print axioms representative_remainder
#print axioms transition_payment

end Hilbert16.CleanRoom.Series
