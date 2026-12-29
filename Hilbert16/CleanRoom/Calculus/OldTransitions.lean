import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.CleanRoom.Calculus.OldDemands
/-! # The transitions of the old list pay the demands

An old transition is estimated with a truncation of the tree of its source. The terms which are read are those whose
label is read: all terms, except at the zero prefix of an equation, of the owning symbol of the node and of a positive
scalar, where the negative terms are deleted. In any representatives of the old raw functions and of the logarithm at the
inner sheet, the estimate of the read terms pays the demand of the transition.
Source: `04-calculus.tex:95–109,280–306,356–402,494–537`. -/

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

end Hilbert16.CleanRoom.Series
