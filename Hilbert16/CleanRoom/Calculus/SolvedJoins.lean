import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.ChildIsolation.FiniteBudget
import Hilbert16.CleanRoom.Calculus.FormulaGerms
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SeriesLabels
import Hilbert16.CleanRoom.Calculus.ServedTransitions
import Hilbert16.CleanRoom.Calculus.SolvedBandBounds
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.FormalChildren
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.LocalJetBound
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The joins of the backgrounds of a solved member

The zero child of a background of the solved core is the background of the next band, and all other children are positive. So a
transition of the background with a budget below the least positive child compares two adjacent backgrounds on the owning fringe.
On the good collar the own scale is comparable to the join cost, as the join angles of a family in angular rooms are fixed.
Source: `03-separation.tex:115–147,1074–1090`; `04-calculus.tex:141–158,280–306`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.ScaleLoss

open Filter Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_positive_floor {α : Type*} [Finite α] (f : α → ℝ) (pos : ∀ a, 0 < f a) : ∃ κ : ℝ, 0 < κ ∧ ∀ a, κ ≤ f a := by
  rcases isEmpty_or_nonempty α with empty | _
  · exact ⟨1, one_pos, fun a => empty.elim a⟩
  · obtain ⟨a, h⟩ := Finite.exists_min f
    exact ⟨f a, pos a, h⟩

/-- On the good collar the own scale is at least a fixed multiple of the join cost. Source: `02-flags.tex:581–597`;
`03-separation.tex:1074–1090`. -/
theorem exists_collar_cost (A : ControlledPacketTests F b R ι) (rooms : A.InAngularRooms) :
    ∃ L κ, 0 < κ ∧ ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).collar → Far (A.test i).path L z.re →
      κ * (A.test i).path.joinCost j z.re ≤ (((A.test i).geometry.determination sign j).scale j z).re := by
  obtain ⟨par, _, inside⟩ := rooms
  rcases isEmpty_or_nonempty ι with empty | ⟨⟨i₀⟩⟩
  · exact ⟨0, 1, one_pos, fun i => empty.elim i⟩
  obtain ⟨κ, κ0, low⟩ := exists_positive_floor (fun j => par.epsilon j / 4) fun j => by
    rw [← (inside i₀).1 j]
    exact div_pos ((A.test i₀).geometry.epsilon_positive j) four_pos
  obtain ⟨L, error⟩ := exists_error A (ε := 1 / 2) (by norm_num)
  refine ⟨L, κ, κ0, fun i sign j z hz far => ?_⟩
  let G := (A.test i).geometry
  let P := (A.test i).path
  have err : G.error.value z.re ≤ 1 / 2 := error i sign j z hz.1 far
  have hr : 0 < P.rate j z.re := G.rates_positive sign j z.re hz.1.1
  have hwidth := G.collar_width_quarter sign j z.re hz.1.1
  have eps := G.epsilon_positive j
  have thin : (1 + G.error.value z.re) * P.rate j z.re * (G.room sign j).collarWidth z.re ≤ G.epsilon j / (2 * P.rate j z.re) := by
    have coef : 0 ≤ (1 + G.error.value z.re) * P.rate j z.re := by
      have := G.error.nonnegative z.re
      positivity
    calc _ ≤ (1 + G.error.value z.re) * P.rate j z.re * (G.epsilon j / (4 * (P.rate j z.re) ^ 2)) :=
          mul_le_mul_of_nonneg_left hwidth coef
      _ = (1 + G.error.value z.re) / 4 * (G.epsilon j / P.rate j z.re) := by field_simp
      _ ≤ (1 / 2 : ℝ) * (G.epsilon j / P.rate j z.re) := mul_le_mul_of_nonneg_right (by linarith) (div_nonneg eps.le hr.le)
      _ = _ := by ring
  have J : 0 ≤ P.joinCost j z.re := (div_pos (Real.exp_pos _) hr).le
  have half : (1 : ℝ) / 2 ≤ Real.exp (-G.error.value z.re) := by linarith [Real.add_one_le_exp (-G.error.value z.re)]
  have own : κ ≤ G.epsilon j / 4 := (low j).trans_eq (by rw [← (inside i).1 j])
  calc κ * P.joinCost j z.re ≤ G.epsilon j / 4 * P.joinCost j z.re := mul_le_mul_of_nonneg_right own J
    _ = 1 / 2 * (G.epsilon j * P.joinCost j z.re / 2) := by ring
    _ ≤ Real.exp (-G.error.value z.re) * (G.epsilon j * P.joinCost j z.re / 2) :=
        mul_le_mul_of_nonneg_right half (div_nonneg (mul_nonneg eps.le J) two_pos.le)
    _ = Real.exp (-G.error.value z.re) * G.epsilon j * P.joinCost j z.re / 2 := by ring
    _ ≤ _ := Hilbert16.ChildIsolation.collar_scale_re_lower G sign j z hz thin

end Hilbert16.CleanRoom.ScaleLoss

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.RetestCompatibility.DerivativePassive
open scoped Topology

section Difference

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {K : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T : PacketTest F n b R} {E : PacketEvaluation K T}

/-- The remainder of a parent at the term zero alone is the difference of the parent and this child.
Source: `04-calculus.tex:141–158,280–306`. -/
theorem zero_remainder_jet {p L : PacketAtom K} {c : ℝ → PacketAtom K} {D : Set ℂ} (V : FormulaEvaluation E (remainderFormula p L c {0}) D)
    {z : ℂ} (hz : z ∈ D) {Dp Dc : Set ℂ} (vp : LiftedEvaluation p.function Dp T.input) (vc : LiftedEvaluation (c 0).function Dc T.input)
    (hp : z ∈ Dp) (hc : z ∈ Dc) (lp : vp.lift = (p.evaluation E).lift) (lc : vc.lift = ((c 0).evaluation E).lift)
    (logarithm : Nonempty (RepresentativeAt L.function (L.evaluation E).lift (T.input z))) (w : List (ComplexDerivativeSlot (n + k))) :
    V.jet w z = vp.jet w z - vc.jet w z := by
  obtain ⟨W₁, r₁, _, zW₁, tag₁, read₁⟩ := vp.locally_represented z hp
  obtain ⟨W₂, r₂, _, zW₂, tag₂, read₂⟩ := vc.locally_represented z hc
  obtain ⟨dom₁, jet₁⟩ := read₁ z ⟨zW₁, hp⟩
  obtain ⟨dom₂, jet₂⟩ := read₂ z ⟨zW₂, hc⟩
  obtain ⟨r₃⟩ := logarithm
  have overlap {g : LiftedFunction Tag (n + k)} {r : g.Representative} {τ : Tag} (dom : T.input z ∈ g.domain r) (tag : g.tag r = τ)
      (s : RepresentativeAt g τ (T.input z)) : g.value s.representative =ᶠ[𝓝 (T.input z)] g.value r := by
    filter_upwards [((g.domain_open s.representative).inter (g.domain_open r)).mem_nhds ⟨s.contains, dom⟩] with y hy
    exact g.overlap _ _ (s.same_lift.trans tag.symm) hy
  rw [remainder_jet V hz (fp := p.function.value r₁) (fL := L.function.value r₃.representative) (fc := fun _ => (c 0).function.value r₂)
    (fun s => overlap dom₁ (tag₁.trans lp) s) (fun s => overlap r₃.contains r₃.same_lift s)
    (fun a ha => by
      obtain rfl := Finset.mem_singleton.mp ha
      exact fun s => overlap dom₂ (tag₂.trans lc) s) w, jet₁, jet₂]
  have plain : (fun y => p.function.value r₁ y - ∑ a ∈ ({0} : Finset ℝ), Complex.exp (-(a : ℂ) *
      Complex.exp (L.function.value r₃.representative y)) * (c 0).function.value r₂ y) =
        fun y => p.function.value r₁ y - (c 0).function.value r₂ y := by
    funext y
    rw [Finset.sum_singleton, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul]
  rw [plain]
  exact Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux.jet_sub ((p.function.domain_open r₁).inter ((c 0).function.domain_open r₂))
    ((p.function.smooth r₁).mono inter_subset_left) (((c 0).function.smooth r₂).mono inter_subset_right) w ⟨dom₁, dom₂⟩

end Difference

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  (D : PullRoom G) {Mark : Type} (path : G.Lift → Mark) (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool)
  (hC : clean = true → C.tree.array.IsPositive)
  (inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain)
  (marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = G.erase (D.realLift y))
  (tag : G.Lift) (direction : Fin (n + k)) (lists : ItemDomainLists m n b)

local notation "solved" => listedCore (seriesCore G D path C clean hC inside marks) tag direction lists

/-- All children of the backgrounds of the series core at the zero prefix, except the zero child, lie above one positive number.
Source: `04-calculus.tex:141–158,245–285`. -/
theorem exists_positive_child_series : ∃ a₁ : ℝ, 0 < a₁ ∧ ∀ l sign (j : Fin m) a, a ∈ ((seriesCore G D path C clean hC inside marks).backgroundAtlas l).tree.children sign j 0 →
    a < a₁ → a = 0 := by
  classical
  have each (x : Fin m × Bool × Fin m) : ∃ a₁ : ℝ, 0 < a₁ ∧
      ∀ a, a ∈ ((seriesCore G D path C clean hC inside marks).backgroundAtlas x.1).tree.children x.2.1 x.2.2 0 → a < a₁ → a = 0 := by
    have fin := ((seriesCore G D path C clean hC inside marks).backgroundAtlas x.1).tree.children_left_finite x.2.1 x.2.2 0 1
    have sub : {a : ℝ | a ∈ ((seriesCore G D path C clean hC inside marks).backgroundAtlas x.1).tree.children x.2.1 x.2.2 0 ∧ a ≤ 1 ∧ a ≠ 0}.Finite :=
      fin.subset fun a h => ⟨h.1, h.2.1⟩
    obtain ⟨κ, κ0, low⟩ := exists_positive_floor (fun a : sub.toFinset => a.val) fun a => by
      have h := (sub.mem_toFinset).mp a.property
      exact lt_of_le_of_ne ((seriesCore G D path C clean hC inside marks).background_nonnegative_children x.1 x.2.1 x.2.2 a h.1) (Ne.symm h.2.2)
    refine ⟨min κ 1, lt_min κ0 one_pos, fun a ha lt => ?_⟩
    by_contra ne
    exact absurd (low ⟨a, sub.mem_toFinset.mpr ⟨ha, (lt.trans_le (min_le_right _ _)).le, ne⟩⟩) (not_le.mpr (lt.trans_le (min_le_left _ _)))
  choose f pos h using each
  obtain ⟨κ, κ0, low⟩ := exists_positive_floor f pos
  exact ⟨κ, κ0, fun l sign j a ha lt => h (l, sign, j) a ha (lt.trans_le (low _))⟩

/-- All children of the backgrounds of the solved core at the zero prefix, except the zero child, lie above one positive number.
Source: `04-calculus.tex:141–158,245–285`. -/
theorem exists_positive_child : ∃ a₁ : ℝ, 0 < a₁ ∧ ∀ l sign (j : Fin m) a, a ∈ ((solved).backgroundAtlas l).tree.children sign j 0 →
    a < a₁ → a = 0 := by
  exact exists_positive_child_series D path C clean hC inside marks

/-- Two adjacent backgrounds of the solved core on the owning fringe, with their derivatives. Finitely many old items, and then for
every number of derivatives finitely many demands at them, serve all points, at determinations where the solved functions have the germs
of the evaluation. The kept old items and the demands come before the item domains of the solved core.
Source: `03-separation.tex:115–147`;
`04-calculus.tex:46–77,141–158,280–306`. -/
theorem exists_join_demands_lists (logs : ∀ sign j, C.logarithm sign j j = S.context.logarithm sign j j) {gain c : ℝ} (gain0 : 0 < gain)
    (c0 : 0 < c) (low : ∀ sign (j : Fin m), ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g) :
    ∃ (β : ℝ) (kept : Finset (OldItem m q)), 0 < β ∧ ∀ N : ℕ, ∃ X : Finset (Demand m n k q), (∀ d ∈ X, d.Within kept) ∧
      ∀ (lists : ItemDomainLists m n b) (W : PacketRequest m n k b) (T : PacketTest F n b W) (E : PacketEvaluation (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) T) l sign (j : Fin m) (h : j.val + 1 < m) (z : ℂ),
        z ∈ (T.geometry.room sign j).fringe →
        ∀ L L' : G.Lift, GermsServed (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) sign j (E.lift sign j) (nextLift E sign j) L L' (T.input z) →
        ServedPoint (contextSymbols S) (C.backgroundAtlas l) true gain c X sign j L L' (T.input z) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          ‖(E.background sign j l).jet w z - (E.background sign ⟨j.val + 1, h⟩ l).jet w z‖ ≤
            Real.exp (-β * ((T.geometry.determination sign j).scale j z).re) := by
  classical
  obtain ⟨a₁, a0, least⟩ := exists_positive_child_series D path C clean hC inside marks
  have complete (l : Fin m) (sign : Bool) (j : Fin m) : ∀ a < a₁,
      seriesValue (contextSymbols S) (C.backgroundAtlas l) true sign j.succ (PacketLabel.child j 0 a).2 ≠ 0 → a ∈ ({0} : Finset ℝ) :=
    fun a lt nz => Finset.mem_singleton.mpr (least l sign j a (Or.inl (Or.inl nz)) lt)
  choose kept stage using fun x : Fin m × Bool × Fin m => remainder_demands (symbols := contextSymbols S) (A := C.backgroundAtlas x.1)
    (clean := true) (hA := fun _ => C.background_positive x.1) (sign := x.2.1) (j := x.2.2) (G := G) (R := R) (B := B) gain0 c0 (low _ _) 0
    (half_lt_self a0) (complete x.1 x.2.1 x.2.2)
  refine ⟨a₁ / 2, Finset.univ.biUnion kept, half_pos a0, fun N => ?_⟩
  choose X within bound using fun x => stage x N
  refine ⟨Finset.univ.biUnion X, fun d hd => ?_, fun lists W T E l sign j h z hz L L' germs served w hw => ?_⟩
  · obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hd
    exact (within x d hx).mono (Finset.subset_biUnion_of_mem kept (Finset.mem_univ x))
  have room : (T.geometry.room sign j).fringe ⊆ (T.geometry.room sign j).domain := fun z hz => hz.1
  have next : (T.geometry.room sign j).fringe ⊆ (T.geometry.room sign ⟨j.val + 1, h⟩).domain := T.geometry.fringe_overlap sign j h
  have label : PacketLabel.child j 0 0 = (⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩ : PacketLabel m) := by
    refine congrArg (fun α : Space (j.val + 1) => (⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, α⟩ : PacketLabel m)) ?_
    funext a
    refine Fin.lastCases ?_ (fun a => ?_) a
    · exact Fin.snoc_last (α := fun _ => ℝ) _ _
    · exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _
  have childDomain : (T.geometry.room sign j).fringe ⊆ E.backgroundRawDomain l sign (PacketLabel.child j 0 0) := by
    rw [label]
    exact next.trans (E.background_zero_prefix l sign ⟨j.val + 1, h⟩)
  let V : FormulaEvaluation E (remainderFormula (.background sign j l) (.logarithm sign j j)
      (fun a => .backgroundRaw l sign (PacketLabel.child j 0 a)) {0}) (T.geometry.room sign j).fringe :=
    remainderEvaluation room room fun a ha => by
      obtain rfl := Finset.mem_singleton.mp ha
      exact childDomain
  have small := bound (l, sign, j) (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) _ _ (background_atoms D path C clean hC inside marks tag direction lists logs l sign j) W T E _ V
    (E.background_lift sign j l) (fun a _ => backgroundRaw_nextLift E l sign j 0 a) z hz hz.1 L L' (germs.1.background l)
    (germs.1.logarithm _) (fun a _ => (germs.child _ a).2 l) (served.mono (Finset.subset_biUnion_of_mem X (Finset.mem_univ (l, sign, j)))) w hw
  have value : (E.backgroundRaw l sign (PacketLabel.child j 0 0)).jet w z = (E.background sign ⟨j.val + 1, h⟩ l).jet w z := by
    rw [label]
    exact E.background_zero_value l sign ⟨j.val + 1, h⟩ w z (next hz)
  rw [← value, ← zero_remainder_jet V hz (E.background sign j l) (E.backgroundRaw l sign (PacketLabel.child j 0 0)) hz.1 (childDomain hz)
    rfl rfl (lifted_representative (E.logarithm sign j j) hz.1) w]
  exact small

/-- Two adjacent backgrounds of the solved core on the owning fringe, with their derivatives. Finitely many old items, and then for
every number of derivatives finitely many demands at them, serve all points, at determinations where the solved functions have the germs
of the evaluation. Source: `03-separation.tex:115–147`;
`04-calculus.tex:46–77,141–158,280–306`. -/
theorem exists_join_demands (logs : ∀ sign j, C.logarithm sign j j = S.context.logarithm sign j j) {gain c : ℝ} (gain0 : 0 < gain)
    (c0 : 0 < c) (low : ∀ sign (j : Fin m), ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g) :
    ∃ (β : ℝ) (kept : Finset (OldItem m q)), 0 < β ∧ ∀ N : ℕ, ∃ X : Finset (Demand m n k q), (∀ d ∈ X, d.Within kept) ∧
      ∀ (W : PacketRequest m n k b) (T : PacketTest F n b W) (E : PacketEvaluation solved T) l sign (j : Fin m) (h : j.val + 1 < m) (z : ℂ),
        z ∈ (T.geometry.room sign j).fringe →
        ∀ L L' : G.Lift, GermsServed solved sign j (E.lift sign j) (nextLift E sign j) L L' (T.input z) →
        ServedPoint (contextSymbols S) (C.backgroundAtlas l) true gain c X sign j L L' (T.input z) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          ‖(E.background sign j l).jet w z - (E.background sign ⟨j.val + 1, h⟩ l).jet w z‖ ≤
            Real.exp (-β * ((T.geometry.determination sign j).scale j z).re) := by
  obtain ⟨β, kept, β0, stage⟩ := exists_join_demands_lists D path C clean hC inside marks tag direction logs gain0 c0 low
  exact ⟨β, kept, β0, fun N => by obtain ⟨X, within, h⟩ := stage N; exact ⟨X, within, h lists⟩⟩

#print axioms Hilbert16.CleanRoom.ScaleLoss.exists_collar_cost
#print axioms zero_remainder_jet
#print axioms exists_join_demands
#print axioms exists_join_demands_lists

end Hilbert16.CleanRoom.Series
