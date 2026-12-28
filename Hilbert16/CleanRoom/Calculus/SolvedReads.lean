import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.PlaceReads
import Hilbert16.CleanRoom.Calculus.PulledCore
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScheduledGrowthExponents
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SeriesLabels
import Hilbert16.CleanRoom.Calculus.SheetCoverage
import Hilbert16.CleanRoom.Calculus.SheetGrowth
import Hilbert16.CleanRoom.Calculus.SolvedGrowth
import Hilbert16.CleanRoom.Calculus.SolvedNode
import Hilbert16.CleanRoom.Calculus.StagedOrder
import Hilbert16.Retest.PrefixSupport
/-! # The raw functions of the solved core at a read sheet

A sheet over an input is read when it solves the equations of its depth at a regular point, has bounded derivatives, and the old
raw functions at finitely many labels have representatives there, with one bound of their derivatives and one of their defects.
Then a raw function of the solved core is defined over the input. Its derivatives lie below the exponential of every number which
is large against the logarithm of the old bounds, and its defects below the old defects times this exponential. At a kept label
only the old raw function itself is read for the first bound.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,95–127,905–1004,1018–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
open Hilbert16.Retest (FlagExponent)
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean : Bool)

/-- A sheet over an input at which the old raw functions of some labels are bounded with their defects.
Source: `04-calculus.tex:46–77,95–127,905–977`. -/
structure SheetReadAt (t : Finset (OldItem m q)) (N : ℕ) (c C size mass : ℝ) {sign : Bool} {p : Fin (m + 1)} {L : G.Lift}
    {y : ComplexSpace (n + k)} (s : VectorRepresentativeAt (G.atDepth sign p) L y) : Prop where
  solves : ∀ r, ∀ᶠ y in 𝓝 y, Reading.value (At := sourceAtlas symbols A) (sign := sign) (p := p) (.equation r) 0
    (.full (G.erase L)) ((G.atDepth sign p).graphInput s.representative y) = 0
  regular : c ≤ ‖zeroJacobian symbols A sign p (.full (G.erase L)) ((G.atDepth sign p).graphInput s.representative y)‖
  jets : ∀ l sl, ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
    ‖complexIndependentJet w (slotD sl fun y => (G.atDepth sign p).graphInput s.representative y l) y‖ ≤ C
  raws : ∀ a ν, OldItem.raw a ν ∈ t → Source.At p.val a → ν ∈ readLabels symbols A clean sign a p.val →
    LiftedBound ((sourceAtlas symbols A a).raw sign ⟨p, prefixOf p ν⟩) (G.erase L)
      ((G.atDepth sign p).graphInput s.representative y) N size mass

/-- Over an input lies a read sheet with one determination. -/
def SheetRead (t : Finset (OldItem m q)) (N : ℕ) (c C size mass : ℝ) (sign : Bool) (p : Fin (m + 1)) (L : G.Lift)
    (y : ComplexSpace (n + k)) : Prop :=
  ∃ s : VectorRepresentativeAt (G.atDepth sign p) L y, SheetReadAt symbols A clean t N c C size mass s

variable {symbols A clean}

theorem SheetRead.mono {t t' : Finset (OldItem m q)} {N N' : ℕ} {c C C' size size' mass mass' : ℝ} {sign : Bool} {p : Fin (m + 1)}
    {L : G.Lift} {y : ComplexSpace (n + k)} (h : SheetRead symbols A clean t N c C size mass sign p L y) (sub : t' ⊆ t) (le : N' ≤ N)
    (hC : C ≤ C') (hs : size ≤ size') (hm : mass ≤ mass') : SheetRead symbols A clean t' N' c C' size' mass' sign p L y := by
  obtain ⟨s, h⟩ := h
  exact ⟨s, h.solves, h.regular, fun l sl w hw => (h.jets l sl w (hw.trans le)).trans hC,
    fun a ν ha at' hν => (h.raws a ν (sub ha) at' hν).mono le hs hm⟩

theorem SheetRead.served {t : Finset (OldItem m q)} {N : ℕ} {c C size mass scale mass' : ℝ} {sign : Bool} {p : Fin (m + 1)}
    {L : G.Lift} {y : ComplexSpace (n + k)} (h : SheetRead symbols A clean t N c C size mass sign p L y)
    (far : (N : ℝ) ≤ scale) (hC : C ≤ Real.exp (scale / (N + 1))) (hs : size ≤ Real.exp (scale / (N + 1)))
    (pos : 0 < mass') (hm : mass ≤ mass') : SheetServed symbols A clean c t N scale mass' sign p L y := by
  obtain ⟨s, h⟩ := h
  exact sheetServed_of_bounds s h.solves h.regular h.jets h.raws far hC hs pos hm

variable (symbols A clean)

/-! ### Coverage -/

section Cover

variable (hA : clean = true → A.tree.array.IsPositive)

open Classical in
/-- The old labels which a label of the solved core needs. -/
def coverItems (sign : Bool) (x : PacketLabel m) : Finset (OldItem m q) :=
  (coverSet symbols A clean hA sign x).image fun a => .raw a.1 (ofPrefix x.1 a.2)

variable {symbols A clean} in
/-- Over a read sheet the raw function of a label is defined. Source: `04-calculus.tex:46–57,95–109,905–1004,1068–1105`. -/
theorem SheetRead.covered {t : Finset (OldItem m q)} {N : ℕ} {c C size mass : ℝ} {sign : Bool} {x : PacketLabel m}
    {L : G.Lift} {y : ComplexSpace (n + k)} (h : SheetRead symbols A clean t N c C size mass sign x.1 L y) (c0 : 0 < c)
    (sub : coverItems symbols A clean hA sign x ⊆ t) :
    Nonempty (RepresentativeAt ((G.atDepth sign x.1).pullback G.erase (labelRaw symbols A clean hA sign x)) L y) := by
  classical
  obtain ⟨s, h⟩ := h
  refine solvedRaw_covered symbols A clean hA ⟨s, fun a ha => ?_, fun z => ?_⟩
  · obtain ⟨at', label⟩ := coverSet_old symbols A clean hA sign x (Finset.mem_coe.mpr ha)
    obtain ⟨r, _⟩ := h.raws a.1 _ (sub (Finset.mem_image_of_mem (fun a => OldItem.raw a.1 (ofPrefix x.1 a.2)) ha)) at' label
    rw [prefixOf_ofPrefix] at r
    exact ⟨r⟩
  · have := h.regular
    rw [z, norm_zero] at this
    exact absurd this (not_le.mpr c0)

end Cover

/-! ### Bounds -/

/-- The derivatives of one old raw function along a good sheet. Source: `04-calculus.tex:59–71,95–127`. -/
theorem kept_sheet_bounds {c : ℝ} {sign : Bool} {p : Fin (m + 1)} {a : Source m q} (ha : Source.At p.val a) {ν : FlagExponent m}
    (hν : ν ∈ readLabels symbols A clean sign a p.val) (N : ℕ) :
    ∃ N', ∀ z : SheetPoint symbols A sign p, z.Exact c → z.Good clean {.raw a ν} N' →
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        ‖complexIndependentJet w (fun y => Reading.value a (prefixOf p ν) z.read (z.sheet y)) z.point‖ ≤ Real.exp z.scale := by
  have own : OldItem.raw a ν ∈ ({.raw a ν} : Finset (OldItem m q)) := Finset.mem_singleton_self _
  have Q := SheetPoint.good_stages (symbols := symbols) (A := A) (sign := sign) (p := p) (clean := clean) c
  have value : JetOrder (SheetPoint.goodFilter clean symbols A sign p c {.raw a ν}) SheetPoint.scale (fun z => z.sheet z.point) N 0
      fun z => Reading.value a (prefixOf p ν) z.read :=
    SheetPoint.good_order (fun z _ g => g.smooth a ν own ha hν) (fun z N _ g w hw => g.raw a ν own ha hν w hw) N
  have along := value.comp (Q.large _) (Q.first (good_sheets clean c).smooth _) fun l s =>
    Order.later Q bot_le ((good_sheets clean c).tame l s N)
  obtain ⟨N', h⟩ := SheetPoint.exists_of_good (along.small (neg_lt_zero.mpr one_pos))
  refine ⟨N', fun z exact good w hw => (h z exact good w hw).2.trans_eq ?_⟩
  rw [neg_neg, one_mul]

variable (hA : clean = true → A.tree.array.IsPositive)

/-- The derivatives and the defects of a raw function of the solved core over a read sheet, also when it is cut to an open set. The
old labels depend on the label alone. Source: `03-separation.tex:91–112`; `04-calculus.tex:59–71,95–127,1018–1105`. -/
theorem read_growth {c : ℝ} (c0 : 0 < c) (sign : Bool) (x : PacketLabel m) :
    let t := growthExponents symbols A clean c0 sign x
    ∀ N, ∃ N', ∀ (g : LiftedFunction G.Lift (n + k)) (U : Set (ComplexSpace (n + k))) (hU : IsOpen U),
      g = liftedCut ((G.atDepth sign x.1).pullback G.erase (labelRaw symbols A clean hA sign x)) U hU →
      ∀ (D : Set ℂ) (input : ℂ → ComplexSpace (n + k)) (V : LiftedEvaluation g D input) (z : ℂ), z ∈ D → ∀ (C size mass Λ : ℝ),
        SheetRead symbols A clean t N' c C size mass sign x.1 V.lift (input z) → 0 ≤ mass → (N' : ℝ) ≤ Λ →
        C ≤ Real.exp (Λ / (N' + 1)) → size ≤ Real.exp (Λ / (N' + 1)) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → ‖V.jet w z‖ ≤ Real.exp Λ ∧
          ∀ i, ‖liftedDefect V w (.independent i) z‖ ≤ 2 * (mass * Real.exp Λ) := by
  intro t N
  have h := evaluated_growth symbols A clean hA (G := G) c0 sign x
  obtain ⟨N', bounds⟩ := h N
  refine ⟨N', fun g U hU same D input V z hz C size mass Λ read mass0 far hC hs w hw => ?_⟩
  have all (η : ℝ) (hη : 0 < η) := bounds g U hU same D input V z hz Λ (mass + η)
    (read.served far hC hs (by linarith) (by linarith)) w hw
  refine ⟨(all 1 one_pos).1, fun i => le_of_forall_pos_le_add fun ε hε => ?_⟩
  have E := Real.exp_pos Λ
  refine ((all (ε / (2 * Real.exp Λ)) (by positivity)).2 i).trans_eq ?_
  field_simp

/-- The derivatives of a kept raw function of the solved core over a read sheet. Source: `04-calculus.tex:59–71,95–127,494–537`. -/
theorem kept_growth {c : ℝ} (c0 : 0 < c) (sign : Bool) {x : PacketLabel m} (kept : Kept₀ clean x) (N : ℕ) :
    ∃ N', ∀ (g : LiftedFunction G.Lift (n + k)),
      g = (G.atDepth sign x.1).pullback G.erase (labelRaw symbols A clean hA sign x) →
      ∀ (D : Set ℂ) (input : ℂ → ComplexSpace (n + k)) (V : LiftedEvaluation g D input) (z : ℂ), z ∈ D → ∀ (C size mass Λ : ℝ),
        SheetRead symbols A clean {.raw .main 0} N' c C size mass sign x.1 V.lift (input z) → (N' : ℝ) ≤ Λ →
        C ≤ Real.exp (Λ / (N' + 1)) → size ≤ Real.exp (Λ / (N' + 1)) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → ‖V.jet w z‖ ≤ Real.exp Λ := by
  have label : (0 : FlagExponent m) ∈ readLabels symbols A clean sign .main x.1.val := by
    refine ⟨zero_reached _ _ _, ?_⟩
    cases clean with
    | false => trivial
    | true => exact (nonnegExponents m).zero_mem
  have zero : prefixOf x.1 (0 : FlagExponent m) = x.2 := by
    rw [prefixOf_zero]
    rcases kept with rfl | ⟨_, j, rfl⟩
    · exact funext fun l => l.elim0
    · rfl
  obtain ⟨N', bounds⟩ := kept_sheet_bounds symbols A clean (c := c) (sign := sign) (p := x.1) (a := .main) trivial label N
  refine ⟨N', fun g same D input V z hz C size mass Λ read far hC hs w hw => ?_⟩
  subst same
  obtain ⟨s, exact, good⟩ := read.served (mass' := max mass 1) far hC hs (zero_lt_one.trans_le (le_max_right _ _)) (le_max_left _ _)
  obtain ⟨W, r, _, zW, tag, evaluate⟩ := V.locally_represented z hz
  obtain ⟨dom, jets⟩ := evaluate z ⟨zW, hz⟩
  have regular : zeroJacobian symbols A sign x.1 (.full (G.erase V.lift))
      ((G.atDepth sign x.1).graphInput s.representative (input z)) ≠ 0 := fun e => by
    have := exact.regular
    change c ≤ ‖zeroJacobian symbols A sign x.1 (.full (G.erase V.lift)) ((G.atDepth sign x.1).graphInput s.representative (input z))‖ at this
    rw [e, norm_zero] at this
    exact absurd this (not_le.mpr c0)
  have germ := solvedRaw_germ symbols A clean hA (⟨r, dom, tag⟩ : RepresentativeAt _ V.lift (input z)) s regular
  rw [jets w, (jet_congr germ w).eq_of_nhds, seriesValue_kept symbols A clean sign kept, ← zero]
  exact bounds _ exact good w hw

#print axioms SheetRead.covered
#print axioms read_growth
#print axioms kept_growth

end Hilbert16.CleanRoom.Series
