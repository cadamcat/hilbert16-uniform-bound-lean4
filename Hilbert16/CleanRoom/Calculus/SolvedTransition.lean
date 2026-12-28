import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FormulaGerms
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.PulledCore
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.CleanRoom.Calculus.ScheduledRestrictedDemand
import Hilbert16.CleanRoom.Calculus.ScheduledRestrictedNode
import Hilbert16.CleanRoom.Calculus.ScheduledTransitionInventory
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SeriesLabels
import Hilbert16.CleanRoom.Calculus.SolvedNode
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
/-! # The transitions of the solved core on a served family

The truncations of the solved core are fixed by its tree. For every transition, every budget and every number of
derivatives there are finitely many demands on the old raw functions such that a family of tests has the uniform
differentiated transition as soon as over each of its admitted fringe points there are two adjacent sheets of the graph,
at the determinations of the evaluation, which meet the demands. The same holds for the transitions of the backgrounds
and of the raw functions of their trees.
Source: `04-calculus.tex:46–77,95–109,141–158,280–306,1005–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
open Hilbert16.RetestCompatibility.DerivativePassive
open Hilbert16.CleanRoom.JointGrowth (SameGermAt SameGerms)
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

/-! ### Determinations of the next depth -/

section Lifts

variable {Tag : Type} {F : FlagSignature m k} {K : PacketCore Tag F n b} {W : PacketRequest m n k b}
  {T : PacketTest F n b W} (E : PacketEvaluation K T)

/-- The determination of the next depth: the one of the next band, or the terminal one. -/
def nextLift (sign : Bool) (j : Fin m) : Tag :=
  if h : j.val + 1 < m then E.lift sign ⟨j.val + 1, h⟩ else E.terminalLift sign

theorem raw_nextLift (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ) :
    (E.raw sign (PacketLabel.child j α a)).lift = nextLift E sign j := by
  unfold nextLift
  split_ifs with h
  · exact E.raw_lift sign ⟨j.val + 1, h⟩ _
  · have key : ∀ x : PacketLabel m, x.1.val = m → (E.raw sign x).lift = E.terminalLift sign := by
      rintro ⟨p, β⟩ e
      obtain rfl : p = Fin.last m := Fin.ext e
      exact E.raw_terminal_lift sign β
    exact key _ (le_antisymm (Nat.succ_le_of_lt j.isLt) (not_lt.mp h))

theorem backgroundRaw_nextLift (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ) :
    (E.backgroundRaw l sign (PacketLabel.child j α a)).lift = nextLift E sign j := by
  unfold nextLift
  split_ifs with h
  · exact E.backgroundRaw_lift l sign ⟨j.val + 1, h⟩ _
  · have key : ∀ x : PacketLabel m, x.1.val = m → (E.backgroundRaw l sign x).lift = E.terminalLift sign := by
      rintro ⟨p, β⟩ e
      obtain rfl : p = Fin.last m := Fin.ext e
      exact E.backgroundRaw_terminal_lift l sign β
    exact key _ (le_antisymm (Nat.succ_le_of_lt j.isLt) (not_lt.mp h))

/-- The rate of the evaluation is the exponential of any representative of its logarithm. -/
theorem logarithm_scale (sign : Bool) (j : Fin m) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain)
    (r : RepresentativeAt (K.logarithm sign j j) (E.logarithm sign j j).lift (T.input z)) :
    Complex.exp r.value = (T.geometry.determination sign j).scale j z := by
  refine congrArg Complex.exp ?_
  rw [← E.logarithm_identity sign j j z hz]
  obtain ⟨V, s, _, zV, tag, read⟩ := (E.logarithm sign j j).locally_represented z hz
  obtain ⟨dom, jet⟩ := read z ⟨zV, hz⟩
  rw [jet []]
  exact (K.logarithm sign j j).overlap r.representative s (r.same_lift.trans tag.symm) ⟨r.contains, dom⟩

end Lifts

theorem cast_germ {L : Type} {d : ℕ} {g g' : LiftedFunction L d} (e : g = g') {t : L} {x : ComplexSpace d}
    {f : ComplexSpace d → ℂ} (h : ∀ r : RepresentativeAt g' t x, g'.value r.representative =ᶠ[𝓝 x] f)
    (r : RepresentativeAt g t x) : g.value r.representative =ᶠ[𝓝 x] f := by
  subst e
  exact h r

/-! ### One point -/

variable (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean : Bool)
  (hA : clean = true → A.tree.array.IsPositive) {sign : Bool} {j : Fin m}

/-- Over a point there are two adjacent sheets of the graph at given determinations, which solve the equations and meet
finitely many demands. Source: `04-calculus.tex:46–77,943–1004`. -/
def ServedPoint (gain c : ℝ) (D : Finset (Demand m n k q)) (sign : Bool) (j : Fin m) (lift next : G.Lift)
    (y : ComplexSpace (n + k)) : Prop :=
  ∃ g : GraphNode G sign j, g.point = y ∧ g.lift = lift ∧ g.nextLift = next ∧ g.Solves symbols A ∧
    ∀ d ∈ D, (g.toNode symbols A).Meets clean gain c d

/-- At a point the functions of a core in a band and in the next one have the germs of two other determinations: in the band those of
the first one, in the next band those of the second one. At the last band the second determination is the next one itself.
Source: `04-calculus.tex:95–109,223–241,998–1004`. -/
def GermsServed (K : PacketCore G.Lift F n b) (sign : Bool) (j : Fin m) (lift next L L' : G.Lift) (y : ComplexSpace (n + k)) : Prop :=
  SameGerms K sign j lift L y ∧ (∀ h : j.val + 1 < m, SameGerms K sign ⟨j.val + 1, h⟩ next L' y) ∧ (m ≤ j.val + 1 → next = L')

theorem GermsServed.refl (K : PacketCore G.Lift F n b) (sign : Bool) (j : Fin m) (lift next : G.Lift) (y : ComplexSpace (n + k)) :
    GermsServed K sign j lift next lift next y :=
  ⟨⟨fun _ _ r => ⟨r, EventuallyEq.rfl⟩, fun _ _ _ r => ⟨r, EventuallyEq.rfl⟩, fun _ r => ⟨r, EventuallyEq.rfl⟩,
    fun _ r => ⟨r, EventuallyEq.rfl⟩⟩, fun _ => ⟨fun _ _ r => ⟨r, EventuallyEq.rfl⟩, fun _ _ _ r => ⟨r, EventuallyEq.rfl⟩,
    fun _ r => ⟨r, EventuallyEq.rfl⟩, fun _ r => ⟨r, EventuallyEq.rfl⟩⟩, fun _ => rfl⟩

/-- The children of a transition have the germs of the second determination. -/
theorem GermsServed.child {K : PacketCore G.Lift F n b} {sign : Bool} {j : Fin m} {lift next L L' : G.Lift} {y : ComplexSpace (n + k)}
    (h : GermsServed K sign j lift next L L' y) (α : Space j.val) (a : ℝ) :
    SameGermAt (K.raw sign (PacketLabel.child j α a)) next L' y ∧
      ∀ l, SameGermAt ((K.backgroundAtlas l).raw sign (PacketLabel.child j α a)) next L' y := by
  by_cases lt : j.val + 1 < m
  · exact ⟨(h.2.1 lt).raw _ rfl, fun l => (h.2.1 lt).backgroundRaw l _ rfl⟩
  · rw [h.2.2 (by omega)]
    exact ⟨fun r => ⟨r, EventuallyEq.rfl⟩, fun _ r => ⟨r, EventuallyEq.rfl⟩⟩

section Point

variable {K : PacketCore G.Lift F n b} {W : PacketRequest m n k b} {T : PacketTest F n b W} {E : PacketEvaluation K T}

/-- The parent and the children of a transition of the solved core, as pulled functions. The children at the terminal depth
are cut to their coefficient domains. -/
structure SolvedAtoms (K : PacketCore G.Lift F n b) (sign : Bool) (j : Fin m) (α : Space j.val) (p : PacketAtom K)
    (child : ℝ → PacketAtom K) : Prop where
  parent : p.function = (G.atDepth sign j.castSucc).pullback G.erase (labelRaw symbols A clean hA sign ⟨j.castSucc, α⟩)
  child : ∀ a, ∃ (U : Set (ComplexSpace (n + k))) (hU : IsOpen U), (child a).function =
    liftedCut ((G.atDepth sign j.succ).pullback G.erase (labelRaw symbols A clean hA sign (PacketLabel.child j α a))) U hU
  logarithm : K.logarithm sign j j = (G.atDepth sign j.castSucc).pullback G.erase (S.context.logarithm sign j j)

variable (G sign j) in
/-- Some demands pay the remainder of a transition with given terms at a budget, with a number of derivatives, at every served point,
for every evaluation of the solved core whose functions have there the germs of the served determinations. -/
def RemainderPays (gain c : ℝ) (α : Space j.castSucc.val) (M : ℝ) (terms : Finset ℝ) (D : Finset (Demand m n k q)) (N : ℕ) : Prop :=
  ∀ (K : PacketCore G.Lift F n b) (p : PacketAtom K) (child : ℝ → PacketAtom K),
      SolvedAtoms symbols A clean hA K sign j α p child → ∀ (W : PacketRequest m n k b) (T : PacketTest F n b W)
        (E : PacketEvaluation K T) (Ω : Set ℂ)
        (V : FormulaEvaluation E (remainderFormula p (.logarithm sign j j) child terms) Ω),
        (p.evaluation E).lift = E.lift sign j → (∀ a ∈ terms, ((child a).evaluation E).lift = nextLift E sign j) →
        ∀ z ∈ Ω, z ∈ (T.geometry.room sign j).domain →
          ∀ L L' : G.Lift, SameGermAt p.function (E.lift sign j) L (T.input z) →
          SameGermAt (K.logarithm sign j j) (E.lift sign j) L (T.input z) →
          (∀ a ∈ terms, SameGermAt (child a).function (nextLift E sign j) L' (T.input z)) →
          ServedPoint symbols A clean gain c D sign j L L' (T.input z) →
          ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
            ‖V.jet w z‖ ≤ Real.exp (-M * ((T.geometry.determination sign j).scale j z).re)

variable {symbols A clean hA}

/-- The finitely many old items of one transition with given terms, fixed before the budget, and then for every budget below the cutoff
and every number of derivatives finitely many demands at them: they pay the transition at every served point, for every evaluation of
the solved core whose functions have there the germs of the served determinations.
Source: `04-calculus.tex:46–77,101–109,291–306,1060–1105`. -/
theorem remainder_demands_below {gain c : ℝ} (gain0 : 0 < gain) (c0 : 0 < c)
    (low : ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g) (α : Space j.castSucc.val) {cutoff : ℝ} {terms : Finset ℝ}
    (complete : ∀ a < cutoff, seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 ≠ 0 → a ∈ terms) :
    ∃ t : Finset (OldItem m q),
      (∀ o ∈ t, (nodeSelection symbols A clean sign j α).keep o.exponent) ∧
      ∀ M : ℝ, M < cutoff → ∀ N : ℕ, ∃ D : Finset (Demand m n k q), (∀ d ∈ D, d.Within t) ∧
      RemainderPays G symbols A clean hA sign j gain c α M terms D N := by
  classical
  obtain ⟨t, selected, stage⟩ := restricted_transition_demands clean gain0 c0 low α complete
  refine ⟨t, selected, fun M deeper N => ?_⟩
  obtain ⟨D, within, hD⟩ := stage M deeper N
  refine ⟨insert .regular D, fun d hd => ?_, fun K p child atoms W T E Ω V parentLift childLift z hz room L L' sameP sameL sameC served w hw => ?_⟩
  · rcases Finset.mem_insert.mp hd with rfl | hd
    · exact fun x hx => absurd hx (by simp [Demand.item])
    · exact within d hd
  obtain ⟨g, at', lift, next, solves, meets⟩ := served
  have regular := meets .regular (Finset.mem_insert_self _ _)
  have bound := (hD (g.toNode symbols A) solves.exact (fun d hd => meets d (Finset.mem_insert_of_mem hd)) w hw).2
  have nz {x : ℂ} (h : c ≤ ‖x‖) : x ≠ 0 := fun e => by
    rw [e, norm_zero] at h
    exact absurd h (not_le.mpr c0)
  have innerRegular := nz regular.1
  have outerRegular := nz (regular.2 0 ⟨le_rfl, zero_le_one⟩)
  rw [GraphNode.toNode_inner] at innerRegular
  have start : (g.toNode symbols A).between 0 (g.toNode symbols A).point = (G.atDepth sign j.succ).graphInput g.outer.representative g.point := by
    change (g.toNode symbols A).outer _ + (0 : ℝ) • _ = _
    rw [zero_smul, add_zero]
    rfl
  rw [start] at outerRegular
  -- the germs of the atoms
  have logGerm : ∀ r : RepresentativeAt (K.logarithm sign j j) g.lift g.point, (K.logarithm sign j j).value r.representative
      =ᶠ[𝓝 g.point] fun y => (S.context.logarithm sign j j).value g.log.representative
        ((G.atDepth sign j.castSucc).graphInput g.inner.representative y) :=
    cast_germ atoms.logarithm fun r => pulled_germ r g.inner fun r₀ tag dom => by
      filter_upwards [(((S.context.logarithm sign j j).domain_open r₀).inter
        ((S.context.logarithm sign j j).domain_open g.log.representative)).mem_nhds ⟨dom, g.log.contains⟩] with y hy
      exact (S.context.logarithm sign j j).overlap r₀ g.log.representative (tag.trans g.log.same_lift.symm) hy
  have parentGerm : ∀ r : RepresentativeAt p.function g.lift g.point, p.function.value r.representative =ᶠ[𝓝 g.point] fun y =>
      seriesValue symbols A clean sign j.castSucc α (.full (G.erase g.lift))
        ((G.atDepth sign j.castSucc).graphInput g.inner.representative y) :=
    cast_germ atoms.parent fun r => solvedRaw_germ symbols A clean hA (x := ⟨j.castSucc, α⟩) r g.inner innerRegular
  have childGerm (a : ℝ) : ∀ r : RepresentativeAt (child a).function g.nextLift g.point,
      (child a).function.value r.representative =ᶠ[𝓝 g.point] fun y =>
        seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 (.full (G.erase g.nextLift))
          ((G.atDepth sign j.succ).graphInput g.outer.representative y) := by
    obtain ⟨U, hU, same⟩ := atoms.child a
    exact cast_germ same fun r => solvedRaw_germ symbols A clean hA (x := PacketLabel.child j α a)
      ⟨r.representative, r.contains.1, r.same_lift⟩ g.outer outerRegular
  -- the scale
  have scale : (g.toNode symbols A).scale = ((T.geometry.determination sign j).scale j z).re := by
    obtain ⟨r⟩ := lifted_representative (E.logarithm sign j j) room
    rw [← logarithm_scale E sign j room r]
    obtain ⟨r', near⟩ := sameL ⟨r.representative, r.contains, r.same_lift.trans (E.logarithm_lift sign j j)⟩
    have value := (logGerm ⟨r'.representative, by rw [at']; exact r'.contains, r'.same_lift.trans lift.symm⟩).eq_of_nhds
    refine congrArg (fun x => (Complex.exp x).re) (Eq.symm ?_)
    exact near.eq_of_nhds.trans ((congrArg ((K.logarithm sign j j).value r'.representative) at'.symm).trans value)
  rw [remainder_jet V hz (fp := fun y => seriesValue symbols A clean sign j.castSucc α (.full (G.erase g.lift))
        ((G.atDepth sign j.castSucc).graphInput g.inner.representative y))
      (fL := fun y => (S.context.logarithm sign j j).value g.log.representative
        ((G.atDepth sign j.castSucc).graphInput g.inner.representative y))
      (fc := fun a y => seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 (.full (G.erase g.nextLift))
        ((G.atDepth sign j.succ).graphInput g.outer.representative y))
      (fun r => by
        obtain ⟨r', near⟩ := sameP ⟨r.representative, r.contains, r.same_lift.trans parentLift⟩
        refine near.trans ?_
        clear near
        revert r'
        rw [← lift, ← at']
        exact parentGerm)
      (fun r => by
        obtain ⟨r', near⟩ := sameL ⟨r.representative, r.contains, r.same_lift.trans (E.logarithm_lift sign j j)⟩
        refine near.trans ?_
        clear near
        revert r'
        rw [← lift, ← at']
        exact logGerm)
      (fun a ha r => by
        obtain ⟨r', near⟩ := sameC a ha ⟨r.representative, r.contains, r.same_lift.trans (childLift a ha)⟩
        refine near.trans ?_
        clear near
        revert r'
        rw [← next, ← at']
        exact childGerm a), ← scale, ← at']
  rw [GraphNode.toNode_inner] at bound
  exact bound

/-- The finitely many old items of one transition, and then for every number of derivatives finitely many demands at them: they
pay the transition at every served point, for every evaluation of the solved core whose functions have there the germs of the served
determinations. Source: `04-calculus.tex:46–77,101–109,291–306,1060–1105`. -/
theorem remainder_demands {gain c : ℝ} (gain0 : 0 < gain) (c0 : 0 < c)
    (low : ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g) (α : Space j.castSucc.val) {M cutoff : ℝ}
    (deeper : M < cutoff) {terms : Finset ℝ}
    (complete : ∀ a < cutoff, seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 ≠ 0 → a ∈ terms) :
    ∃ t : Finset (OldItem m q), ∀ N : ℕ, ∃ D : Finset (Demand m n k q), (∀ d ∈ D, d.Within t) ∧ ∀ (K : PacketCore G.Lift F n b) (p : PacketAtom K) (child : ℝ → PacketAtom K),
      SolvedAtoms symbols A clean hA K sign j α p child → ∀ (W : PacketRequest m n k b) (T : PacketTest F n b W)
        (E : PacketEvaluation K T) (Ω : Set ℂ)
        (V : FormulaEvaluation E (remainderFormula p (.logarithm sign j j) child terms) Ω),
        (p.evaluation E).lift = E.lift sign j → (∀ a ∈ terms, ((child a).evaluation E).lift = nextLift E sign j) →
        ∀ z ∈ Ω, z ∈ (T.geometry.room sign j).domain →
          ∀ L L' : G.Lift, SameGermAt p.function (E.lift sign j) L (T.input z) →
          SameGermAt (K.logarithm sign j j) (E.lift sign j) L (T.input z) →
          (∀ a ∈ terms, SameGermAt (child a).function (nextLift E sign j) L' (T.input z)) →
          ServedPoint symbols A clean gain c D sign j L L' (T.input z) →
          ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
            ‖V.jet w z‖ ≤ Real.exp (-M * ((T.geometry.determination sign j).scale j z).re) := by
  obtain ⟨t, _, h⟩ := remainder_demands_below (hA := hA) gain0 c0 low α complete
  exact ⟨t, h M deeper⟩

/-- The old items of the transitions with one parent at all budgets of one integer ceiling, among finitely many possible terms: for
every budget up to the ceiling, terms among the given ones which are complete below a cutoff beyond the ceiling, and every number of
derivatives, finitely many demands at them pay the transition. Source: `04-calculus.tex:46–77,101–109,291–306,1060–1105`. -/
theorem remainder_demands_ceil {gain c : ℝ} (gain0 : 0 < gain) (c0 : 0 < c)
    (low : ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g) (α : Space j.castSucc.val) (pool : ℕ → Finset ℝ) :
    ∃ t : ℕ → Finset (OldItem m q),
      (∀ top, ∀ o ∈ t top, (nodeSelection symbols A clean sign j α).keep o.exponent) ∧
      ∀ (top : ℕ) {M cutoff : ℝ}, M ≤ top → (top : ℝ) < cutoff → ∀ {terms : Finset ℝ}, terms ⊆ pool top →
      (∀ a < cutoff, seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 ≠ 0 → a ∈ terms) →
      ∀ N : ℕ, ∃ D : Finset (Demand m n k q), (∀ d ∈ D, d.Within (t top)) ∧
        RemainderPays G symbols A clean hA sign j gain c α M terms D N := by
  classical
  choose t₀ sel h₀ using fun (τ : Finset ℝ) (x : ℝ)
    (h : ∀ a < x, seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 ≠ 0 → a ∈ τ) =>
    remainder_demands_below (hA := hA) gain0 c0 low α h
  refine ⟨fun top => (pool top).powerset.biUnion fun τ =>
    if h : ∃ x, (top : ℝ) < x ∧ ∀ a < x, seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 ≠ 0 → a ∈ τ then
      t₀ τ h.choose h.choose_spec.2 else ∅, ?_, ?_⟩
  · intro top o ho
    obtain ⟨τ, _, mem⟩ := Finset.mem_biUnion.mp ho
    split_ifs at mem with h
    · exact sel τ h.choose h.choose_spec.2 o mem
    · exact (Finset.notMem_empty _ mem).elim
  intro top M cutoff hM hk terms sub complete N
  have h : ∃ x, (top : ℝ) < x ∧ ∀ a < x, seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 ≠ 0 → a ∈ terms :=
    ⟨cutoff, hk, complete⟩
  obtain ⟨D, within, pays⟩ := h₀ terms h.choose h.choose_spec.2 M (hM.trans_lt h.choose_spec.1) N
  refine ⟨D, fun d hd => (within d hd).mono fun x hx => ?_, pays⟩
  exact Finset.mem_biUnion.mpr ⟨terms, Finset.mem_powerset.mpr sub, by rw [dif_pos h]; exact hx⟩

end Point

#print axioms remainder_demands_below
#print axioms remainder_demands
#print axioms remainder_demands_ceil

end Hilbert16.CleanRoom.Series
