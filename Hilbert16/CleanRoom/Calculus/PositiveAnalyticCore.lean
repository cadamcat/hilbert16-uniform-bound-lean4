import Hilbert16.AnalyticOperations.LiftedComposition
import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedRawTaylorRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.HolomorphicRealUniqueness
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ZeroCompletedTree
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoefficientWords
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Cast
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.CastValue
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorSources
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedTerminalCoefficients
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.FormalArray
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.FormalTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.TerminalRawCoefficient
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.TerminalSources
import Hilbert16.CleanRoom.Calculus.DerivativeMember
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.IndependentDerivatives.DerivItemLists
import Hilbert16.IndependentDerivatives.Pending.BaseItemBudget
import Hilbert16.IndependentDerivatives.Pending.BaseItemNhds
import Hilbert16.IndependentDerivatives.Pending.DerivItemListsFacts
import Hilbert16.IndependentDerivatives.Pending.DerivItemListsOpen
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.Support
/-! # A regular analytic operation on positive members: the output packet

A holomorphic `G` on an open set `U` around the limiting tuple of finitely many members of a common frame `C` gives a
packet on an admitted room of the frame (`PositiveAnalytic.core`). Its tree retains the exact formal Taylor array of
the substitution and every finite raw Taylor child of the members. Its raw function at a prefix is the finite colored
Taylor coefficient of `G` at the zero-prefix tuple of the members, applied to their raws at the strict-positive
increments of that prefix; at a zero prefix it is `G` of the zero-prefix tuple. Its central function is `G` of the
central functions of the members. Its terminal coefficients are the analytic substitution coefficients on ordinary
rooms where the finite terminal formula of the members holds. Its cutoff rules are those of the frame and of every
member. Its item lists are those of the frame, with the domains which its items read on the frame and on every member
at the members' prefixes (`PositiveAnalytic.readLists`), in the form of the lists of a source plan. The real room is an
open product inside the rooms of the frame and the members on which the real tuple of the members lies in `U`
(`PositiveAnalytic.Room`); its existence along the regime is not asked here.

The output satisfies the specification `Calculation.analyticStep` of the analytic node over any context to which the
members restrict (`PositiveAnalytic.core_analyticStep`).
Source: `04-calculus.tex:185–241,245–285,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.AnalyticOperations
open scoped Topology BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-! ### The empty Taylor word at a zero prefix -/

private theorem sum_nonneg_of_pos {d : ℕ} :
    ∀ l : List (Retest.FlagExponent d), (∀ a ∈ l, 0 < a) → 0 ≤ l.sum
  | [], _ => by simp
  | a :: t, h => by
    rw [List.sum_cons]
    exact add_nonneg (le_of_lt (h a List.mem_cons_self))
      (sum_nonneg_of_pos t fun c hc => h c (List.mem_cons_of_mem a hc))

private theorem eq_nil_of_sum_eq_zero {d : ℕ} :
    ∀ l : List (Retest.FlagExponent d), (∀ a ∈ l, 0 < a) → l.sum = 0 → l = []
  | [], _, _ => rfl
  | a :: t, h, hs => by
    rw [List.sum_cons] at hs
    exact absurd hs (ne_of_gt (add_pos_of_pos_of_nonneg (h a List.mem_cons_self)
      (sum_nonneg_of_pos t fun c hc => h c (List.mem_cons_of_mem a hc))))

/-- At a prefix of zero exponent the only completed Taylor word is the empty word, since its letters are strictly
positive. Source: `04-calculus.tex:245–285`. -/
theorem completedPrefixCoefficientWords_zero (A : PacketTuple C s) (sign : Bool) (d : Fin (m + 1))
    (μ : Space d.val) (hμ : exponentOfCoordinates d.val μ = 0) :
    completedPrefixCoefficientWords A sign d μ = {[]} := by
  classical
  ext word
  rw [Finset.mem_singleton, mem_completedPrefixCoefficientWords]
  constructor
  · rintro ⟨letters, sum⟩
    exact eq_nil_of_sum_eq_zero word (fun a ha => (letters a ha).1) (sum.trans hμ)
  · rintro rfl
    exact ⟨fun _ h => (List.not_mem_nil h).elim, by rw [hμ]; rfl⟩

/-- The empty word with its empty coloring. -/
def emptyIndex (A : PacketTuple C s) (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val)
    (hμ : exponentOfCoordinates d.val μ = 0) : CompletedPrefixTaylorIndex A sign d μ := by
  classical
  refine ⟨⟨[], ?_⟩, ⟨Fin.elim0, ?_⟩⟩
  · rw [completedPrefixCoefficientWords_zero A sign d μ hμ]
    exact Finset.mem_singleton_self _
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q => q.elim0⟩

/-- Every completed Taylor index at a zero prefix is the empty one. -/
theorem eq_emptyIndex {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (hμ : exponentOfCoordinates d.val μ = 0) (p : CompletedPrefixTaylorIndex A sign d μ) :
    p = emptyIndex A sign d μ hμ := by
  classical
  obtain ⟨⟨w, hw⟩, ⟨c, hc⟩⟩ := p
  have hnil : w = [] := by
    rw [completedPrefixCoefficientWords_zero A sign d μ hμ] at hw
    exact Finset.mem_singleton.mp hw
  subst hnil
  have hc0 : c = Fin.elim0 := funext fun q => q.elim0
  subst hc0
  rfl

/-- A completed Taylor index at a zero prefix has no letters. -/
theorem length_eq_zero {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (hμ : exponentOfCoordinates d.val μ = 0) (p : CompletedPrefixTaylorIndex A sign d μ) :
    p.1.val.length = 0 := by
  rw [eq_emptyIndex hμ p]
  rfl

/-- At a zero prefix the completed raw Taylor coefficient is the operation at the zero-prefix tuple.
Source: `04-calculus.tex:245–285,636–647`. -/
theorem value_of_zero {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (hμ : exponentOfCoordinates d.val μ = 0) (R : CompletedRawTaylorRepresentative A sign d μ)
    (f : ComplexSpace s → ℂ) (x : ComplexSpace (n + k)) : R.value f x = f (R.base.tuple x) := by
  classical
  unfold CompletedRawTaylorRepresentative.value
  rw [Fintype.sum_eq_single (emptyIndex A sign d μ hμ) (fun p hp => (hp (eq_emptyIndex hμ p)).elim)]
  change (1 / ((([] : List (Retest.FlagExponent d.val)).length).factorial : ℂ)) *
      analyticCoordinateJet (List.ofFn (Fin.elim0 : Fin 0 → Fin s)) f (R.base.tuple x) *
      ∏ q : Fin 0, _ = _
  simp only [List.length_nil, List.ofFn_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rfl

/-- A sum over the completed Taylor index is the double sum over its words and colorings. -/
theorem sum_completedIndex {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (g : (w : List (Retest.FlagExponent d.val)) → (Fin w.length → Fin s) → ℂ) :
    ∑ p : CompletedPrefixTaylorIndex A sign d μ, g p.1.val p.2.val =
      ∑ w ∈ completedPrefixCoefficientWords A sign d μ, ∑ c ∈ completedPrefixColorings A sign d w, g w c := by
  rw [Fintype.sum_sigma (fun p : CompletedPrefixTaylorIndex A sign d μ => g p.1.val p.2.val),
    ← Finset.sum_coe_sort (completedPrefixCoefficientWords A sign d μ)]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_coe_sort _ (g w.val)

/-! ### The atlas -/

/-- The raw function of the output at a prefix: the completed finite raw Taylor coefficient of the members.
Source: `04-calculus.tex:245–285,623–652`. -/
abbrev raw (H : RegularOperation A B) (sign : Bool) (α : PacketLabel m) : LiftedFunction Tag (n + k) :=
  Hilbert16.AnalyticOperations.OrdinaryData.completedRawTaylorSource H sign α.1 α.2

/-- The central function of the output: the operation of the central functions of the members, on the rooms where
their tuple lies in its domain. Source: `04-calculus.tex:95–109,223–241,623–652`. -/
def central (H : RegularOperation A B) : LiftedFunction Tag (n + k) :=
  analyticLifted (fun i => (A.core i).central) H.domain H.value H.analytic

/-- Each member's zero coefficient at either sign and its positive zero estimate agree on a complex neighbourhood of
the ordinary point. -/
theorem zero_eventuallyEq (sign : Bool) (i : Fin s) :
    (B i).zero.value =ᶠ[𝓝 (fun j => (b j : ℂ))] ((A.core i).coefficient sign 0).value := by
  apply holomorphic_eventuallyEq_of_real b _ _ ((B i).zero.analytic _ (B i).zero.contains_germ)
    (((A.core i).coefficient sign 0).analytic _ ((A.core i).coefficient sign 0).contains_germ)
  apply Germ.coe_eq.mp
  refine (B i).zero.coefficient_germ.trans (Eq.trans ?_ ((A.core i).coefficient sign 0).coefficient_germ.symm)
  rw [exponentOfCoordinates_zero]
  cases sign
  · exact congrArg (fun c : ComplexOrdinaryGerm b => (c : Germ (𝓝 b) ℂ)) (B i).zero_germs
  · rfl

/-- The real germs of the members' zero coefficients and of their positive zero estimates agree. -/
theorem zero_real_eventuallyEq (i : Fin s) :
    ∀ᶠ t in 𝓝 b, (B i).zero.value (fun j => (t j : ℂ)) =
      ((A.core i).coefficient true 0).value (fun j => (t j : ℂ)) := by
  apply Germ.coe_eq.mp
  refine (B i).zero.coefficient_germ.trans (Eq.trans ?_ ((A.core i).coefficient true 0).coefficient_germ.symm)
  rw [exponentOfCoordinates_zero]

/-- The conditions which a terminal coefficient domain of the output must meet near the ordinary point: the
normalized substitution coefficient and its completed finite formula, the members' zero coefficients and the
members' coefficients at every letter of the finite terminal fiber. -/
def TerminalRoom (H : RegularOperation A B) (sign : Bool) (ν : Space m) (w : ComplexSpace n) : Prop :=
  w ∈ (Hilbert16.AnalyticOperations.OrdinaryData.analyticTerminalCoefficient H sign ν).domain ∧
  (Hilbert16.AnalyticOperations.OrdinaryData.analyticTerminalCoefficient H sign ν).value w = Hilbert16.AnalyticOperations.OrdinaryData.completedTerminalCoefficientValue H sign ν w ∧
  (∀ i, w ∈ ((A.core i).coefficient sign 0).domain ∧
    (B i).zero.value w = ((A.core i).coefficient sign 0).value w) ∧
  ∀ (p : CompletedPrefixTaylorIndex A sign (Fin.last m) ν) (q : Fin p.1.val.length),
    w ∈ ((A.core (p.2.val q)).coefficient sign (exponentCoordinates m (p.1.val.get q))).domain

theorem terminalRoom_eventually (H : RegularOperation A B) (sign : Bool) (ν : Space m) :
    ∀ᶠ w in 𝓝 (fun j => (b j : ℂ)), TerminalRoom H sign ν w := by
  classical
  have domain : ∀ᶠ w in 𝓝 (fun j => (b j : ℂ)), w ∈ (Hilbert16.AnalyticOperations.OrdinaryData.analyticTerminalCoefficient H sign ν).domain :=
    (Hilbert16.AnalyticOperations.OrdinaryData.analyticTerminalCoefficient H sign ν).domain_open.mem_nhds (Hilbert16.AnalyticOperations.OrdinaryData.analyticTerminalCoefficient H sign ν).contains_germ
  have zeros : ∀ᶠ w in 𝓝 (fun j => (b j : ℂ)), ∀ i, w ∈ ((A.core i).coefficient sign 0).domain ∧
      (B i).zero.value w = ((A.core i).coefficient sign 0).value w := by
    refine eventually_all.mpr fun i => ?_
    have h : ∀ᶠ w in 𝓝 (fun j => (b j : ℂ)), w ∈ ((A.core i).coefficient sign 0).domain :=
      ((A.core i).coefficient sign 0).domain_open.mem_nhds ((A.core i).coefficient sign 0).contains_germ
    exact h.and (zero_eventuallyEq sign i)
  have letters : ∀ᶠ w in 𝓝 (fun j => (b j : ℂ)),
      ∀ (p : CompletedPrefixTaylorIndex A sign (Fin.last m) ν) (q : Fin p.1.val.length),
        w ∈ ((A.core (p.2.val q)).coefficient sign (exponentCoordinates m (p.1.val.get q))).domain :=
    eventually_all.mpr fun p => eventually_all.mpr fun q =>
      ((A.core (p.2.val q)).coefficient sign (exponentCoordinates m (p.1.val.get q))).domain_open.mem_nhds
        ((A.core (p.2.val q)).coefficient sign (exponentCoordinates m (p.1.val.get q))).contains_germ
  exact domain.and ((Hilbert16.AnalyticOperations.OrdinaryData.analyticTerminalCoefficient_eventuallyEq_completed H sign ν).and (zeros.and letters))

/-- An open ordinary room of the terminal coefficient. -/
def terminalDomain (H : RegularOperation A B) (sign : Bool) (ν : Space m) : Set (ComplexSpace n) :=
  (_root_.mem_nhds_iff.mp (terminalRoom_eventually H sign ν)).choose

theorem terminalDomain_spec (H : RegularOperation A B) (sign : Bool) (ν : Space m) :
    terminalDomain H sign ν ⊆ {w | TerminalRoom H sign ν w} ∧ IsOpen (terminalDomain H sign ν) ∧
      (fun j => (b j : ℂ)) ∈ terminalDomain H sign ν :=
  (_root_.mem_nhds_iff.mp (terminalRoom_eventually H sign ν)).choose_spec

/-- The terminal coefficient of the output: the normalized analytic substitution coefficient on its terminal room.
Source: `04-calculus.tex:245–285,636–647`. -/
def coefficient (H : RegularOperation A B) (sign : Bool) (ν : Space m) :
    OrdinaryCoefficient n b ((Hilbert16.AnalyticOperations.OrdinaryData.analyticFormalArray H sign).coeff (exponentOfCoordinates m ν)) :=
  { Hilbert16.AnalyticOperations.OrdinaryData.analyticTerminalCoefficient H sign ν with
    domain := terminalDomain H sign ν
    domain_open := (terminalDomain_spec H sign ν).2.1
    contains_germ := (terminalDomain_spec H sign ν).2.2
    analytic := (Hilbert16.AnalyticOperations.OrdinaryData.analyticTerminalCoefficient H sign ν).analytic.mono
      fun _ hw => ((terminalDomain_spec H sign ν).1 hw).1 }

/-- On a terminal room the raw terminal Taylor coefficient of the members is the terminal coefficient.
Source: `04-calculus.tex:245–285,636–647`. -/
theorem terminal_value (H : RegularOperation A B) (sign : Bool) (ν : Space m)
    (R : CompletedRawTaylorRepresentative A sign (Fin.last m) ν) (x : ComplexSpace (n + k))
    (hx : x ∈ R.domain H.domain)
    (hord : (fun j => x (Fin.castAdd k j)) ∈ (coefficient H sign ν).domain) :
    R.value H.value x = (coefficient H sign ν).value (fun j => x (Fin.castAdd k j)) := by
  classical
  obtain ⟨_, formula, zeros, letters⟩ := (terminalDomain_spec H sign ν).1 hord
  have hr := (R.mem_domain H.domain x).mp hx
  have base : ∀ i, R.base.tuple x i = (B i).zero.value (fun j => x (Fin.castAdd k j)) := by
    intro i
    have inside : x ∈ ((A.core i).raw sign (PacketLabel.leaf m 0)).domain (R.base.input i) :=
      mem_iInter.mp (interior_subset hr.1).1 i
    exact ((A.core i).terminal_identity sign 0 (R.base.input i) x inside (zeros i).1).trans (zeros i).2.symm
  have tuple : R.base.tuple x = ordinaryLimitTuple B (fun j => x (Fin.castAdd k j)) := funext base
  change R.value H.value x = (Hilbert16.AnalyticOperations.OrdinaryData.analyticTerminalCoefficient H sign ν).value (fun j => x (Fin.castAdd k j))
  rw [formula]
  refine Eq.trans ?_ (sum_completedIndex (A := A) (sign := sign) (d := Fin.last m) (μ := ν)
    (fun w c => Hilbert16.AnalyticOperations.OrdinaryData.terminalCoefficientTerm H sign w c (fun j => x (Fin.castAdd k j))))
  unfold CompletedRawTaylorRepresentative.value
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold Hilbert16.AnalyticOperations.OrdinaryData.terminalCoefficientTerm
  rw [tuple]
  refine congrArg _ (Finset.prod_congr rfl fun q _ => ?_)
  exact (A.core (p.2.val q)).terminal_identity sign (exponentCoordinates m (p.1.val.get q))
    (R.factor p q) x (hr.2 p q) (letters p q)

theorem terminal_identity (H : RegularOperation A B) (sign : Bool) (ν : Space m)
    (r : (raw H sign (PacketLabel.leaf m ν)).Representative) (x : ComplexSpace (n + k))
    (hx : x ∈ (raw H sign (PacketLabel.leaf m ν)).domain r)
    (hord : (fun j => x (Fin.castAdd k j)) ∈ (coefficient H sign ν).domain) :
    (raw H sign (PacketLabel.leaf m ν)).value r x =
      (coefficient H sign ν).value (fun j => x (Fin.castAdd k j)) :=
  terminal_value H sign ν r x hx hord

/-- The zero prefix of length zero is the root label. -/
theorem zero_label_root : (⟨0, 0⟩ : PacketLabel m) = PacketLabel.root m :=
  Sigma.ext rfl (heq_of_eq (funext fun i => i.elim0))

theorem root_exponent : exponentOfCoordinates (PacketLabel.root m).1.val (PacketLabel.root m).2 = 0 := by
  rw [show (PacketLabel.root m).2 = 0 from funext fun i => i.elim0]
  exact exponentOfCoordinates_zero _

/-- A zero-prefix representative of a member at the root, read as a root representative. -/
def rootInput (i : Fin s) (sign : Bool) {lift : Tag} {x : ComplexSpace (n + k)}
    (r : RepresentativeAt ((A.core i).raw sign ⟨0, 0⟩) lift x) :
    RepresentativeAt ((A.core i).raw sign (PacketLabel.root m)) lift x :=
  r.cast (congrArg ((A.core i).raw sign) zero_label_root)

theorem rootInput_value (i : Fin s) (sign : Bool) {lift : Tag} {x : ComplexSpace (n + k)}
    (r : RepresentativeAt ((A.core i).raw sign ⟨0, 0⟩) lift x) : (rootInput i sign r).value = r.value :=
  RepresentativeAt.cast_value _ _

/-- The central representative of the output at a root point of its raw.
Source: `04-calculus.tex:95–109,223–241`. -/
theorem root_coverage (H : RegularOperation A B) (sign : Bool)
    (r : (raw H sign (PacketLabel.root m)).Representative) (x : ComplexSpace (n + k))
    (hx : x ∈ (raw H sign (PacketLabel.root m)).domain r) :
    Nonempty (RepresentativeAt (central H) ((raw H sign (PacketLabel.root m)).tag r) x) := by
  have hr := (r.mem_domain H.domain x).mp hx
  have room := interior_subset hr.1
  let input (i : Fin s) : RepresentativeAt ((A.core i).raw sign (PacketLabel.root m)) r.base.lift x :=
    rootInput i sign ⟨r.base.input i, mem_iInter.mp room.1 i, r.base.same_lift i⟩
  have cover (i : Fin s) : Nonempty (RepresentativeAt (A.core i).central r.base.lift x) := by
    obtain ⟨c⟩ := (A.core i).root_coverage sign (input i).representative x (input i).contains
    exact ⟨⟨c.representative, c.contains, c.same_lift.trans (input i).same_lift⟩⟩
  let c (i : Fin s) := (cover i).some
  have values : (fun i => (c i).value) = r.base.tuple x := by
    funext i
    exact ((A.core i).root_identity sign r.base.lift x (input i) (c i)).symm.trans (rootInput_value _ _ _)
  exact ⟨analyticLiftedAt _ H.domain H.domain_open H.value H.analytic r.base.lift x c
    (by rw [values]; exact room.2)⟩

/-- At a root point the raw and the central function of the output agree.
Source: `04-calculus.tex:95–109,223–241`. -/
theorem root_identity (H : RegularOperation A B) (sign : Bool) (lift : Tag) (x : ComplexSpace (n + k))
    (r : RepresentativeAt (raw H sign (PacketLabel.root m)) lift x)
    (c : RepresentativeAt (central H) lift x) : r.value = c.value := by
  have hr := (r.representative.mem_domain H.domain x).mp r.contains
  have hc : x ∈ c.representative.room H.domain := c.contains
  change r.representative.value H.value x = H.value (c.representative.tuple x)
  refine (value_of_zero (A := A) root_exponent r.representative H.value x).trans
    (congrArg H.value (funext fun i => ?_))
  have tagR : r.representative.base.lift = lift := r.same_lift
  have tagC : c.representative.lift = lift := c.same_lift
  let input : RepresentativeAt ((A.core i).raw sign (PacketLabel.root m)) lift x :=
    rootInput i sign ⟨r.representative.base.input i, mem_iInter.mp (interior_subset hr.1).1 i,
      (r.representative.base.same_lift i).trans tagR⟩
  let central : RepresentativeAt (A.core i).central lift x :=
    ⟨c.representative.input i, mem_iInter.mp (interior_subset hc).1 i,
      (c.representative.same_lift i).trans tagC⟩
  exact (rootInput_value _ _ _).symm.trans ((A.core i).root_identity sign lift x input central)

/-- The raw atlas of the output. Source: `04-calculus.tex:90–158,245–285,623–652`. -/
def atlas (H : RegularOperation A B) : PacketAtlas Tag F n b where
  tree := Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H
  raw := raw H
  raw_independent sign α := Hilbert16.AnalyticOperations.OrdinaryData.completedRawTaylorSource_independent H sign α.1 α.2
  central := central H
  central_holomorphic := analyticLifted_holomorphic _ _ _ _ fun i => (A.core i).central_holomorphic
  root_coverage := root_coverage H
  root_identity := root_identity H
  coefficient := coefficient H
  terminal_identity := terminal_identity H
  absent_raw sign j α a ha r x _ := Hilbert16.AnalyticOperations.OrdinaryData.completedRawTaylorSource_absent_child H sign j α a
    (fun h => ha (Or.inr h)) r x

/-! ### The real room and the core -/

/-- An admitted real room of the output: an open product around the ordinary point inside the real rooms of the frame
and of every member, on which the real tuple of the members lies in the domain of the operation. The empty free room
is always admitted; along the regime a room must be cofinal, which the rule chooses later.
Source: `04-calculus.tex:197–209,223–241,623–630`. -/
structure Room (A : PacketTuple C s) (U : Set (ComplexSpace s)) where
  ordinary : Set (Space n)
  free : Set (Space k)
  ordinary_open : IsOpen ordinary
  contains : b ∈ ordinary
  free_open : IsOpen free
  frame : productSet ordinary free ⊆ C.realDomain
  members : ∀ i, productSet ordinary free ⊆ (A.core i).realDomain
  admitted : ∀ x ∈ productSet ordinary free, (fun i => (A.core i).realFunction x) ∈ U

/-- The room with no free point is admitted. -/
def Room.empty (A : PacketTuple C s) (U : Set (ComplexSpace s)) : Room A U where
  ordinary := univ
  free := ∅
  ordinary_open := isOpen_univ
  contains := mem_univ b
  free_open := isOpen_empty
  frame _ hx := hx.2.elim
  members _ _ hx := hx.2.elim
  admitted _ hx := hx.2.elim

variable (H : RegularOperation A B) (room : Room A H.domain)

/-- A member's central representative at a real point of the room, at the lift of the frame. -/
def memberCentral (i : Fin s) (x : Space (n + k)) (hx : x ∈ productSet room.ordinary room.free) :
    RepresentativeAt (A.core i).central (C.realLift x) (fun j => (x j : ℂ)) :=
  let c := (A.core i).realCentral x (room.members i hx)
  ⟨c.representative, c.contains, c.same_lift.trans (congrFun (A.lift i) x)⟩

theorem memberCentral_value (i : Fin s) (x : Space (n + k)) (hx : x ∈ productSet room.ordinary room.free) :
    (memberCentral H room i x hx).value = (A.core i).realFunction x :=
  (A.core i).realFunction_identity x (room.members i hx)

/-- The real function of the output: the operation of the real functions of the members. -/
def realFunction (x : Space (n + k)) : ℂ :=
  H.value (fun i => (A.core i).realFunction x)

theorem realFunction_analytic :
    AnalyticOnNhd ℝ (realFunction H) (productSet room.ordinary room.free) := by
  intro x hx
  have tuple : AnalyticAt ℝ (fun y : Space (n + k) => fun i => (A.core i).realFunction y) x :=
    AnalyticAt.pi fun i => (A.core i).realFunction_analytic x (room.members i hx)
  exact ((H.analytic _ (room.admitted x hx)).restrictScalars (𝕜 := ℝ)).comp tuple

/-- The central representative of the output at a real point of the room. -/
def realCentral (x : Space (n + k)) (hx : x ∈ productSet room.ordinary room.free) :
    RepresentativeAt (central H) (C.realLift x) (fun j => (x j : ℂ)) :=
  analyticLiftedAt _ H.domain H.domain_open H.value H.analytic (C.realLift x) (fun j => (x j : ℂ))
    (fun i => memberCentral H room i x hx) (by
      have h := room.admitted x hx
      convert h using 1
      funext i
      exact memberCentral_value H room i x hx)

theorem realCentral_value (x : Space (n + k)) (hx : x ∈ productSet room.ordinary room.free) :
    (realCentral H room x hx).value = realFunction H x := by
  change H.value (fun i => (memberCentral H room i x hx).value) = H.value _
  exact congrArg H.value (funext fun i => memberCentral_value H room i x hx)

/-- A root representative of the output at a real point of the room. -/
theorem realRawRoot (sign : Bool) (x : Space (n + k)) (hx : x ∈ productSet room.ordinary room.free) :
    Nonempty (RepresentativeAt (raw H sign (PacketLabel.root m)) (C.realLift x) (fun j => (x j : ℂ))) := by
  classical
  have root (i : Fin s) : Nonempty (RepresentativeAt ((A.core i).raw sign ⟨0, 0⟩) (C.realLift x)
      (fun j => (x j : ℂ))) := by
    obtain ⟨r⟩ := (A.core i).realRawRoot sign x (room.members i hx)
    let r' : RepresentativeAt ((A.core i).raw sign (PacketLabel.root m)) (C.realLift x) (fun j => (x j : ℂ)) :=
      ⟨r.representative, r.contains, r.same_lift.trans (congrFun (A.lift i) x)⟩
    exact ⟨r'.cast (congrArg ((A.core i).raw sign) zero_label_root).symm⟩
  let base (i : Fin s) := (root i).some
  have values : (fun i => (base i).value) = fun i => (A.core i).realFunction x := by
    funext i
    have h := (A.core i).root_identity sign (C.realLift x) (fun j => (x j : ℂ))
      (rootInput i sign (base i)) (memberCentral H room i x hx)
    rw [rootInput_value] at h
    exact h.trans (memberCentral_value H room i x hx)
  have harg : (fun i => (base i).value) ∈ H.domain := by
    rw [values]
    exact room.admitted x hx
  exact ⟨Hilbert16.AnalyticOperations.OrdinaryData.completedRawTaylorSourceAt H sign (PacketLabel.root m).1 (PacketLabel.root m).2 (C.realLift x)
    (fun j => (x j : ℂ)) base
    (fun p q => Fin.elim0 (q.cast (length_eq_zero root_exponent p))) harg⟩

/-! ### The domains which the output reads through the frame and the members -/

/-- The prefixes of the members which the output reads at a prefix: the zero prefix and every letter of the completed
Taylor fiber. Source: `04-calculus.tex:245–285`. -/
def sourcePrefixes (A : PacketTuple C s) (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val) :
    Finset (Space d.val) := by
  classical
  exact insert 0 ((completedPrefixCoefficientWords A sign d μ).biUnion fun w =>
    w.toFinset.image (exponentCoordinates d.val))

theorem zero_mem_sourcePrefixes (A : PacketTuple C s) (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val) :
    0 ∈ sourcePrefixes A sign d μ := by
  classical
  exact Finset.mem_insert_self _ _

theorem letter_mem_sourcePrefixes (A : PacketTuple C s) (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val)
    (p : CompletedPrefixTaylorIndex A sign d μ) (q : Fin p.1.val.length) :
    exponentCoordinates d.val (p.1.val.get q) ∈ sourcePrefixes A sign d μ := by
  classical
  refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨p.1.val, p.1.property, ?_⟩)
  exact Finset.mem_image.mpr ⟨p.1.val.get q, List.mem_toFinset.mpr (List.get_mem _ _), rfl⟩

/-- The members' labels of the requested labels of the output. -/
def sourceLabels (A : PacketTuple C s) (R : PacketRequest m n k b) : Finset (Bool × PacketLabel m) := by
  classical
  exact R.labels.biUnion fun a => (sourcePrefixes A a.1 a.2.1 a.2.2).image fun β => (a.1, ⟨a.2.1, β⟩)

/-- Each main raw use of the output asks the members' prefixes on the same region of the same owner. -/
def sourceDomainUses (A : PacketTuple C s) (uses : List (PacketDomainUse m)) : List (PacketDomainUse m) :=
  uses.flatMap fun u => match u.backgroundNode with
    | some _ => []
    | none => (sourcePrefixes A u.sign u.label.1 u.label.2).toList.map fun β => { u with label := ⟨u.label.1, β⟩ }

/-- The maximal length of the completed words at a prefix. -/
def maxWordLength (A : PacketTuple C s) (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val) : ℕ :=
  Finset.univ.sup fun p : CompletedPrefixTaylorIndex A sign d μ => p.1.val.length

theorem length_le_maxWordLength {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (p : CompletedPrefixTaylorIndex A sign d μ) :
    p.1.val.length ≤ maxWordLength A sign d μ :=
  Finset.le_sup (f := fun p : CompletedPrefixTaylorIndex A sign d μ => p.1.val.length)
    (Finset.mem_univ p)

/-- The growth margin of the members' prefixes at a transition of the output: one plus, for every member and every
member prefix of its prefix, the size of the least child below one, or of zero. The members' parent letters grow on the
owning fringe at most at this rate, by their transitions, whose weighted children lose at most the rate one. -/
def parentGrowthMargin (A : PacketTuple C s) (t : TransitionRequest m) : ℝ := by
  classical
  exact 1 + ∑ e : Fin s, ∑ ν ∈ sourcePrefixes A t.sign t.band.castSucc t.prefixValues,
    |(insert 0 (sourcePrefixTruncation (A.core e).tree t.sign t.band ν 0).terms).min' (Finset.insert_nonempty _ _)|

/-- The budget at which the frame and the members are read for a transition of the output: its budget raised by the
longest completed word of its prefix times the growth margin of the members' prefixes, and by two, so that the members'
cuts contain the canonical cut one below. -/
def memberBudget (A : PacketTuple C s) (t : TransitionRequest m) : ℝ :=
  max 0 t.budget + (maxWordLength A t.sign t.band.castSucc t.prefixValues : ℝ) * parentGrowthMargin A t + 2

/-- The transitions of the frame and the members which a transition of the output reads: at its band, at every member
prefix of its prefix (the zero prefix among them), at the raised budget.
Source: `03-separation.tex:132–147`; `04-calculus.tex:101–109,245–313`. -/
def memberTransitions (A : PacketTuple C s) (t : TransitionRequest m) : List (TransitionRequest m) :=
  (sourcePrefixes A t.sign t.band.castSucc t.prefixValues).toList.map fun ν =>
    ⟨t.sign, t.band, ν, memberBudget A t⟩

/-- A larger budget reads at the same prefixes at a larger raised budget. -/
theorem memberTransitions_budget (A : PacketTuple C s) {t : TransitionRequest m} {M : ℝ} (hM : t.budget ≤ M)
    {t' : TransitionRequest m} (ht' : t' ∈ memberTransitions A t) :
    ∃ M' : ℝ, t'.budget ≤ M' ∧ { t' with budget := M' } ∈ memberTransitions A { t with budget := M } := by
  obtain ⟨ν, hν, rfl⟩ := List.mem_map.mp ht'
  refine ⟨memberBudget A { t with budget := M }, ?_, List.mem_map.mpr ⟨ν, hν, rfl⟩⟩
  have h := max_le_max (le_refl (0 : ℝ)) hM
  show max 0 t.budget + (maxWordLength A t.sign t.band.castSucc t.prefixValues : ℝ) * parentGrowthMargin A t + 2 ≤
    max 0 M + (maxWordLength A t.sign t.band.castSucc t.prefixValues : ℝ) * parentGrowthMargin A t + 2
  linarith

/-- The label pairs which a label pair of the output reads: itself and its pairs at the members' prefixes. -/
def sourcePairs (A : PacketTuple C s) (x : Bool × PacketLabel m) : List (Bool × PacketLabel m) :=
  x :: (sourcePrefixes A x.1 x.2.1 x.2.2).toList.map fun β => (x.1, ⟨x.2.1, β⟩)

/-- The domains which a label pair of the output reads on the frame and on every member, at itself and at its pairs at
the members' prefixes. Source: `03-separation.tex:91–98,1146–1162`; `04-calculus.tex:46–77,245–285`. -/
def readLabelDomains (A : PacketTuple C s) (x : Bool × PacketLabel m) : List (Set (ComplexSpace n)) :=
  (sourcePairs A x).flatMap fun y => (ItemDomainLists.empty : ItemDomainLists m n b).baseLabel C y ++
    (List.finRange s).flatMap fun e => (ItemDomainLists.empty : ItemDomainLists m n b).baseLabel (A.core e) y

/-- The domains which a use of the output reads on the frame and on every member, at itself and at its uses at the
members' prefixes. Source: `03-separation.tex:91–98,1146–1162`; `04-calculus.tex:46–77,245–285`. -/
def readUseDomains (A : PacketTuple C s) (u : PacketDomainUse m) : List (Set (ComplexSpace n)) :=
  (u :: sourceDomainUses A [u]).flatMap fun v => (ItemDomainLists.empty : ItemDomainLists m n b).baseUse C v ++
    (List.finRange s).flatMap fun e => (ItemDomainLists.empty : ItemDomainLists m n b).baseUse (A.core e) v

/-- The domains which a transition of the output reads on the frame and the members at one transition. -/
def readAtTransition (A : PacketTuple C s) (t : TransitionRequest m) : List (Set (ComplexSpace n)) :=
  (ItemDomainLists.empty : ItemDomainLists m n b).baseTransition C t ++
    (List.finRange s).flatMap fun e => (ItemDomainLists.empty : ItemDomainLists m n b).baseTransition (A.core e) t

/-- The uses of the members' own children at the transitions which a transition of the output reads: on the owning
fringe of each transition, the zero child, also where it is not a child, and every child of every member's source
truncation there.
Source: `04-calculus.tex:141–158,291–306`. -/
def memberChildUses (A : PacketTuple C s) (t : TransitionRequest m) : List (PacketDomainUse m) :=
  (memberTransitions A t).flatMap fun t' => (List.finRange s).flatMap fun e =>
    (0 :: (sourcePrefixTruncation (A.core e).tree t'.sign t'.band t'.prefixValues t'.budget).terms.toList).map fun a =>
      ({ sign := t'.sign, label := PacketLabel.child t'.band t'.prefixValues a, backgroundNode := none,
         owner := t'.band, region := .fringe } : PacketDomainUse m)

/-- A larger budget asks the members' children of a smaller one. -/
theorem memberChildUses_budget (A : PacketTuple C s) {t : TransitionRequest m} {M : ℝ} (hM : t.budget ≤ M)
    {u : PacketDomainUse m} (hu : u ∈ memberChildUses A t) : u ∈ memberChildUses A { t with budget := M } := by
  obtain ⟨t', ht', hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨M', hle, ht''⟩ := memberTransitions_budget A hM ht'
  obtain ⟨e, he, hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
  rcases List.mem_cons.mp ha with rfl | ha
  · exact List.mem_flatMap.mpr ⟨_, ht'', List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨0, List.mem_cons_self, rfl⟩⟩⟩
  have h1 := ((sourcePrefixTruncation (A.core e).tree t'.sign t'.band t'.prefixValues t'.budget).exact_terms a).mp
    (Finset.mem_toList.mp ha)
  have hcut : max 0 t'.budget + 1 ≤ max 0 M' + 1 := by
    have := max_le_max (le_refl (0 : ℝ)) hle
    linarith
  have ha' : a ∈ (sourcePrefixTruncation (A.core e).tree t'.sign t'.band t'.prefixValues M').terms :=
    ((sourcePrefixTruncation (A.core e).tree t'.sign t'.band t'.prefixValues M').exact_terms a).mpr
      ⟨h1.1, lt_of_lt_of_le h1.2 hcut⟩
  exact List.mem_flatMap.mpr ⟨_, ht'', List.mem_flatMap.mpr ⟨e, he,
    List.mem_map.mpr ⟨a, List.mem_cons_of_mem _ (Finset.mem_toList.mpr ha'), rfl⟩⟩⟩

/-- The domains which a transition of the output reads on every member at itself, on the frame and every member at
the transitions which it reads, and on the frame and every member at the members' children there. -/
def readTransitionDomains (A : PacketTuple C s) (t : TransitionRequest m) : List (Set (ComplexSpace n)) :=
  readAtTransition A t ++ ((memberTransitions A t).flatMap (readAtTransition A) ++
    (memberChildUses A t).flatMap (readUseDomains A))

theorem readAtTransition_nhds (A : PacketTuple C s) {t : TransitionRequest m} {U : Set (ComplexSpace n)}
    (hU : U ∈ readAtTransition A t) : U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  rcases List.mem_append.mp hU with hU | hU
  · exact (ItemDomainLists.base_nhds C ItemDomainLists.empty).1 t U hU
  · obtain ⟨e, -, hU⟩ := List.mem_flatMap.mp hU
    exact (ItemDomainLists.base_nhds (A.core e) ItemDomainLists.empty).1 t U hU

theorem readAtTransition_open (A : PacketTuple C s) {t : TransitionRequest m} {U : Set (ComplexSpace n)}
    (hU : U ∈ readAtTransition A t) : IsOpen U := by
  rcases List.mem_append.mp hU with hU | hU
  · exact ItemDomainLists.baseTransition_open C ItemDomainLists.empty t U hU
  · obtain ⟨e, -, hU⟩ := List.mem_flatMap.mp hU
    exact ItemDomainLists.baseTransition_open (A.core e) ItemDomainLists.empty t U hU

theorem readAtTransition_budget (A : PacketTuple C s) {t : TransitionRequest m} {M : ℝ} (hM : t.budget ≤ M)
    {U : Set (ComplexSpace n)} (hU : U ∈ readAtTransition A t) : U ∈ readAtTransition A { t with budget := M } := by
  rcases List.mem_append.mp hU with hU | hU
  · exact List.mem_append_left _ (ItemDomainLists.baseTransition_budget C ItemDomainLists.empty t M U hM hU)
  · obtain ⟨e, he, hU⟩ := List.mem_flatMap.mp hU
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨e, he, ItemDomainLists.baseTransition_budget (A.core e) ItemDomainLists.empty t M U hM hU⟩)

/-- The domains which the items of the output read on the frame and on the members, beyond the frame's own.
Source: `03-separation.tex:91–98,1146–1162`; `04-calculus.tex:46–77,245–285`. -/
def readLists (A : PacketTuple C s) : ItemDomainLists m n b where
  transition := readTransitionDomains A
  label := readLabelDomains A
  use := readUseDomains A
  transition_nhds t U hU := by
    rcases List.mem_append.mp hU with hU | hU
    · exact readAtTransition_nhds A hU
    rcases List.mem_append.mp hU with hU | hU
    · obtain ⟨t', -, hU⟩ := List.mem_flatMap.mp hU
      exact readAtTransition_nhds A hU
    · obtain ⟨u, -, hU⟩ := List.mem_flatMap.mp hU
      obtain ⟨v, -, hU⟩ := List.mem_flatMap.mp hU
      rcases List.mem_append.mp hU with hU | hU
      · exact (ItemDomainLists.base_nhds C ItemDomainLists.empty).2.2 v U hU
      · obtain ⟨e, -, hU⟩ := List.mem_flatMap.mp hU
        exact (ItemDomainLists.base_nhds (A.core e) ItemDomainLists.empty).2.2 v U hU
  label_nhds x U hU := by
    obtain ⟨y, -, hU⟩ := List.mem_flatMap.mp hU
    rcases List.mem_append.mp hU with hU | hU
    · exact (ItemDomainLists.base_nhds C ItemDomainLists.empty).2.1 y U hU
    · obtain ⟨e, -, hU⟩ := List.mem_flatMap.mp hU
      exact (ItemDomainLists.base_nhds (A.core e) ItemDomainLists.empty).2.1 y U hU
  use_nhds u U hU := by
    obtain ⟨v, -, hU⟩ := List.mem_flatMap.mp hU
    rcases List.mem_append.mp hU with hU | hU
    · exact (ItemDomainLists.base_nhds C ItemDomainLists.empty).2.2 v U hU
    · obtain ⟨e, -, hU⟩ := List.mem_flatMap.mp hU
      exact (ItemDomainLists.base_nhds (A.core e) ItemDomainLists.empty).2.2 v U hU
  transition_budget t M U hM hU := by
    rcases List.mem_append.mp hU with hU | hU
    · exact List.mem_append_left _ (readAtTransition_budget A hM hU)
    rcases List.mem_append.mp hU with hU | hU
    · obtain ⟨t', ht', hU⟩ := List.mem_flatMap.mp hU
      obtain ⟨M', hle, ht''⟩ := memberTransitions_budget A hM ht'
      exact List.mem_append_right _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨_, ht'', readAtTransition_budget A hle hU⟩))
    · obtain ⟨u, hu, hU⟩ := List.mem_flatMap.mp hU
      exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨u, memberChildUses_budget A hM hu, hU⟩))
  transition_open t U hU := by
    rcases List.mem_append.mp hU with hU | hU
    · exact readAtTransition_open A hU
    rcases List.mem_append.mp hU with hU | hU
    · obtain ⟨t', -, hU⟩ := List.mem_flatMap.mp hU
      exact readAtTransition_open A hU
    · obtain ⟨u, -, hU⟩ := List.mem_flatMap.mp hU
      obtain ⟨v, -, hU⟩ := List.mem_flatMap.mp hU
      rcases List.mem_append.mp hU with hU | hU
      · exact ItemDomainLists.baseUse_open C ItemDomainLists.empty v U hU
      · obtain ⟨e, -, hU⟩ := List.mem_flatMap.mp hU
        exact ItemDomainLists.baseUse_open (A.core e) ItemDomainLists.empty v U hU
  label_open x U hU := by
    obtain ⟨y, -, hU⟩ := List.mem_flatMap.mp hU
    rcases List.mem_append.mp hU with hU | hU
    · exact ItemDomainLists.baseLabel_open C ItemDomainLists.empty y U hU
    · obtain ⟨e, -, hU⟩ := List.mem_flatMap.mp hU
      exact ItemDomainLists.baseLabel_open (A.core e) ItemDomainLists.empty y U hU
  use_open u U hU := by
    obtain ⟨v, -, hU⟩ := List.mem_flatMap.mp hU
    rcases List.mem_append.mp hU with hU | hU
    · exact ItemDomainLists.baseUse_open C ItemDomainLists.empty v U hU
    · obtain ⟨e, -, hU⟩ := List.mem_flatMap.mp hU
      exact ItemDomainLists.baseUse_open (A.core e) ItemDomainLists.empty v U hU

/-- The output packet on an admitted room of the frame. Its frame data are those of the frame, its primitive lift is
the lift itself, its cutoff rules are those of the frame and of every member, and its item lists list the domains which
its items read on the frame and on the members.
Source: `04-calculus.tex:90–158,185–241,245–285,623–652`. -/
def core : PacketCore Tag F n b where
  toPacketAtlas := atlas H
  PrimitiveLift := Tag
  primitiveLift := id
  backgroundAtlas := C.backgroundAtlas
  background_positive := C.background_positive
  background_nonnegative_children := C.background_nonnegative_children
  background := C.background
  background_raw_identity := C.background_raw_identity
  background_independent := C.background_independent
  logarithm := C.logarithm
  flag_identity := C.flag_identity
  firstBand := C.firstBand
  firstBand_zero := C.firstBand_zero
  realDomain := productSet room.ordinary room.free
  realDomain_open := productSet_open room.ordinary room.free room.ordinary_open room.free_open
  ordinaryDomain := room.ordinary
  ordinaryDomain_open := room.ordinary_open
  ordinary_contains := room.contains
  freeDomain := room.free
  freeDomain_open := room.free_open
  real_domain_product _ := Iff.rfl
  realLift := C.realLift
  realLift_locally_fixed x hx := by
    obtain ⟨O, ho, hxO, fixed⟩ := C.realLift_locally_fixed x (room.frame hx)
    exact ⟨O ∩ productSet room.ordinary room.free,
      ho.inter (productSet_open room.ordinary room.free room.ordinary_open room.free_open), ⟨hxO, hx⟩,
      fun _ hy => ⟨hy.2, (fixed _ hy.1).2⟩⟩
  realCentral := realCentral H room
  realRawRoot := realRawRoot H room
  realFunction := realFunction H
  realFunction_analytic := realFunction_analytic H room
  realFunction_identity := realCentral_value H room
  realLogarithm x hx := C.realLogarithm x (room.frame hx)
  realBackground x hx := C.realBackground x (room.frame hx)
  realScaleFunction := C.realScaleFunction
  realScale_analytic x hx := C.realScale_analytic x (room.frame hx)
  realScale_identity x hx := C.realScale_identity x (room.frame hx)
  realBackgroundFunction := C.realBackgroundFunction
  realBackground_analytic x hx := C.realBackground_analytic x (room.frame hx)
  realBackground_identity x hx := C.realBackground_identity x (room.frame hx)
  real_logarithm_values x hx := C.real_logarithm_values x (room.frame hx)
  real_background_values x hx := C.real_background_values x (room.frame hx)
  real_background_bounded := by
    obtain ⟨M, pos, bound⟩ := C.real_background_bounded
    exact ⟨M, pos, fun x hx => bound x (room.frame hx)⟩
  Cutoff := C.Cutoff ⊕ (Σ e : Fin s, (A.core e).Cutoff)
  cutoff := Sum.elim C.cutoff (fun c => (A.core c.1).cutoff c.2)
  cutoff_real := Sum.rec (fun c => C.cutoff_real c) (fun c => (A.core c.1).cutoff_real c.2)
  transitionDomains := IndependentDerivatives.derivTransitionLists C (readLists A) (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H)
  labelDomains := IndependentDerivatives.derivLabelLists C (readLists A)
  useDomains := IndependentDerivatives.derivUseLists C (readLists A)
  transitionDomains_nhds :=
    (IndependentDerivatives.derivItemLists_nhds C (readLists A) (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H)).1
  labelDomains_nhds := IndependentDerivatives.derivLabelLists_nhds C (readLists A)
  useDomains_nhds := (IndependentDerivatives.derivItemLists_nhds C (readLists A) (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H)).2
  transitionDomains_open :=
    (IndependentDerivatives.derivItemLists_open C (readLists A) (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H)).1
  labelDomains_open := IndependentDerivatives.derivLabelLists_open C (readLists A)
  useDomains_open := (IndependentDerivatives.derivItemLists_open C (readLists A) (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H)).2
  transitionDomains_budget :=
    IndependentDerivatives.derivTransitionLists_budget C (readLists A) (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H)

theorem core_tree : (core H room).tree = Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H := rfl

theorem core_raw (sign : Bool) (α : PacketLabel m) : (core H room).raw sign α = raw H sign α := rfl

theorem core_central : (core H room).central = central H := rfl

theorem core_realDomain : (core H room).realDomain = productSet room.ordinary room.free := rfl

/-! ### The specification of the analytic node -/

/-- The zero coefficient of each member at the ordinary point is the value of its positive zero estimate there. -/
theorem limit_value (i : Fin s) :
    (B i).zero.value (fun j => (b j : ℂ)) = ((A.core i).coefficient true 0).value (fun j => (b j : ℂ)) :=
  (zero_real_eventuallyEq i).self_of_nhds

/-- A holomorphic operation on an open set containing the members' zero coefficients at the ordinary point is a
regular operation on them. Source: `04-calculus.tex:197–209,623–630`. -/
def operation (A : PacketTuple C s) (B : ∀ i, ZeroCoefficientData (A.core i)) (G : ComplexSpace s → ℂ)
    (U : Set (ComplexSpace s)) (open_ : IsOpen U) (analytic : AnalyticOnNhd ℂ G U)
    (limit : (fun i => ((A.core i).coefficient true 0).value (fun j => (b j : ℂ))) ∈ U) :
    RegularOperation A B where
  domain := U
  domain_open := open_
  value := G
  analytic := analytic
  limiting_tuple := by
    convert limit using 1
    funext i
    exact limit_value i

/-- The formal coefficients of the output are the coefficient rule of the analytic node.
Source: `04-calculus.tex:245–285,636–647`. -/
theorem core_coefficient (sign : Bool) (ν : Retest.FlagExponent m) :
    (((core H room).tree.array sign).coeff ν : Germ (𝓝 b) ℂ) =
      Calculation.coefficient A.core H.value sign ν := by
  change analyticCoefficientSum H sign ν = _
  unfold analyticCoefficientSum Calculation.coefficient
  refine Finset.sum_congr rfl fun word _ => Finset.sum_congr rfl fun color _ => ?_
  unfold analyticCoefficientSummand
  refine congrArg (· * _) (Germ.coe_eq.mpr ?_)
  filter_upwards [eventually_all.mpr fun i => zero_real_eventuallyEq (B := B) i] with t ht
  change _ * analyticCoordinateJet (List.ofFn color) H.value (fun i => (B i).zero.value _) = _
  rw [show (fun i => (B i).zero.value (fun j => (t j : ℂ))) =
    fun i => ((A.core i).coefficient true 0).value (fun j => (t j : ℂ)) from funext ht]

/-- The output satisfies the specification of the analytic node over every context to which the members restrict,
when the members are positive and the operation is real on the real points of its domain.
Source: `04-calculus.tex:197–209,223–241,245–285,623–652`. -/
theorem core_analyticStep (X : PacketCore Tag F n b) (compatible : Compatible X A.core)
    (positive : ∀ i, (A.core i).tree.array.IsPositive)
    (real : ∀ t ∈ H.domain, (∀ i, (t i).im = 0) → (H.value t).im = 0) :
    Calculation.analyticStep X A.core H.value H.domain (core H room) := by
  refine ⟨compatible, H.domain_open, H.analytic, real, fun i => ⟨positive i, room.members i⟩, ?_,
    fun x hx => ⟨room.admitted x hx, rfl⟩, ?_, ?_, Hilbert16.AnalyticOperations.OrdinaryData.analyticFormalArray_positive H,
    core_coefficient H room⟩
  · have h := H.limiting_tuple
    convert h using 1
    funext i
    exact (limit_value i).symm
  · intro r x hx
    refine ⟨r.room H.domain, r.input, isOpen_interior, hx, subset_rfl, fun i => ⟨r.same_lift i, ?_⟩, ?_⟩
    · exact fun y hy => mem_iInter.mp (interior_subset hy).1 i
    · exact fun y hy => ⟨(interior_subset hy).2, rfl⟩
  · intro sign j r x hx
    have hμ : exponentOfCoordinates (j.castSucc : Fin (m + 1)).val (0 : Space j.castSucc.val) = 0 :=
      exponentOfCoordinates_zero _
    refine ⟨r.domain H.domain, r.base.input, r.domain_open H.domain, hx, subset_rfl,
      fun i => ⟨r.base.same_lift i, ?_⟩, ?_⟩
    · exact fun y hy => mem_iInter.mp (interior_subset ((r.mem_domain H.domain y).mp hy).1).1 i
    · intro y hy
      exact ⟨(interior_subset ((r.mem_domain H.domain y).mp hy).1).2, value_of_zero hμ r H.value y⟩

#print axioms atlas
#print axioms core
#print axioms core_coefficient
#print axioms core_analyticStep

end Hilbert16.CleanRoom.PositiveAnalytic
