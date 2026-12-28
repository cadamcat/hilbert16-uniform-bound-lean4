import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.AffineSourceEvaluation
import Hilbert16.Blueprint.FlagCalculus.AmbientSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.BoundedOrdinaryRooms
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.RetargetedSourceEvaluations
import Hilbert16.Blueprint.FlagCalculus.SourceResponses
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.ExponentialOrdinary
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FramePolynomial.Pending.OverlayMonoLeft
import Hilbert16.OrdinaryPacketPackages.Pending.PlannedBackgroundTerms
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.CanonicalRoom
import Hilbert16.PacketCalculus.EvaluationWindow
import Hilbert16.PacketCalculus.OrdinaryArithmetic
import Hilbert16.PacketCalculus.OutputEstimatesPendingRooms
import Hilbert16.PacketCalculus.Pending.PolyItemListsNhds
import Hilbert16.PacketCalculus.Pending.PolyItemListsOpen
import Hilbert16.PacketCalculus.Pending.PolyTransitionListsBudget
import Hilbert16.PacketCalculus.Pending.RawSourcePrefixes
import Hilbert16.PacketCalculus.Pending.SourceCoverageDomain
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.RaisedOverlay
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductCoefficients
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Ordinary terminal functions of a polynomial packet

The finite polynomial construction retains its original nonterminal raw
functions. Full-length labels use the actual ordinary coefficient, with
arbitrary retained tags. A zero coefficient germ is represented by zero.
The finite convolution coefficient and the item lists of the core are in PolyItems.lean.
Source: 04-calculus.tex:95–109,245–313.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Hilbert16.Retest Set Filter

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

theorem polyTerminalCoefficient_zero_of_absent_leaf (A : PacketTuple C s)
    (p : PacketPolynomial s) (sign : Bool) (ν : Space m) (j : Fin m)
    (hlast : j.val + 1 = m)
    (ha : ν j ∉ (polyRawFamily A p).tree.children sign j (PacketLabel.takePrefix ν j))
    (x : ComplexSpace n) :
    (polyTerminalCoefficient A p sign ν).value x = 0 := by
  induction p generalizing ν with
  | constant z =>
    change (if ν = 0 then z else 0) = 0
    have hne : ν ≠ 0 := by
      intro h0
      apply ha
      subst h0
      exact rfl
    exact ite_eq_right hne
  | input i =>
    have hP : ∃ j' : Fin m, j'.val + 1 = m ∧
        ν j' ∉ (A.core i).tree.children sign j' (PacketLabel.takePrefix ν j') :=
      ⟨j, hlast, ha⟩
    unfold polyTerminalCoefficient ordinaryCoefficientRewrite ordinaryVanishOn
    dsimp only
    exact ite_eq_left hP
  | add f g ihf ihg =>
    have haf : ν j ∉ (polyRawFamily A f).tree.children sign j (PacketLabel.takePrefix ν j) :=
      fun hf => ha (Or.inl hf)
    have hag : ν j ∉ (polyRawFamily A g).tree.children sign j (PacketLabel.takePrefix ν j) :=
      fun hg => ha (Or.inr hg)
    change (polyTerminalCoefficient A f sign ν).value x +
      (polyTerminalCoefficient A g sign ν).value x = 0
    rw [ihf ν haf, ihg ν hag, add_zero]
  | mul f g _ _ =>
    classical
    let F := polyRawFamily A f
    let G := polyRawFamily A g
    change (∑ q : RawProductIndex F G sign (Fin.last m) ν,
      (polyTerminalCoefficient A f sign q.val.1).value x *
        (polyTerminalCoefficient A g sign q.val.2).value x) = 0
    apply Finset.sum_eq_zero
    intro q _
    exfalso
    have hmem := rawProductIndex_mem F G sign (Fin.last m) ν q
    have hchild := rawProductChildren_of_reachable F.tree G.tree sign hmem.1 hmem.2.1 j
    have hsumj : q.val.1 j + q.val.2 j = ν j := congrFun hmem.2.2 j
    rw [hmem.2.2, hsumj] at hchild
    exact ha hchild

/-- Only full-length raw labels are replaced by ordinary functions.
Source: 04-calculus.tex:95–109,245–313. -/
def polyOrdinaryTerminalRaw (A : PacketTuple C s) (p : PacketPolynomial s)
    (sign : Bool) (α : PacketLabel m) : LiftedFunction Tag (n + k) :=
  if h : α.1.val = m then
    ordinaryLifted Tag k (polyTerminalCoefficient A p sign (castLeaf α h))
  else (polyPacketCore A p).raw sign α

theorem polyOrdinaryTerminalRaw_nonterminal (A : PacketTuple C s) (p : PacketPolynomial s)
    (sign : Bool) (α : PacketLabel m) (h : α.1.val ≠ m) :
    polyOrdinaryTerminalRaw A p sign α = (polyPacketCore A p).raw sign α :=
  dif_neg h

theorem polyOrdinaryTerminalRaw_leaf (A : PacketTuple C s) (p : PacketPolynomial s)
    (sign : Bool) (ν : Space m) :
    polyOrdinaryTerminalRaw A p sign (PacketLabel.leaf m ν) =
      ordinaryLifted Tag k (polyTerminalCoefficient A p sign ν) := by
  rw [polyOrdinaryTerminalRaw, dif_pos (show (PacketLabel.leaf m ν).1.val = m from rfl),
    castLeaf_leaf]

theorem polyOrdinaryTerminalRaw_root (A : PacketTuple C s) (p : PacketPolynomial s)
    (sign : Bool) :
    polyOrdinaryTerminalRaw A p sign (PacketLabel.root m) =
      (polyPacketCore A p).raw sign (PacketLabel.root m) := by
  apply polyOrdinaryTerminalRaw_nonterminal
  change 0 ≠ m
  have h := C.firstBand.isLt
  omega

/-- The polynomial tree with genuine ordinary terminal representatives.
Every shorter raw label and the central function remain the original ones.
Source: 04-calculus.tex:95–109,245–313. -/
def polyOrdinaryTerminalAtlas (A : PacketTuple C s) (p : PacketPolynomial s) :
    PacketAtlas Tag F n b :=
  { polyPacketAtlas A p with
    raw := polyOrdinaryTerminalRaw A p
    coefficient := polyTerminalCoefficient A p
    raw_independent := by
      intro sign α
      by_cases h : α.1.val = m
      · simp only [polyOrdinaryTerminalRaw, dif_pos h]
        exact ordinaryLifted_independent Tag k _ _ _
      · rw [polyOrdinaryTerminalRaw_nonterminal A p sign α h]
        exact (polyPacketCore A p).raw_independent sign α
    root_coverage := by
      intro sign
      change ∀ r x, x ∈ (polyOrdinaryTerminalRaw A p sign (PacketLabel.root m)).domain r → _
      rw [polyOrdinaryTerminalRaw_root]
      exact (polyPacketCore A p).root_coverage sign
    root_identity := by
      intro sign
      change ∀ lift x (r : RepresentativeAt
        (polyOrdinaryTerminalRaw A p sign (PacketLabel.root m)) lift x)
        (t : RepresentativeAt (polyCentral A p) lift x), r.value = t.value
      rw [polyOrdinaryTerminalRaw_root]
      exact (polyPacketCore A p).root_identity sign
    terminal_identity := by
      intro sign ν
      change ∀ r x, x ∈ (polyOrdinaryTerminalRaw A p sign (PacketLabel.leaf m ν)).domain r →
        _ → (polyOrdinaryTerminalRaw A p sign (PacketLabel.leaf m ν)).value r x = _
      rw [polyOrdinaryTerminalRaw_leaf]
      intro r x _ _
      rfl
    absent_raw := by
      intro sign j α a ha
      let β := PacketLabel.child j α a
      by_cases h : β.1.val = m
      · have hleaf : β = PacketLabel.leaf m (castLeaf β h) := by
          rcases β with ⟨d, c⟩
          have hd : d = Fin.last m := Fin.ext h
          subst d
          rfl
        rw [show PacketLabel.child j α a = PacketLabel.leaf m (castLeaf β h) from hleaf,
          polyOrdinaryTerminalRaw_leaf]
        intro r x _
        apply polyTerminalCoefficient_zero_of_absent_leaf A p sign (castLeaf β h) j h
        rw [castLeaf_child j α a h, castLeaf_child_prefix j α a h]
        exact ha
      · rw [polyOrdinaryTerminalRaw_nonterminal A p sign β h]
        exact (polyPacketCore A p).absent_raw sign j α a ha }

/-- The ordinary-terminal construction changes neither the actual central
operation nor any background or logarithm. Item by item, it lists the base domains, on the base
and every input core, of the items its preparation generates, and the coefficient domains of the
recursive terminal leaves of each transition (`polyTransitionLists`, `polyLabelLists`,
`polyUseLists`). Source: 03-separation.tex:91–98; 04-calculus.tex:280–313. -/
def polyOrdinaryTerminalCore (A : PacketTuple C s) (p : PacketPolynomial s) :
    PacketCore Tag F n b :=
  { polyPacketCore A p with
    toPacketAtlas := polyOrdinaryTerminalAtlas A p
    realRawRoot := by
      intro sign x hx
      change Nonempty (RepresentativeAt
        (polyOrdinaryTerminalRaw A p sign (PacketLabel.root m)) _ _)
      rw [polyOrdinaryTerminalRaw_root]
      exact (polyPacketCore A p).realRawRoot sign x hx
    transitionDomains := polyTransitionLists A p
    labelDomains := polyLabelLists A p
    useDomains := polyUseLists A p
    transitionDomains_nhds := (polyItemLists_nhds A p).1
    labelDomains_nhds := (polyItemLists_nhds A p).2.1
    useDomains_nhds := (polyItemLists_nhds A p).2.2
    transitionDomains_open := (polyItemLists_open A p).1
    labelDomains_open := (polyItemLists_open A p).2.1
    useDomains_open := (polyItemLists_open A p).2.2
    transitionDomains_budget := polyTransitionLists_budget A p }

/-- Every terminal coefficient has a representative at every retained tag
throughout its ordinary room. No original terminal raw tag is required.
Source: 04-calculus.tex:95–109,245–268. -/
def polyOrdinaryTerminalAt (A : PacketTuple C s) (p : PacketPolynomial s)
    (sign : Bool) (ν : Space m) (lift : Tag) (x : ComplexSpace (n + k))
    (hx : ordinaryProjection x ∈ (polyTerminalCoefficient A p sign ν).domain) :
    RepresentativeAt ((polyOrdinaryTerminalCore A p).raw sign (PacketLabel.leaf m ν))
      lift x := by
  change RepresentativeAt (polyOrdinaryTerminalRaw A p sign (PacketLabel.leaf m ν)) lift x
  rw [polyOrdinaryTerminalRaw_leaf]
  exact ⟨lift, hx, rfl⟩

/-- Ordinary projection of a test input is the test's ordinary value. -/
theorem ordinaryProjection_test_input {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (z : ℂ) :
    ordinaryProjection (T.input z) = T.ordinary.value z := by
  funext j
  simp [ordinaryProjection, ordinaryProjectionCLM, PacketTest.input]

/-- Finite intersection of ordinary terminal domains across a list of domain uses.
Source: 04-calculus.tex:95–109,245–268. -/
def polyTerminalUsesDomain (A : PacketTuple C s) (p : PacketPolynomial s) :
    List (PacketDomainUse m) → Set (ComplexSpace n)
  | [] => Set.univ
  | u :: us => polyTerminalUseDomain A p u ∩ polyTerminalUsesDomain A p us

theorem polyTerminalUsesDomain_open (A : PacketTuple C s) (p : PacketPolynomial s)
    (us : List (PacketDomainUse m)) :
    IsOpen (polyTerminalUsesDomain A p us) := by
  induction us with
  | nil => exact isOpen_univ
  | cons u us ih =>
      exact (polyTerminalUseDomain_open A p u).inter ih

theorem contains_germ_polyTerminalUsesDomain (A : PacketTuple C s) (p : PacketPolynomial s)
    (us : List (PacketDomainUse m)) :
    (fun j => (b j : ℂ)) ∈ polyTerminalUsesDomain A p us := by
  induction us with
  | nil => exact Set.mem_univ _
  | cons u us ih =>
      exact ⟨contains_germ_polyTerminalUseDomain A p u, ih⟩

theorem polyTerminalUsesDomain_subset_of_mem (A : PacketTuple C s) (p : PacketPolynomial s)
    {u : PacketDomainUse m} {us : List (PacketDomainUse m)} (hu : u ∈ us) :
    polyTerminalUsesDomain A p us ⊆ polyTerminalUseDomain A p u := by
  induction us with
  | nil => cases hu
  | cons v vs ih =>
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact Set.inter_subset_left
      · exact Set.Subset.trans Set.inter_subset_right (ih hmem)

theorem polyTerminalUsesDomain_anti (A : PacketTuple C s) (p : PacketPolynomial s)
    {us vs : List (PacketDomainUse m)} (h : ∀ u ∈ us, u ∈ vs) :
    polyTerminalUsesDomain A p vs ⊆ polyTerminalUsesDomain A p us := by
  induction us with
  | nil => exact fun _ _ => Set.mem_univ _
  | cons u us ih =>
      exact fun z hz => ⟨polyTerminalUsesDomain_subset_of_mem A p (h u (List.mem_cons_self ..)) hz,
        ih (fun v hv => h v (List.mem_cons_of_mem _ hv)) hz⟩

/-- The last-band leaves of every recursive source transition of a request,
each with the sub-expression whose ordinary coefficient it reads: the
children of the canonical truncation at every recursive factor prefix and
budget. The list is fixed by the request, before any test.
Source: 04-calculus.tex:46–49,280–304. -/
def polyRecursiveTerminalLeaves (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : List (PacketPolynomial s × Bool × Space m) :=
  R.transitions.flatMap fun (t : TransitionRequest m) =>
    if hlast : t.band.val + 1 = m then
      (polyTransitionSources A t.sign p t.band t.prefixValues t.budget).flatMap
        fun (v : PacketPolynomial s × Space t.band.val × ℝ) =>
        (sourcePrefixTruncation (polyRawFamily A v.1).tree t.sign t.band v.2.1
          v.2.2).terms.toList.map fun (a : ℝ) =>
            (v.1, t.sign, castLeaf (PacketLabel.child t.band v.2.1 a) hlast)
    else []

theorem polyRecursiveTerminalLeaves_mono (A : PacketTuple C s) (p : PacketPolynomial s)
    {L R : PacketRequest m n k b} (h : ∀ t ∈ L.transitions, t ∈ R.transitions) :
    ∀ x ∈ polyRecursiveTerminalLeaves A p L, x ∈ polyRecursiveTerminalLeaves A p R := by
  intro x hx
  obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
  exact List.mem_flatMap.mpr ⟨t, h t ht, hx⟩

/-- Finite intersection of the ordinary coefficient domains of sub-expression
leaves. Source: 04-calculus.tex:46–49,95–109. -/
def polyLeafCoefficientDomain (A : PacketTuple C s) :
    List (PacketPolynomial s × Bool × Space m) → Set (ComplexSpace n)
  | [] => Set.univ
  | x :: xs => (polyTerminalCoefficient A x.1 x.2.1 x.2.2).domain ∩
      polyLeafCoefficientDomain A xs

theorem polyLeafCoefficientDomain_open (A : PacketTuple C s)
    (xs : List (PacketPolynomial s × Bool × Space m)) :
    IsOpen (polyLeafCoefficientDomain A xs) := by
  induction xs with
  | nil => exact isOpen_univ
  | cons x xs ih => exact (polyTerminalCoefficient A x.1 x.2.1 x.2.2).domain_open.inter ih

theorem contains_germ_polyLeafCoefficientDomain (A : PacketTuple C s)
    (xs : List (PacketPolynomial s × Bool × Space m)) :
    (fun j => (b j : ℂ)) ∈ polyLeafCoefficientDomain A xs := by
  induction xs with
  | nil => exact Set.mem_univ _
  | cons x xs ih => exact ⟨(polyTerminalCoefficient A x.1 x.2.1 x.2.2).contains_germ, ih⟩

theorem polyLeafCoefficientDomain_subset_of_mem (A : PacketTuple C s)
    {x : PacketPolynomial s × Bool × Space m} {xs : List (PacketPolynomial s × Bool × Space m)}
    (hx : x ∈ xs) :
    polyLeafCoefficientDomain A xs ⊆ (polyTerminalCoefficient A x.1 x.2.1 x.2.2).domain := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Set.inter_subset_left
      · exact Set.Subset.trans Set.inter_subset_right (ih hmem)

theorem polyLeafCoefficientDomain_anti (A : PacketTuple C s)
    {xs ys : List (PacketPolynomial s × Bool × Space m)} (h : ∀ x ∈ xs, x ∈ ys) :
    polyLeafCoefficientDomain A ys ⊆ polyLeafCoefficientDomain A xs := by
  induction xs with
  | nil => exact fun _ _ => Set.mem_univ _
  | cons x xs ih =>
      exact fun z hz => ⟨polyLeafCoefficientDomain_subset_of_mem A (h x (List.mem_cons_self ..)) hz,
        ih (fun v hv => h v (List.mem_cons_of_mem _ hv)) hz⟩

/-- The uses and the requested labels of a request. -/
def polyTerminalSources (C : PacketCore Tag F n b) (R : PacketRequest m n k b) :
    List (PacketDomainUse m) :=
  R.domainUses ++ R.labels.toList.map (polyLabelUse C)

/-- The ordinary set of a request inside all finite terminal coefficient
domains of its uses, of its requested leaf labels, and of the last-band leaves
of all its recursive source transitions.
Source: 04-calculus.tex:46–49,95–109,280–304. -/
def polyOrdinarySourceSet (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : Set (ComplexSpace n) :=
  R.ordinary.smaller ∩ (polyTerminalUsesDomain A p (polyTerminalSources C R) ∩
    polyLeafCoefficientDomain A (polyRecursiveTerminalLeaves A p R))

theorem polyOrdinarySourceSet_open (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : IsOpen (polyOrdinarySourceSet A p R) :=
  R.ordinary.smaller_open.inter ((polyTerminalUsesDomain_open A p _).inter
    (polyLeafCoefficientDomain_open A _))

theorem germ_mem_polyOrdinarySourceSet (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : (fun j => (b j : ℂ)) ∈ polyOrdinarySourceSet A p R :=
  ⟨R.ordinary.contains_germ, contains_germ_polyTerminalUsesDomain A p _,
    contains_germ_polyLeafCoefficientDomain A _⟩

/-- The finitely many open domains that the source room of `R` is cut by: the terminal-use
domains of its uses and requested labels, and the coefficient domains of the last-band leaves of
its recursive source transitions.
Source: 04-calculus.tex:46–49,95–109,280–304. -/
def polySourceDomains (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : List (Set (ComplexSpace n)) :=
  (polyTerminalSources C R).map (polyTerminalUseDomain A p) ++
    (polyRecursiveTerminalLeaves A p R).map fun x => (polyTerminalCoefficient A x.1 x.2.1 x.2.2).domain

theorem polySourceDomains_open_germ (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) :
    ∀ U ∈ polySourceDomains A p R, IsOpen U ∧ (fun j => (b j : ℂ)) ∈ U := by
  intro U hU
  rcases List.mem_append.mp hU with hU | hU
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hU
    exact ⟨polyTerminalUseDomain_open A p u, contains_germ_polyTerminalUseDomain A p u⟩
  · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hU
    exact ⟨(polyTerminalCoefficient A x.1 x.2.1 x.2.2).domain_open,
      (polyTerminalCoefficient A x.1 x.2.1 x.2.2).contains_germ⟩

private theorem radiusFoldr_min_pos {l : List ℝ} {a : ℝ} (ha : 0 < a) (hl : ∀ x ∈ l, 0 < x) :
    0 < l.foldr min a := by
  induction l with
  | nil => exact ha
  | cons x xs ih =>
      exact lt_min (hl x List.mem_cons_self) (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))

private theorem radiusFoldr_min_le {l : List ℝ} {a : ℝ} : ∀ x ∈ l, l.foldr min a ≤ x := by
  induction l with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih x hx)

private theorem radiusFoldr_min_le_init {l : List ℝ} {a : ℝ} : l.foldr min a ≤ a := by
  induction l with
  | nil => exact le_rfl
  | cons y ys ih => exact (min_le_right _ _).trans ih

private theorem radiusLe_foldr_min {l : List ℝ} {a c : ℝ} (ha : c ≤ a) (hl : ∀ x ∈ l, c ≤ x) :
    c ≤ l.foldr min a := by
  induction l with
  | nil => exact ha
  | cons x xs ih =>
      exact le_min (hl x List.mem_cons_self) (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))

/-- The radius of the source room: the least kept radius of the generated domains, at most `1/8`.
Each kept radius reads one generated domain; none reads the room of `R`.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–109. -/
def polySourceRadius (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : ℝ :=
  ((polySourceDomains A p R).map (keptRadius b)).foldr min (1 / 8)

theorem polySourceRadius_pos (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : 0 < polySourceRadius A p R := by
  refine radiusFoldr_min_pos (by norm_num) fun r hr => ?_
  obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hr
  exact keptRadius_pos (polySourceDomains_open_germ A p R U hU).1
    (polySourceDomains_open_germ A p R U hU).2

theorem polySourceRadius_le (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) {U : Set (ComplexSpace n)} (hU : U ∈ polySourceDomains A p R) :
    polySourceRadius A p R ≤ keptRadius b U :=
  radiusFoldr_min_le _ (List.mem_map_of_mem hU)

theorem polySourceRadius_le_eighth (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : polySourceRadius A p R ≤ 1 / 8 :=
  radiusFoldr_min_le_init

/-- More generated domains give a smaller source radius. -/
theorem polySourceRadius_anti (A : PacketTuple C s) (p : PacketPolynomial s)
    {L R : PacketRequest m n k b}
    (h : ∀ U ∈ polySourceDomains A p L, U ∈ polySourceDomains A p R) :
    polySourceRadius A p R ≤ polySourceRadius A p L := by
  refine radiusLe_foldr_min (polySourceRadius_le_eighth A p R) fun r hr => ?_
  obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hr
  exact polySourceRadius_le A p R (h U hU)

/-- The generated domains grow with the uses, labels and transitions of the request. -/
theorem polySourceDomains_mono (A : PacketTuple C s) (p : PacketPolynomial s)
    {L R : PacketRequest m n k b} (hl : L.labels ⊆ R.labels)
    (hu : ∀ u ∈ L.domainUses, u ∈ R.domainUses) (ht : ∀ t ∈ L.transitions, t ∈ R.transitions) :
    ∀ U ∈ polySourceDomains A p L, U ∈ polySourceDomains A p R := by
  intro U hU
  rcases List.mem_append.mp hU with hU | hU
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hU
    refine List.mem_append_left _ (List.mem_map_of_mem ?_)
    rcases List.mem_append.mp hv with hv | hv
    · exact List.mem_append_left _ (hu v hv)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨x, Finset.mem_toList.mpr (hl (Finset.mem_toList.mp hx)), rfl⟩)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hU
    exact List.mem_append_right _
      (List.mem_map_of_mem (polyRecursiveTerminalLeaves_mono A p ht x hx))

/-- The source room: the room of `R` cut by the ball of the source radius (smaller room) and of
twice that radius (larger room). The cut is an intersection with balls fixed by the generated
domains, so a room inside the room of `R` and inside the kept balls of the generated domains lies
inside it; the closure of the larger room lies in every generated domain.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–109,245–268. -/
def polyOrdinarySourceRoom (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) :
    OrdinaryRoom n b :=
  ballCutRoom R.ordinary (polySourceRadius A p R) (polySourceRadius_pos A p R)

theorem polyOrdinarySourceRoom_smaller_subset (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) :
    (polyOrdinarySourceRoom A p R).smaller ⊆ R.ordinary.smaller :=
  Set.inter_subset_left

theorem polyOrdinarySourceRoom_larger_subset (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) :
    (polyOrdinarySourceRoom A p R).larger ⊆ R.ordinary.larger :=
  Set.inter_subset_left

/-- The larger source room lies in the closed ball of twice the source radius. -/
theorem polyOrdinarySourceRoom_larger_subset_closedBall (A : PacketTuple C s)
    (p : PacketPolynomial s) (R : PacketRequest m n k b) :
    (polyOrdinarySourceRoom A p R).larger ⊆
      Metric.closedBall (fun j => (b j : ℂ)) (2 * polySourceRadius A p R) :=
  Set.inter_subset_right.trans Metric.ball_subset_closedBall

/-- The closed ball of twice the source radius lies in every generated domain. -/
theorem closedBall_polySourceRadius_subset (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) {U : Set (ComplexSpace n)} (hU : U ∈ polySourceDomains A p R) :
    Metric.closedBall (fun j => (b j : ℂ)) (2 * polySourceRadius A p R) ⊆ U :=
  (Metric.closedBall_subset_closedBall (by linarith [polySourceRadius_le A p R hU])).trans
    (closedBall_two_keptRadius_subset (polySourceDomains_open_germ A p R U hU).1
      (polySourceDomains_open_germ A p R U hU).2)

theorem polyOrdinarySourceRoom_larger_subset_terminal (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) :
    (polyOrdinarySourceRoom A p R).larger ⊆ polyTerminalUsesDomain A p R.domainUses := by
  have hball := polyOrdinarySourceRoom_larger_subset_closedBall A p R
  intro z hz
  have key : ∀ us : List (PacketDomainUse m), (∀ u ∈ us, u ∈ R.domainUses) →
      z ∈ polyTerminalUsesDomain A p us := by
    intro us
    induction us with
    | nil => exact fun _ => Set.mem_univ _
    | cons u us ih =>
        intro hus
        refine ⟨closedBall_polySourceRadius_subset A p R ?_ (hball hz),
          ih fun v hv => hus v (List.mem_cons_of_mem _ hv)⟩
        exact List.mem_append_left _
          (List.mem_map_of_mem (List.mem_append_left _ (hus u List.mem_cons_self)))
  exact key R.domainUses fun _ hu => hu

/-- The source room lies in one compact set inside the ordinary coefficient
domain of every last-band leaf of every recursive source transition.
Source: 04-calculus.tex:46–49,280–304. -/
theorem polyOrdinarySourceRoom_recursiveTerminal_compact (A : PacketTuple C s)
    (p : PacketPolynomial s) (R : PacketRequest m n k b) :
    ∃ K : Set (ComplexSpace n), IsCompact K ∧ (polyOrdinarySourceRoom A p R).larger ⊆ K ∧
      ∀ t ∈ R.transitions, ∀ (hlast : t.band.val + 1 = m) (q : PacketPolynomial s)
        (α : Space t.band.val) (M : ℝ),
        (q, α, M) ∈ polyTransitionSources A t.sign p t.band t.prefixValues t.budget →
        ∀ a ∈ (sourcePrefixTruncation (polyRawFamily A q).tree t.sign t.band α M).terms,
          K ⊆ (polyTerminalCoefficient A q t.sign
            (castLeaf (PacketLabel.child t.band α a) hlast)).domain := by
  refine ⟨Metric.closedBall (fun j => (b j : ℂ)) (2 * polySourceRadius A p R),
    isCompact_closedBall _ _, polyOrdinarySourceRoom_larger_subset_closedBall A p R, ?_⟩
  intro t ht hlast q α M hq a ha
  have hmem : (q, t.sign, castLeaf (PacketLabel.child t.band α a) hlast) ∈
      polyRecursiveTerminalLeaves A p R := by
    refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
    rw [dite_eq_left hlast]
    exact List.mem_flatMap.mpr ⟨(q, α, M), hq,
      List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩⟩
  exact closedBall_polySourceRadius_subset A p R
    (List.mem_append_right _ (List.mem_map_of_mem hmem))

/-- The source room shrinks when the room of the request shrinks and its generated domains grow. -/
theorem polyOrdinarySourceRoom_mono (A : PacketTuple C s) (p : PacketPolynomial s)
    {L R : PacketRequest m n k b} (hs : R.ordinary.smaller ⊆ L.ordinary.smaller)
    (hg : R.ordinary.larger ⊆ L.ordinary.larger)
    (hdom : ∀ U ∈ polySourceDomains A p L, U ∈ polySourceDomains A p R) :
    (polyOrdinarySourceRoom A p R).smaller ⊆ (polyOrdinarySourceRoom A p L).smaller ∧
      (polyOrdinarySourceRoom A p R).larger ⊆ (polyOrdinarySourceRoom A p L).larger := by
  have hρ := polySourceRadius_anti A p hdom
  exact ⟨fun z hz => ⟨hs hz.1, Metric.ball_subset_ball hρ hz.2⟩,
    fun z hz => ⟨hg hz.1, Metric.ball_subset_ball (by linarith) hz.2⟩⟩

/-- Common source request with ordinary room shrunk inside all terminal
coefficient domains of `R`; it records those domains of its recursive terminal leaves as
ordinary domain requirements. Source: 04-calculus.tex:95–109,245–313. -/
def polyOrdinarySourceRequest (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) :
    PacketRequest m n k b :=
  { polySourceRequest A p R with
    ordinary := polyOrdinarySourceRoom A p R
    ordinaryDomainRequirements :=
      R.ordinaryDomainRequirements ++
        (polyRecursiveTerminalLeaves A p R).map fun x =>
          (polyTerminalCoefficient A x.1 x.2.1 x.2.2).domain }

theorem polyOrdinarySourceRequest_refines (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) :
    R.Refines (polyOrdinarySourceRequest A p R) := by
  refine ⟨Finset.subset_union_left, Subset.rfl, Subset.rfl, ?_,
    le_rfl, fun _ => le_rfl, fun _ h => List.mem_append_left _ h, Subset.rfl, le_rfl, le_rfl,
    le_rfl, ?_, ?_, fun _ h => List.mem_append_left _ h⟩
  · intro u hu
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hu))
  · exact polyOrdinarySourceRoom_smaller_subset A p R
  · exact polyOrdinarySourceRoom_larger_subset A p R

theorem polySourceLabels_mono (A : PacketTuple C s) (p : PacketPolynomial s)
    {L R : PacketRequest m n k b} (h : L.labels ⊆ R.labels) :
    polySourceLabels A p L ⊆ polySourceLabels A p R :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

theorem polySourceTransitions_mono (A : PacketTuple C s) (p : PacketPolynomial s)
    {L R : PacketRequest m n k b} (h : ∀ t ∈ L.transitions, t ∈ R.transitions) :
    ∀ t ∈ polySourceTransitions A p L, t ∈ polySourceTransitions A p R := by
  intro t ht
  obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
  exact List.mem_flatMap.mpr ⟨u, h u hu, ht⟩

theorem polySourceTransitionLabels_mono (A : PacketTuple C s) (p : PacketPolynomial s)
    {L R : PacketRequest m n k b} (h : ∀ t ∈ L.transitions, t ∈ R.transitions) :
    polySourceTransitionLabels A p L ⊆ polySourceTransitionLabels A p R := by
  classical
  intro x hx
  simp only [polySourceTransitionLabels, Finset.mem_biUnion, List.mem_toFinset] at hx ⊢
  obtain ⟨t, ht, rest⟩ := hx
  exact ⟨t, h t ht, rest⟩

theorem polySourceDomainUses_mono (A : PacketTuple C s) (p : PacketPolynomial s)
    {us vs : List (PacketDomainUse m)} (h : ∀ u ∈ us, u ∈ vs) :
    ∀ u ∈ polySourceDomainUses A p us, u ∈ polySourceDomainUses A p vs := by
  intro u hu
  obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp hu
  exact List.mem_flatMap.mpr ⟨v, h v hv, hu⟩

theorem polyOrdinarySourceRequest_raiseSideWeight (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) (W : ℝ) :
    polyOrdinarySourceRequest A p (R.raiseSideWeight W) =
      (polyOrdinarySourceRequest A p R).raiseSideWeight W := rfl

theorem polyOrdinarySourceRequest_refines_mono (A : PacketTuple C s) (p : PacketPolynomial s)
    {L R : PacketRequest m n k b} (h : L.Refines R) :
    (polyOrdinarySourceRequest A p L).Refines (polyOrdinarySourceRequest A p R) := by
  rcases h with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hT, hb, hs, hg, hreq⟩
  have hroom := polyOrdinarySourceRoom_mono A p hs hg (polySourceDomains_mono A p hl hu ht)
  refine ⟨?_, hj, hd, ?_, hw, he, ?_, hn, hjet, hT, hb, hroom.1, hroom.2, ?_⟩
  · exact Finset.union_subset_union hl (polySourceLabels_mono A p hl)
  · intro v hv
    rcases List.mem_append.mp hv with explicit | transitionUse
    · apply List.mem_append_left
      rcases List.mem_append.mp explicit with literal | mappedBand
      · apply List.mem_append_left
        rcases List.mem_append.mp literal with original | mappedUse
        · exact List.mem_append_left _ (hu v original)
        · exact List.mem_append_right _ (polySourceDomainUses_mono A p hu v mappedUse)
      · have bandUses : ∀ u ∈ L.mainBandUses, u ∈ R.mainBandUses := by
          intro u requested
          obtain ⟨x, announced, original⟩ := List.mem_flatMap.mp requested
          exact List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr
            (hl (Finset.mem_toList.mp announced)), original⟩
        exact List.mem_append_right _ (polySourceDomainUses_mono A p bandUses v mappedBand)
    · obtain ⟨t, original, used⟩ := List.mem_flatMap.mp transitionUse
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht t original, used⟩)
  · intro t htt
    rcases List.mem_append.mp htt with htt | htt
    · exact List.mem_append_left _ (ht t htt)
    · exact List.mem_append_right _ (polySourceTransitions_mono A p ht t htt)
  · intro U hU
    rcases List.mem_append.mp hU with hU | hU
    · exact List.mem_append_left _ (hreq U hU)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hU
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨x, polyRecursiveTerminalLeaves_mono A p ht x hx, rfl⟩)

theorem polyOrdinarySourceRequest_growthExtension (A : PacketTuple C s) (p : PacketPolynomial s)
    {L R : PacketRequest m n k b} (h : L.GrowthExtension R) :
    (polyOrdinarySourceRequest A p L).GrowthExtension (polyOrdinarySourceRequest A p R) :=
  ⟨polyOrdinarySourceRequest_refines_mono A p h.refines, h.retainedJoins, h.derivatives,
    h.maximumJoinEpsilon, h.normalizations, h.jetOrder, h.taylorOrder, h.backstep,
    h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant⟩

/-- The rooms on which a polynomial raw label is evaluated: the room of its own
band for a band label, the union of the band rooms for a leaf label. -/
def polyLabelRoom {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (sign : Bool) (α : PacketLabel m) : Set ℂ :=
  if h : α.1.val < m then (T.geometry.room sign ⟨α.1.val, h⟩).domain
  else ⋃ j, (T.geometry.room sign j).domain

theorem polyLabelRoom_open {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (sign : Bool) (α : PacketLabel m) : IsOpen (polyLabelRoom T sign α) := by
  unfold polyLabelRoom
  split
  · exact (T.geometry.room sign _).domain_open
  · exact isOpen_iUnion fun j => (T.geometry.room sign j).domain_open

theorem mem_polyLabelRoom_band {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (sign : Bool) (j : Fin m) (α : Space j.val) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) :
    z ∈ polyLabelRoom T sign ⟨j.castSucc, α⟩ := by
  unfold polyLabelRoom
  rw [dif_pos (show (⟨j.castSucc, α⟩ : PacketLabel m).1.val < m from j.isLt)]
  exact hz

theorem polyLabelRoom_band {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (sign : Bool) (j : Fin m) (α : Space j.val) :
    polyLabelRoom T sign ⟨j.castSucc, α⟩ = (T.geometry.room sign j).domain := by
  unfold polyLabelRoom
  rw [dif_pos (show (⟨j.castSucc, α⟩ : PacketLabel m).1.val < m from j.isLt)]
  rfl

/-- A requested use of a raw label lies in the rooms of the label. -/
theorem polyUse_labelRoom {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (u : PacketDomainUse m) (z : ℂ)
    (hvalid : u.owner.val = u.label.1.val ∨
      (u.owner.val + 1 = u.label.1.val ∧ u.region = .fringe) ∨ u.label.1.val = m)
    (hz : z ∈ match u.region with
      | .band => (T.geometry.room u.sign u.owner).domain
      | .collar => (T.geometry.room u.sign u.owner).collar
      | .fringe => (T.geometry.room u.sign u.owner).fringe) :
    z ∈ polyLabelRoom T u.sign u.label := by
  have hzroom := polyTestRegionDomain T u z hz
  unfold polyLabelRoom
  split
  · rename_i h
    rcases hvalid with h1 | ⟨h2, hreg⟩ | h3
    · have he : (⟨u.label.1.val, h⟩ : Fin m) = u.owner := Fin.ext h1.symm
      rw [he]
      exact hzroom
    · have hfr : z ∈ (T.geometry.room u.sign u.owner).fringe := by
        simpa only [hreg] using hz
      have he : (⟨u.owner.val + 1, h2 ▸ h⟩ : Fin m) = ⟨u.label.1.val, h⟩ := Fin.ext h2
      rw [← he]
      exact T.geometry.fringe_overlap u.sign u.owner (h2 ▸ h) hfr
    · omega
  · exact Set.mem_iUnion.mpr ⟨u.owner, hzroom⟩

/-- Covered domain for a raw label of `polyOrdinaryTerminalCore A p`.
Source: 04-calculus.tex:95–109,245–313. -/
def polyOrdinaryCoveredDomain (A : PacketTuple C s) (p : PacketPolynomial s)
    {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (depthLift : Bool → Fin (m + 1) → Tag) (sign : Bool) (α : PacketLabel m) : Set ℂ :=
  {z | z ∈ (T.ordinary.domain ∩ T.path.domain) ∩ polyLabelRoom T sign α ∧
    Nonempty (RepresentativeAt ((polyOrdinaryTerminalCore A p).raw sign α)
      (depthLift sign α.1) (T.input z))}

theorem polyOrdinaryCoveredDomain_open (A : PacketTuple C s) (p : PacketPolynomial s)
    {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (depthLift : Bool → Fin (m + 1) → Tag) (sign : Bool) (α : PacketLabel m) :
    IsOpen (polyOrdinaryCoveredDomain A p T depthLift sign α) :=
  sourceCoverageDomain_open ((polyOrdinaryTerminalCore A p).raw sign α)
    ((T.ordinary.domain ∩ T.path.domain) ∩ polyLabelRoom T sign α)
    ((T.ordinary.domain_open.inter T.path.domain_open).inter (polyLabelRoom_open T sign α))
    T.input (T.input_continuousOn.mono fun _ hz => hz.1) (depthLift sign α.1)

theorem polyOrdinaryCoveredDomain_continuous (A : PacketTuple C s) (p : PacketPolynomial s)
    {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (depthLift : Bool → Fin (m + 1) → Tag) (sign : Bool) (α : PacketLabel m) :
    ContinuousOn T.input (polyOrdinaryCoveredDomain A p T depthLift sign α) :=
  T.input_continuousOn.mono fun _ hz => hz.1.1

private theorem packetLabel_eq_leaf (α : PacketLabel m) (h : α.1.val = m) :
    α = PacketLabel.leaf m (castLeaf α h) := by
  rcases α with ⟨d, c⟩
  have hd : d = Fin.last m := Fin.ext h
  subst hd
  rfl

private theorem raw_lift_of_ne_last (A : PacketTuple C s)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (source : ∀ i, PacketEvaluation (A.core i) T)
    (depthLift : Bool → Fin (m + 1) → Tag)
    (hbandLift : ∀ i sign (j : Fin m), (source i).lift sign j = depthLift sign j.castSucc)
    (i : Fin s) (sign : Bool) (d : Fin (m + 1)) (hd : d.val ≠ m) (β : Space d.val) :
    ((source i).raw sign ⟨d, β⟩).lift = depthLift sign d := by
  revert β hd
  refine Fin.lastCases ?_ (fun j => ?_) d
  · intro hd _
    exact (hd rfl).elim
  · intro _ β
    rw [(source i).raw_lift sign j β, hbandLift i sign j]

/-- A raw label and each of its input prefixes are used at the same
point of the original request, with the same owner in the fringe case.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,245–313. -/
theorem polyPrefixDemand (A : PacketTuple C s) (p : PacketPolynomial s)
    {R W : PacketRequest m n k b} {T : PacketTest F n b W}
    {sign : Bool} {α : PacketLabel m} {z : ℂ} (use : T.MainDemandAt R sign α z)
    (β : Space α.1.val) (hβ : β ∈ polyRawSourcePrefixes A sign p α.1 α.2) :
    T.MainDemandAt (polyOrdinarySourceRequest A p R) sign ⟨α.1, β⟩ z := by
  rcases use with ⟨j, v, rfl, hl, hz⟩ | ⟨u, hu, hb, rfl, rfl, ho, hz⟩
  · have hs : (sign, (⟨j.castSucc, β⟩ : PacketLabel m)) ∈ polySourceLabels A p R :=
      Finset.mem_biUnion.mpr ⟨(sign, ⟨j.castSucc, v⟩), hl, Finset.mem_image.mpr ⟨β, hβ, rfl⟩⟩
    exact Or.inl ⟨j, β, rfl, Finset.mem_union_right _ hs, hz⟩
  · let v := { u with label := (⟨u.label.1, β⟩ : PacketLabel m) }
    have hv : v ∈ polySourceDomainUses A p R.domainUses := by
      refine List.mem_flatMap.mpr ⟨u, hu, ?_⟩
      rw [hb]
      exact List.mem_map.mpr ⟨β, Finset.mem_toList.mpr hβ, by simp only [v, hb]⟩
    exact Or.inr ⟨v, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hv)),
      hb, rfl, rfl, ho, hz⟩

/-- At each nonterminal prefix the original operand domains restrict the
polynomial representative. Terminal coefficients use their own ordinary lift.
Source: 04-calculus.tex:95–109,245–313. -/
def polyOperandRegion (A : PacketTuple C s) (p : PacketPolynomial s)
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (source : ∀ i, PacketEvaluation (A.core i) T) (sign : Bool) (α : PacketLabel m) : Set ℂ :=
  if α.1.val = m then Set.univ else
    ⋂ i : Fin s, ⋂ β ∈ polyRawSourcePrefixes A sign p α.1 α.2,
      (source i).domain sign ⟨α.1, β⟩

/-- Only finitely many open input domains are intersected.
Source: 04-calculus.tex:46–77,245–313. -/
theorem polyOperandRegion_open (A : PacketTuple C s) (p : PacketPolynomial s)
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (source : ∀ i, PacketEvaluation (A.core i) T) (sign : Bool) (α : PacketLabel m) :
    IsOpen (polyOperandRegion A p source sign α) := by
  unfold polyOperandRegion
  split
  · exact isOpen_univ
  · exact isOpen_iInter_of_finite fun i => isOpen_biInter_finset fun β _ =>
      (source i).domain_open sign _

/-- Coverage of the original finite preparation supplies this intersection
without any new member-dependent choice.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,245–313. -/
theorem polyOperandRegion_mem (A : PacketTuple C s) (p : PacketPolynomial s)
    {R W : PacketRequest m n k b} {T : PacketTest F n b W}
    (source : ∀ i, PacketEvaluation (A.core i) T)
    {sign : Bool} {α : PacketLabel m} {z : ℂ} (use : T.MainDemandAt R sign α z)
    (reads : ∀ i side label, T.MainDemandAt (polyOrdinarySourceRequest A p R) side label z →
      z ∈ (source i).domain side label) :
    z ∈ polyOperandRegion A p source sign α := by
  unfold polyOperandRegion
  split
  · exact Set.mem_univ _
  · exact Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun β =>
      Set.mem_iInter.mpr fun hβ => reads i _ _ (polyPrefixDemand A p use β hβ)

/-- Membership of a nonterminal polynomial raw gives the particular
input at every prefix in its convolution.
Source: 04-calculus.tex:95–109,245–313. -/
theorem polyOperandRegion_factor (A : PacketTuple C s) (p : PacketPolynomial s)
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (source : ∀ i, PacketEvaluation (A.core i) T)
    {sign : Bool} {j : Fin m} {α : Space j.val} {z : ℂ}
    (hz : z ∈ polyOperandRegion A p source sign ⟨j.castSucc, α⟩)
    (i : Fin s) (β : Space j.val) (hβ : β ∈ polyRawSourcePrefixes A sign p j.castSucc α) :
    z ∈ (source i).domain sign ⟨j.castSucc, β⟩ := by
  unfold polyOperandRegion at hz
  rw [if_neg (show (⟨j.castSucc, α⟩ : PacketLabel m).1.val ≠ m from j.isLt.ne)] at hz
  exact Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hz i) β) hβ

/-- The same backward interval preserves all owner regions when a
polynomial is evaluated on the overlay of a stronger request.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,245–313. -/
theorem mainDemandAt_same_backstep {R O L : PacketRequest m n k b}
    (T : PacketTest F n b O) (h : R.Refines O) (hb : R.backstep = O.backstep)
    {sign : Bool} {α : PacketLabel m} {z : ℂ} (hd : T.MainDemandAt L sign α z) :
    (T.weaken h).MainDemandAt L sign α z :=
  PacketTest.mainDemandAt_mono (fun side j r => by
    cases r <;> simp only [PacketTest.ownerRegion, T.weaken_room_of_backstep h hb] <;> exact Set.Subset.rfl) hd

/-- A demanded polynomial coefficient is defined where its finite list of
operand occurrences is read. At terminal depth the actual ordinary room
pays the coefficient domains of the requested uses.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,245–313. -/
theorem polyOrdinaryOccurrence_of_terminalDomains (A : PacketTuple C s) (p : PacketPolynomial s)
    (W : PacketRequest m n k b) {S Q : PacketRequest m n k b} (h : Q.Refines S)
    (hroomS : S.ordinary.larger ⊆ polyTerminalUsesDomain A p W.domainUses)
    {T : PacketTest F n b S} (E : PacketEvaluation C T)
    (source : ∀ i, PacketEvaluation (A.core i) T)
    (bands : ∀ i, (source i).lift = E.lift) {z : ℂ}
    (reads : ∀ i side label, T.MainDemandAt (polyOrdinarySourceRequest A p W) side label z →
      z ∈ (source i).domain side label)
    {sign : Bool} {α : PacketLabel m} (used : (T.weaken h).MainDemandAt W sign α z) :
    z ∈ polyOrdinaryCoveredDomain A p (T.weaken h)
        (fun side => Fin.lastCases (E.terminalLift side) (fun j => E.lift side j)) sign α ∩
      polyOperandRegion A p source sign α := by
  let D := polyOrdinarySourceRequest A p W
  let depth : Bool → Fin (m + 1) → Tag :=
    fun side => Fin.lastCases (E.terminalLift side) (fun j => E.lift side j)
  have band : ∀ i side (j : Fin m), (source i).lift side j = depth side j.castSucc := by
    intro i side j
    simp [depth, bands i]
  have original := PacketTest.mainDemandAt_mono (T.ownerRegion_weaken_subset h) used
  refine ⟨?_, polyOperandRegion_mem A p source (R := W) original reads⟩
  let U := T.weaken h
  change z ∈ polyOrdinaryCoveredDomain A p U depth sign α
  rcases used with ⟨j, v, rfl, hl, hz⟩ | ⟨u, hu, hb, rfl, rfl, ho, hz⟩
  · have room : z ∈ (U.geometry.room sign j).domain := hz.1
    refine ⟨⟨polyTestBandSource U sign j z room, mem_polyLabelRoom_band U sign j v room⟩, ?_⟩
    change Nonempty (RepresentativeAt (polyOrdinaryTerminalRaw A p sign ⟨j.castSucc, v⟩)
      (depth sign j.castSucc) (T.input z))
    rw [polyOrdinaryTerminalRaw_nonterminal A p sign _ j.isLt.ne]
    apply (polyRawSourceCoverage_iff A p sign ⟨j.castSucc, v⟩ _ _).mp
    apply (polyRawSourceCoverage_iff_prefixes A p sign j.castSucc v _ _).mpr
    intro β hβ i
    have req : (sign, (⟨j.castSucc, β⟩ : PacketLabel m)) ∈ D.labels :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(sign, ⟨j.castSucc, v⟩), hl, Finset.mem_image.mpr ⟨β, hβ, rfl⟩⟩)
    obtain ⟨r, _⟩ := ((source i).raw sign ⟨j.castSucc, β⟩).sample_representative
      (reads i _ _ (Or.inl ⟨j, β, rfl, req, T.ownerRegion_weaken_subset h _ _ _ hz⟩))
    exact ⟨⟨r.representative, r.contains,
      r.same_lift.trans (((source i).raw_lift sign j β).trans (band i sign j))⟩⟩
  · have room := U.ownerRegion_subset_domain u.sign u.owner u.region hz
    have reg : z ∈ (match u.region with
        | .band => (U.geometry.room u.sign u.owner).domain
        | .collar => (U.geometry.room u.sign u.owner).collar
        | .fringe => (U.geometry.room u.sign u.owner).fringe) := by
      cases hreg : u.region <;> rw [hreg] at hz <;> first | exact hz | exact hz.1
    refine ⟨⟨polyTestBandSource U u.sign u.owner z room, polyUse_labelRoom U u z ho reg⟩, ?_⟩
    by_cases hm : u.label.1.val = m
    · rw [packetLabel_eq_leaf u.label hm]
      refine ⟨polyOrdinaryTerminalAt A p u.sign (castLeaf u.label hm) _ (T.input z) ?_⟩
      rw [ordinaryProjection_test_input T z]
      have hroom : T.ordinary.value z ∈ polyTerminalUsesDomain A p W.domainUses :=
        hroomS (T.room_ordinary_range (T.weaken_domain_subset h room)).2
      have huse := polyTerminalUsesDomain_subset_of_mem A p hu hroom
      simpa [polyTerminalUseDomain, hb, dite_eq_left hm] using huse
    · change Nonempty (RepresentativeAt (polyOrdinaryTerminalRaw A p u.sign u.label)
        (depth u.sign u.label.1) (T.input z))
      rw [polyOrdinaryTerminalRaw_nonterminal A p u.sign u.label hm]
      apply (polyRawSourceCoverage_iff A p u.sign u.label _ _).mp
      apply (polyRawSourceCoverage_iff_prefixes A p u.sign u.label.1 u.label.2 _ _).mpr
      intro β hβ i
      let v := { u with label := (⟨u.label.1, β⟩ : PacketLabel m) }
      have hv : v ∈ polySourceDomainUses A p W.domainUses := by
        refine List.mem_flatMap.mpr ⟨u, hu, ?_⟩
        rw [hb]
        exact List.mem_map.mpr ⟨β, Finset.mem_toList.mpr hβ, by simp only [v, hb]⟩
      have hr : v ∈ D.domainUses :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hv))
      have hd : z ∈ (source i).domain u.sign ⟨u.label.1, β⟩ :=
        reads i _ _ (Or.inr ⟨v, hr, hb, rfl, rfl, ho, T.ownerRegion_weaken_subset h _ _ _ hz⟩)
      obtain ⟨r, _⟩ := ((source i).raw u.sign ⟨u.label.1, β⟩).sample_representative hd
      exact ⟨⟨r.representative, r.contains,
        r.same_lift.trans (raw_lift_of_ne_last A source depth band i u.sign u.label.1 hm β)⟩⟩

/-- The fitted initial source room pays every requested terminal use. -/
theorem polyOrdinaryOccurrence (A : PacketTuple C s) (p : PacketPolynomial s)
    (W : PacketRequest m n k b) {S Q : PacketRequest m n k b} (h : Q.Refines S)
    (hroomS : S.ordinary.larger ⊆ (polyOrdinarySourceRoom A p W).larger)
    {T : PacketTest F n b S} (E : PacketEvaluation C T)
    (source : ∀ i, PacketEvaluation (A.core i) T)
    (bands : ∀ i, (source i).lift = E.lift) {z : ℂ}
    (reads : ∀ i side label, T.MainDemandAt (polyOrdinarySourceRequest A p W) side label z →
      z ∈ (source i).domain side label)
    {sign : Bool} {α : PacketLabel m} (used : (T.weaken h).MainDemandAt W sign α z) :
    z ∈ polyOrdinaryCoveredDomain A p (T.weaken h)
        (fun side => Fin.lastCases (E.terminalLift side) (fun j => E.lift side j)) sign α ∩
      polyOperandRegion A p source sign α :=
  polyOrdinaryOccurrence_of_terminalDomains A p W h
    (hroomS.trans (polyOrdinarySourceRoom_larger_subset_terminal A p W)) E source bands reads used

#print axioms polyOrdinaryOccurrence_of_terminalDomains

/-- The same coverage argument applies with the numerical controls of a larger
base request. Only the listed demands and the ordinary room enter the proof.
Source: 04-calculus.tex:95–109,245–313. -/
def polyOrdinaryEvaluationOn
    (A : PacketTuple C s) (p : PacketPolynomial s) (R : PacketRequest m n k b)
    {W S : PacketRequest m n k b} (h : W.Refines S)
    (labels : W.labels ⊆ R.labels) (uses : ∀ v ∈ W.domainUses, v ∈ R.domainUses)
    (sourceLabels : (polyOrdinarySourceRequest A p R).labels ⊆ S.labels)
    (sourceUses : ∀ v ∈ (polyOrdinarySourceRequest A p R).domainUses, v ∈ S.domainUses)
    (room : S.ordinary.larger ⊆ (polyOrdinarySourceRoom A p R).larger)
    (T : PacketTest F n b S) (E : PacketEvaluation C T)
    (source : ∀ i, PacketEvaluation (A.core i) T)
    (bands : ∀ i, (source i).lift = E.lift) :
    PacketEvaluation (polyOrdinaryTerminalCore A p) (T.weaken h) := by
  let TW := T.weaken h
  let EW := E.weaken h
  let depthLift : Bool → Fin (m + 1) → Tag :=
    fun sign => Fin.lastCases (E.terminalLift sign) (fun j => E.lift sign j)
  have hbandLift : ∀ sign (j : Fin m), depthLift sign j.castSucc = EW.lift sign j := by
    intro sign j
    simp [depthLift, EW, PacketEvaluation.weaken]
  have ready : ∀ᶠ u in atTop, E.coverageThreshold.Ready T.path u ∧
      ∀ i, (source i).coverageThreshold.Ready T.path u :=
    E.coverage_ready.and (eventually_all.mpr fun i => (source i).coverage_ready)
  let cut := (eventually_atTop.mp ready).choose
  let H : RateThreshold m := ⟨[(.sinceAnchor, cut - T.path.anchor)]⟩
  have reached : ∀ u, TW.InWindow H u → TW.InWindow EW.coverageThreshold u ∧
      ∀ i, T.InWindow (source i).coverageThreshold u := by
    intro u hu
    have hc := hu.2 _ (List.mem_singleton_self _)
    change cut - T.path.anchor ≤ u - T.path.anchor at hc
    have gates := (eventually_atTop.mp ready).choose_spec u ((sub_le_sub_iff_right _).mp hc)
    exact ⟨⟨hu.1, gates.1⟩, fun i =>
      ⟨(sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 T.workingAnchor).trans hu.1, gates.2 i⟩⟩
  let dom := fun sign α =>
    polyOrdinaryCoveredDomain A p TW depthLift sign α ∩ polyOperandRegion A p source sign α
  have opened : ∀ sign α, IsOpen (dom sign α) :=
    fun sign α => (polyOrdinaryCoveredDomain_open A p TW depthLift sign α).inter
      (polyOperandRegion_open A p source sign α)
  have readAt {z : ℂ} (hw : TW.InWindow H z.re) (i : Fin s) (side : Bool)
      (label : PacketLabel m) (used : T.MainDemandAt (polyOrdinarySourceRequest A p R) side label z) :
      z ∈ (source i).domain side label := by
    apply ((source i).coverAtOfWindow (z := z) ((reached z.re hw).2 i)).1 side label
    rcases used with ⟨j, v, eq, hl, hz⟩ | ⟨u, hu, rest⟩
    · exact Or.inl ⟨j, v, eq, sourceLabels hl, hz⟩
    · exact Or.inr ⟨u, sourceUses u hu, rest⟩
  exact
    { EW with
      domain := dom
      domain_open := opened
      raw := fun sign α =>
        ((polyOrdinaryTerminalCore A p).raw sign α).evaluationOfPointCoverage
          (dom sign α) (opened sign α) TW.input
          ((polyOrdinaryCoveredDomain_continuous A p TW depthLift sign α).mono
            Set.inter_subset_left)
          (depthLift sign α.1) (fun _ hz => hz.1.2)
      coverageThreshold := H
      coverage_ready := by
        filter_upwards [eventually_ge_atTop cut] with u hu
        intro e he
        obtain rfl := List.mem_singleton.mp he
        exact sub_le_sub_right hu T.path.anchor
      requested_band := fun sign j α hl z hz =>
        polyOrdinaryOccurrence A p R h room E source bands (readAt hz.2)
          (Or.inl ⟨j, α, rfl, labels hl, hz.1⟩)
      raw_lift := fun sign j _ => hbandLift sign j
      raw_terminal_lift := fun sign _ => by
        show depthLift sign (Fin.last m) = EW.terminalLift sign
        simp [depthLift, EW, PacketEvaluation.weaken]
      requested_domains := by
        intro v hv
        cases hbg : v.backgroundNode <;> simp only [hbg]
        · exact fun ho z hz =>
            polyOrdinaryOccurrence A p R h room E source bands (readAt hz.2)
              (Or.inr ⟨v, uses v hv, hbg, rfl, rfl, ho, hz.1⟩)
        · intro ho z hz
          exact (EW.coverAtOfWindow (reached z.re hz.2).1).2 v hv _ hbg ho hz.1 }

/-- Evaluation of the ordinary-terminal polynomial packet core from prepared source
evaluations agreeing only on the `m` band lifts.
Source: 04-calculus.tex:95–109,245–313. -/
def polyOrdinaryEvaluationOfPreparedBandSources
    (A : PacketTuple C s) (p : PacketPolynomial s) (R : PacketRequest m n k b)
    (T : PacketTest F n b (polyOrdinarySourceRequest A p R)) (E : PacketEvaluation C T)
    (source : ∀ i, PacketEvaluation (A.core i) T)
    (bands : ∀ i, (source i).lift = E.lift) :
    PacketEvaluation (polyOrdinaryTerminalCore A p)
      (T.weaken (polyOrdinarySourceRequest_refines A p R)) :=
  polyOrdinaryEvaluationOn A p R (polyOrdinarySourceRequest_refines A p R)
    Subset.rfl (fun _ h => h) Subset.rfl (fun _ h => h) Subset.rfl T E source bands

/-- Parent labels of the transitions of a request. -/
def polyTransitionLabels (R : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  (R.transitions.map fun t => (t.sign, (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m))).toFinset

/-- Fringe uses of the children of the minimal source truncation of every
transition of a request, in the output tree. -/
def polyTransitionUses (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  R.transitions.flatMap fun t =>
    (sourcePrefixTruncation (polyOrdinaryTerminalCore A p).tree t.sign t.band
      t.prefixValues t.budget).terms.toList.map fun a =>
        { sign := t.sign, label := PacketLabel.child t.band t.prefixValues a,
          backgroundNode := none, owner := t.band, region := PacketRegion.fringe }

/-- A request together with the parents and the child uses of its transitions,
so that the transition formulas of the output can be evaluated.
Source: 04-calculus.tex:288–313. -/
def polyTransitionClosure (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with
    labels := R.labels ∪ polyTransitionLabels R
    domainUses := R.domainUses ++ polyTransitionUses A p R }

/-- The selected output closes its transitions with the already announced
parents and children used on the actual fringe. -/
theorem polyTransitionClosure_heldItemsCovered (A : PacketTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b} (kept : HeldItemsCovered R Q) :
    HeldItemsCovered (polyTransitionClosure A p R) (polyTransitionClosure A p Q) := by
  classical
  refine ⟨?_, ?_, kept.normalizations, ?_, kept.earlierTransitions⟩
  · intro j held x asked touch
    rcases Finset.mem_union.mp asked with listed | generated
    · exact Finset.mem_union_left _ (kept.labels j held x listed touch)
    · obtain ⟨t, transition, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp generated)
      by_cases was : t ∈ R.transitions
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem was))
      · have before : t.band.val ≤ j.val + 1 := touch.resolve_right (Nat.ne_of_lt t.band.isLt)
        exact Finset.mem_union_left _ (kept.transitions j held t transition before was)
  · intro j held u asked touch
    rcases List.mem_append.mp asked with literal | generated
    · exact List.mem_append_left _ (kept.uses j held u literal touch)
    · obtain ⟨t, transition, hchild⟩ := List.mem_flatMap.mp generated
      obtain ⟨a, term, rfl⟩ := List.mem_map.mp hchild
      have before : t.band ≤ j := touch.resolve_right (fun h => by cases h.2)
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,
        kept.earlierTransitions j held t transition before, List.mem_map_of_mem term⟩)
  · intro j held t asked before fresh
    exact Finset.mem_union_left _ (kept.transitions j held t asked before fresh)

#print axioms polyTransitionClosure_heldItemsCovered

theorem polyTransitionClosure_refines (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : R.Refines (polyTransitionClosure A p R) :=
  ⟨Finset.subset_union_left, Subset.rfl, Subset.rfl, fun _ hu => List.mem_append_left _ hu,
    le_rfl, fun _ => le_rfl, fun _ h => h, Subset.rfl, le_rfl, le_rfl, le_rfl, Subset.rfl,
    Subset.rfl, fun _ h => h⟩

theorem polyTransitionClosure_controlsSame (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : (polyTransitionClosure A p R).ControlsSame R :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem polyTransitionClosure_raiseSideWeight (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) (W : ℝ) :
    polyTransitionClosure A p (R.raiseSideWeight W) =
      (polyTransitionClosure A p R).raiseSideWeight W := rfl

theorem polyTransitionClosure_growthExtension (A : PacketTuple C s) (p : PacketPolynomial s)
    {L R : PacketRequest m n k b} (h : L.GrowthExtension R) :
    (polyTransitionClosure A p L).GrowthExtension (polyTransitionClosure A p R) := by
  have href := h.refines
  rcases href with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hT, hb, hs, hg, hreq⟩
  refine ⟨⟨?_, hj, hd, ?_, hw, he, ht, hn, hjet, hT, hb, hs, hg, hreq⟩,
    h.retainedJoins, h.derivatives, h.maximumJoinEpsilon, h.normalizations, h.jetOrder,
    h.taylorOrder, h.backstep, h.angularBufferPowers, h.safeIntervalLength,
    h.collarWindowConstant⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_union_left _ (hl ha)
    · obtain ⟨t, htm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem (ht t htm)))
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact List.mem_append_left _ (hu v hv)
    · obtain ⟨t, htm, hv⟩ := List.mem_flatMap.mp hv
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht t htm, hv⟩)

/-- Evaluation of the ordinary-terminal polynomial packet core directly from a
source packet tuple, without any extra terminal tag hypothesis.
Source: 04-calculus.tex:95–109,245–313. -/
def polyOrdinaryEvaluationOfSourceTuple (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b)
    (P : CommonSourcePreparation A (polyOrdinarySourceRequest A.toPacketTuple p R))
    (T : PacketTest F n b P.request) (E : PacketEvaluation C T) :
    PacketEvaluation (polyOrdinaryTerminalCore A.toPacketTuple p)
      (T.weaken ((polyOrdinarySourceRequest_refines A.toPacketTuple p R).trans P.refines)) :=
  polyOrdinaryEvaluationOfPreparedBandSources A.toPacketTuple p R (T.weaken P.refines)
    (E.weaken P.refines)
    (sourceTupleEvaluations A (polyOrdinarySourceRequest A.toPacketTuple p R) P T E)
    (fun i => sourceTupleEvaluations_lifts A
      (polyOrdinarySourceRequest A.toPacketTuple p R) P T E i)

/-- Prepared packet evaluation map for the ordinary-terminal polynomial packet
core, requiring no input terminal tag agreement.
Source: 04-calculus.tex:95–109,245–313. -/
def polyOrdinaryEvaluationMap (A : LooseSourceTuple C s) (p : PacketPolynomial s) :
    PreparedEvaluation C (polyOrdinaryTerminalCore A.toPacketTuple p) where
  prepare R :=
    (commonSourcePreparation A
      (polyOrdinarySourceRequest A.toPacketTuple p (polyTransitionClosure A.toPacketTuple p R))).request
  refines R :=
    (polyTransitionClosure_refines A.toPacketTuple p R).trans
      ((polyOrdinarySourceRequest_refines A.toPacketTuple p
        (polyTransitionClosure A.toPacketTuple p R)).trans
        (commonSourcePreparation A (polyOrdinarySourceRequest A.toPacketTuple p
          (polyTransitionClosure A.toPacketTuple p R))).refines)
  evaluate R T E :=
    (polyOrdinaryEvaluationOfSourceTuple A p (polyTransitionClosure A.toPacketTuple p R)
      (commonSourcePreparation A (polyOrdinarySourceRequest A.toPacketTuple p
        (polyTransitionClosure A.toPacketTuple p R))) T E).weaken
      (polyTransitionClosure_refines A.toPacketTuple p R)
  lifts R T E := by
    rfl
  terminal_lifts R T E := by
    rfl
  evaluateOn R O hPO T E := by
    let Rc := polyTransitionClosure A.toPacketTuple p R
    let S := polyOrdinarySourceRequest A.toPacketTuple p Rc
    let P := commonSourcePreparation A S
    have hSO : S.Refines O := P.refines.trans hPO
    have hOS := PacketRequest.overlay_refines_right hSO
    have hc : R.Refines Rc := polyTransitionClosure_refines A.toPacketTuple p R
    have hs : R.Refines S := hc.trans (polyOrdinarySourceRequest_refines A.toPacketTuple p Rc)
    exact polyOrdinaryEvaluationOn A.toPacketTuple p Rc (PacketRequest.overlay_mono_left O hs)
      hc.1 hc.2.2.2.1 Subset.rfl (fun _ h => h) hSO.2.2.2.2.2.2.2.2.2.2.2.2.1
      (T.weaken hOS) (E.weaken hOS)
      (fun i => (A.evaluationMap i).evaluateOn S O ((P.source i).trans hPO) T E)
      (fun i => (A.evaluationMap i).evaluateOn_lift S O ((P.source i).trans hPO) T E)
  evaluateOn_lift := fun _ _ _ _ _ => rfl
  evaluateOn_terminalLift := fun _ _ _ _ _ => rfl
  controlsLoose R :=
    (commonSourcePreparation A (polyOrdinarySourceRequest A.toPacketTuple p
      (polyTransitionClosure A.toPacketTuple p R))).controlsLoose.trans
      (.of_controlsSame ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- An ordinary terminal representative of `polyOrdinaryTerminalCore A p` can
take any retained tag without changing its domain or its independent jets.
Source: 04-calculus.tex:90–109,245–313. -/
def polyOrdinaryLeafEvaluationWithLift (A : PacketTuple C s) (p : PacketPolynomial s)
    (sign : Bool) (α : PacketLabel m) (h : α.1.val = m)
    {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (E : LiftedEvaluation ((polyOrdinaryTerminalCore A p).raw sign α) D input)
    (L : Tag) :
    LiftedEvaluation ((polyOrdinaryTerminalCore A p).raw sign α) D input where
  lift := L
  jet := E.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hopen, hzW, _, hlocal⟩ := E.locally_represented z hz
    have hraw : (polyOrdinaryTerminalCore A p).raw sign α =
        ordinaryLifted Tag k (polyTerminalCoefficient A p sign (castLeaf α h)) := by
      change polyOrdinaryTerminalRaw A p sign α = _
      exact dif_pos h
    have hrep : ∀ r : ((polyOrdinaryTerminalCore A p).raw sign α).Representative,
        ∃ s : ((polyOrdinaryTerminalCore A p).raw sign α).Representative,
          ((polyOrdinaryTerminalCore A p).raw sign α).tag s = L ∧
          ((polyOrdinaryTerminalCore A p).raw sign α).domain s =
            ((polyOrdinaryTerminalCore A p).raw sign α).domain r ∧
          ((polyOrdinaryTerminalCore A p).raw sign α).value s =
            ((polyOrdinaryTerminalCore A p).raw sign α).value r := by
      rw [hraw]
      intro _
      exact ⟨L, rfl, rfl, rfl⟩
    obtain ⟨s, htag, hdomain, hvalue⟩ := hrep r
    refine ⟨W, s, hopen, hzW, htag, ?_⟩
    intro w hw
    rw [hdomain, hvalue]
    exact hlocal w hw

/-- Replace only terminal tags of a `polyOrdinaryTerminalCore A p` evaluation;
all band lifts and all source jets are retained.
Source: 04-calculus.tex:90–109,245–313. -/
def polyOrdinaryEvaluationWithTerminalLifts (A : PacketTuple C s) (p : PacketPolynomial s)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (polyOrdinaryTerminalCore A p) T)
    (L : Bool → PacketLabel m → Tag)
    (hterminal : ∀ sign (ν : Space m), L sign (PacketLabel.leaf m ν) = E.terminalLift sign) :
    PacketEvaluation (polyOrdinaryTerminalCore A p) T :=
  { E with
    raw := fun sign α => if h : α.1.val = m then
      polyOrdinaryLeafEvaluationWithLift A p sign α h (E.raw sign α) (L sign α)
      else E.raw sign α
    raw_lift := by
      intro sign j a
      dsimp only
      simp only [Fin.val_castSucc, dif_neg (Nat.ne_of_lt j.isLt)]
      exact E.raw_lift sign j a
    raw_terminal_lift := by
      intro sign ν
      have hm : (PacketLabel.leaf m ν).1.val = m := Fin.val_last m
      simp only [dif_pos hm]
      exact hterminal sign ν }

/-- The chosen terminal lift is retained literally.
Source: 04-calculus.tex:90–109,245–313. -/
theorem polyOrdinaryEvaluationWithTerminalLifts_leaf (A : PacketTuple C s) (p : PacketPolynomial s)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (polyOrdinaryTerminalCore A p) T)
    (L : Bool → PacketLabel m → Tag)
    (hterminal : ∀ sign (ν : Space m), L sign (PacketLabel.leaf m ν) = E.terminalLift sign)
    (sign : Bool) (α : PacketLabel m)
    (h : α.1.val = m) :
    ((polyOrdinaryEvaluationWithTerminalLifts A p E L hterminal).raw sign α).lift = L sign α := by
  simp only [polyOrdinaryEvaluationWithTerminalLifts, h, dite_true]
  rfl

/-- Bounds after retaining terminal tags give a response to the original
seed: the band's lifts and cutoff evaluations have not changed.
Source: 04-calculus.tex:245–313. -/
def polyOrdinaryResponseWithTerminalLifts (A : PacketTuple C s) (p : PacketPolynomial s)
    {R : PacketRequest m n k b} {ι : Type} (Atests : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation (polyOrdinaryTerminalCore A p) (Atests.test i))
    (L : ι → Bool → PacketLabel m → Tag)
    (hterminal : ∀ i sign (ν : Space m), L i sign (PacketLabel.leaf m ν) = (E i).terminalLift sign)
    (B : DifferentiatedPacketBounds Atests
      (fun i => polyOrdinaryEvaluationWithTerminalLifts A p (E i) (L i) (hterminal i))) :
    PacketResponse Atests E :=
  { sourceResponseOfBounds B with
    cutoff_overlap := fun _ _ _ _ _ _ => rfl
    lifts := fun _ _ _ => rfl }

/-- Compatible enlargement for `polyOrdinaryTerminalCore A p` from
differentiated bounds on the terminal-lift-retained evaluation.
Source: 04-calculus.tex:245–313. -/
theorem polyOrdinaryCompatibleExtensionOfBounds (A : PacketTuple C s) (p : PacketPolynomial s)
    {R R' : PacketRequest m n k b} {ι : Type}
    (Atests : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation (polyOrdinaryTerminalCore A p) (Atests.test i))
    (Atests' : ControlledPacketTests F b R' ι)
    (E' : ∀ i, PacketEvaluation (polyOrdinaryTerminalCore A p) (Atests'.test i))
    (hl : ∀ i sign j, (E i).lift sign j = (E' i).lift sign j)
    (ht : ∀ i, (E i).terminalLift = (E' i).terminalLift)
    (hj : ∀ i sign j, j ∈ R.retainedJoins →
      (Atests'.test i).geometry.epsilon j = (Atests.test i).geometry.epsilon j ∧
      (∀ u, ((Atests'.test i).geometry.room sign j).start < u →
        ((Atests.test i).geometry.room sign j).start < u →
        ((Atests'.test i).geometry.room sign j).good u =
          ((Atests.test i).geometry.room sign j).good u) ∧
      ((Atests'.test i).geometry.room sign j).collar ⊆
        ((Atests.test i).geometry.room sign j).collar)
    (B : DifferentiatedPacketBounds Atests'
      (fun i => polyOrdinaryEvaluationWithTerminalLifts A p (E' i)
        (fun sign α => ((E i).raw sign α).lift)
        (fun sign ν => ((E i).raw_terminal_lift sign ν).trans (congrFun (ht i) sign)))) :
    Nonempty (CompatiblePacketEnlargement Atests E Atests' E') := by
  let hresp : PacketResponse Atests' E' :=
    polyOrdinaryResponseWithTerminalLifts A p Atests' E'
      (fun i sign α => ((E i).raw sign α).lift)
      (fun i sign ν => ((E i).raw_terminal_lift sign ν).trans (congrFun (ht i) sign)) B
  refine ⟨hresp, ?_, ?_, ?_⟩
  · intro i sign α hmem
    clear hmem
    rcases α with ⟨d, a⟩
    revert a
    refine Fin.lastCases ?_ (fun j => ?_) d
    · intro a
      exact polyOrdinaryEvaluationWithTerminalLifts_leaf A p (E' i)
        (fun sign α => ((E i).raw sign α).lift)
        (fun sign ν => ((E i).raw_terminal_lift sign ν).trans (congrFun (ht i) sign))
        sign ⟨Fin.last m, a⟩ rfl
    · intro a
      rw [(hresp.evaluation i).raw_lift sign j a, (E i).raw_lift sign j a]
      exact (hl i sign j).symm
  · intro i sign j hjmem
    exact ⟨(hj i sign j hjmem).1, (hj i sign j hjmem).2.1⟩
  · intro i sign j hjmem
    exact (hj i sign j hjmem).2.2

/-- Working ordinary room for `polyOrdinaryTerminalCore A p`, shrunk inside
both the legacy working ordinary room and all finite terminal coefficient
domains of `polyPlanAllUses A p D R`.
Source: 04-calculus.tex:95–109,245–313. -/
def polyOrdinaryWorkingRoom (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) : OrdinaryRoom n b :=
  ((polyWorkingOrdinary A D R).bounded_refinement_within
    (polyTerminalUsesDomain A p (polyPlanAllUses A p D R))
    (polyTerminalUsesDomain_open A p (polyPlanAllUses A p D R))
    (contains_germ_polyTerminalUsesDomain A p (polyPlanAllUses A p D R))).choose

theorem polyOrdinaryWorkingRoom_larger_subset_working
    (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) :
    (polyOrdinaryWorkingRoom A p D R).larger ⊆ (polyWorkingOrdinary A D R).smaller :=
  ((polyWorkingOrdinary A D R).bounded_refinement_within
    (polyTerminalUsesDomain A p (polyPlanAllUses A p D R))
    (polyTerminalUsesDomain_open A p (polyPlanAllUses A p D R))
    (contains_germ_polyTerminalUsesDomain A p (polyPlanAllUses A p D R))).choose_spec.1

theorem polyOrdinaryWorkingRoom_larger_subset_terminal
    (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) :
    (polyOrdinaryWorkingRoom A p D R).larger ⊆
      polyTerminalUsesDomain A p (polyPlanAllUses A p D R) :=
  ((polyWorkingOrdinary A D R).bounded_refinement_within
    (polyTerminalUsesDomain A p (polyPlanAllUses A p D R))
    (polyTerminalUsesDomain_open A p (polyPlanAllUses A p D R))
    (contains_germ_polyTerminalUsesDomain A p (polyPlanAllUses A p D R))).choose_spec.2.1

/-- Working request for `polyOrdinaryTerminalCore A p`: identical to
`(polyPlan A p D R).working` except that its ordinary room is shrunk inside
all finite terminal coefficient domains of `polyPlanAllUses A p D R`.
Source: 04-calculus.tex:95–109,245–313. -/
def polyOrdinaryWorking (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { (polyPlan A p D R).working with
    ordinary := polyOrdinaryWorkingRoom A p D R }

theorem polyOrdinaryWorking_refines_polyPlan (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) :
    (polyPlan A p D R).working.Refines (polyOrdinaryWorking A p D R) := by
  have hsmall : (polyOrdinaryWorkingRoom A p D R).smaller ⊆
      (polyOrdinaryWorkingRoom A p D R).larger :=
    OrdinaryRoom.smaller_subset_larger _
  have hwork : (polyWorkingOrdinary A D R).smaller ⊆
      (polyWorkingOrdinary A D R).larger :=
    OrdinaryRoom.smaller_subset_larger _
  refine ⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_rfl,
    fun _ => le_rfl, fun _ h => h, Subset.rfl, le_rfl, le_rfl, le_rfl, ?_, ?_, fun _ h => h⟩
  · exact hsmall.trans (polyOrdinaryWorkingRoom_larger_subset_working A p D R)
  · exact (polyOrdinaryWorkingRoom_larger_subset_working A p D R).trans hwork

/-- Planned packet request for `polyOrdinaryTerminalCore A p`.
Source: 04-calculus.tex:245–313. -/
def polyOrdinaryPlan (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) :
    PlannedPacketRequest (polyOrdinaryTerminalCore A p) R where
  working := polyOrdinaryWorking A p D R
  refines := (polyPlan A p D R).refines.trans (polyOrdinaryWorking_refines_polyPlan A p D R)
  comparisons := (polyPlan A p D R).comparisons
  comparisons_clockFree := (polyPlan A p D R).comparisons_clockFree
  buffer_requests := (polyPlan A p D R).buffer_requests
  safe_interval := (polyPlan A p D R).safe_interval
  collar_window := (polyPlan A p D R).collar_window
  truncation := (polyPlan A p D R).truncation
  truncation_terms := (polyPlan A p D R).truncation_terms
  child_use := (polyPlan A p D R).child_use
  backgroundTruncation := (polyPlan A p D R).backgroundTruncation
  backgroundTruncation_terms := (polyPlan A p D R).backgroundTruncation_terms
  background_child_use := (polyPlan A p D R).background_child_use

theorem polyOrdinaryPlanRefinesInput (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) (i : Fin s) :
    ((A.data i).plan R).working.Refines (polyOrdinaryPlan A p D R).working :=
  (polyPlanRefinesInput A p D R i).trans (polyOrdinaryWorking_refines_polyPlan A p D R)

theorem polyOrdinaryPlanRefinesAmbient (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) :
    (D.plan R).working.Refines (polyOrdinaryPlan A p D R).working :=
  (polyPlanRefinesAmbient A p D R).trans (polyOrdinaryWorking_refines_polyPlan A p D R)

/-- Regime witness for `polyOrdinaryTerminalCore A p`, inherited from `polyRegime`.
Source: 04-calculus.tex:245–313. -/
def polyOrdinaryRegime (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) : PacketRegimeWitness (polyOrdinaryTerminalCore A p) where
  point := (polyRegime A p D).point
  admissible := (polyRegime A p D).admissible
  ordinary_converges := (polyRegime A p D).ordinary_converges
  flag := (polyRegime A p D).flag
  flag_saturated := (polyRegime A p D).flag_saturated
  flag_scale := (polyRegime A p D).flag_scale
  flag_background := (polyRegime A p D).flag_background

/-- Ordinary room membership for `polyOrdinaryPlan`.
Source: 04-calculus.tex:245–313. -/
theorem polyOrdinaryPlan_ordinaryRoom (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) (t : Space n)
    (ht : (fun j => (t j : ℂ)) ∈ (polyOrdinaryPlan A p D R).working.ordinary.larger) :
    t ∈ (polyOrdinaryTerminalCore A p).ordinaryDomain := by
  apply polyOrdinaryRoom A p D R t
  exact (polyOrdinaryWorkingRoom_larger_subset_working A p D R).trans
    (OrdinaryRoom.smaller_subset_larger _) ht

/-- Coherence for `polyOrdinaryTerminalCore A p` and `polyOrdinaryPlan A p D`.
Source: 04-calculus.tex:223–231,245–313. -/
theorem polyOrdinaryCoherence (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) :
    PacketCoherence (polyOrdinaryTerminalCore A p) (polyCoherenceOrder A p D)
      (polyOrdinaryPlan A p D) := by
  refine ⟨fun R R' ι ι' Atests Atests' E E' _ _ => ?_,
    fun R R' ι ι' Atests Atests' E E' _ _ => ?_⟩
  refine ⟨⟨[]⟩, ⟨[]⟩, (fun _ h => by cases h), (fun _ h => by cases h),
    fun i i' z a _ _ _ _ hjet hlift _ _ _ _ r r' => ?_⟩
  have htag : (a.evaluation (E i)).lift = (a.evaluation (E' i')).lift := hlift
  have hinput : (Atests.test i).input z = (Atests'.test i').input z := by
    simp only [PacketTest.input, hjet.1, hjet.2.1]
  revert r'
  rw [← htag, ← hinput]
  intro r'
  exact RepresentativeAt.same_germ r r'
  -- The flag atoms: the same argument.
  refine ⟨⟨[]⟩, ⟨[]⟩, (fun _ h => by cases h), (fun _ h => by cases h),
    fun i i' z a _ _ _ _ hjet hlift _ _ _ _ r r' => ?_⟩
  have htag : (a.evaluation (E i)).lift = (a.evaluation (E' i')).lift := hlift
  have hinput : (Atests.test i).input z = (Atests'.test i').input z := by
    simp only [PacketTest.input, hjet.1, hjet.2.1]
  revert r'
  rw [← htag, ← hinput]
  intro r'
  exact RepresentativeAt.same_germ r r'

/-- Central operation for `polyOrdinaryTerminalCore A p`.
Source: 04-calculus.tex:245–313. -/
def polyOrdinaryCentralOperation (A : PacketTuple C s) (p : PacketPolynomial s) :
    PacketCentralOperation A (polyOrdinaryTerminalCore A p) p.eval where
  restriction :=
    { backgroundAtlas := rfl
      background := rfl
      logarithm := rfl
      lift := rfl
      real_subset := polyRealDomain_subset A
      cofinal := polyRestrictionCofinal A }
  input_room := (polyPacketCentralOperation A p).input_room
  local_identity := (polyPacketCentralOperation A p).local_identity
  real_identity := (polyPacketCentralOperation A p).real_identity

theorem polyOrdinaryTerminalCore_free_domain (A : PacketTuple C s) (p : PacketPolynomial s) :
    (polyOrdinaryTerminalCore A p).freeDomain = C.freeDomain := rfl

theorem polyOrdinaryTerminalCore_formal (A : PacketTuple C s) (p : PacketPolynomial s)
    (sign : Bool) :
    ((polyOrdinaryTerminalCore A p).tree.array sign).toHahnSeries =
      p.series (fun i => (A.core i).tree.array sign) :=
  polyPacketCore_formal A p sign

/-- Control-preserving working request for `polyOrdinaryTerminalCore A p`:
extends `R` with the fixed zero items of the core, the completed polynomial
labels, domain uses, transitions, and shrunk ordinary room while preserving all
numerical and order controls of `R`. A later zero output prefix can split into
nonzero prefixes of the factors, so the zeros are chosen here.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–313. -/
def polyControlWorking (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with
    labels := polyPlanWorkingLabels A p D (withZeros C R) ∪
      ((polyPlanTransitions A D (withZeros C R)).map fun t =>
        (t.sign, (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m))).toFinset
    domainUses := polyPlanAllUses A p D (withZeros C R)
    transitions := polyPlanTransitions A D (withZeros C R)
    ordinary := polyOrdinaryWorkingRoom A p D (withZeros C R) }

theorem polyControlWorking_controlsSame (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) :
    (polyControlWorking A p D R).ControlsSame R :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem polyControlWorking_refines (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) :
    R.Refines (polyControlWorking A p D R) := by
  rcases (withZeros_refines C R).trans (polyOrdinaryPlan A p D (withZeros C R)).refines with
    ⟨hl, _, _, hu, _, _, ht, _, _, _, _, hs, hg, _⟩
  exact ⟨hl.trans Finset.subset_union_left, Subset.rfl, Subset.rfl, hu, le_rfl, fun _ => le_rfl,
    ht, Subset.rfl, le_rfl, le_rfl, le_rfl, hs, hg, fun _ h => h⟩

/-- The polynomial control request lists the fixed zero items of the core. -/
theorem listsFixedZeros_polyControlWorking (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) :
    ListsFixedZeros C (polyControlWorking A p D R) := by
  have zeros := listsFixedZeros_withZeros C R
  rcases (polyOrdinaryPlan A p D (withZeros C R)).refines with ⟨labels, _, _, uses, _⟩
  exact ⟨(zeros.1.trans labels).trans Finset.subset_union_left, fun u fixed => uses u (zeros.2 u fixed)⟩

/-- Control-preserving pre-plan for `polyOrdinaryTerminalCore A p`, suitable
for `PlannedPacketRequest.ofOverlay` and `PlannedPacketRequest.ofOverlay_availability`. -/
def polyControlPlan (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) :
    PlannedPacketRequest (polyOrdinaryTerminalCore A p) R where
  working := polyControlWorking A p D R
  refines := polyControlWorking_refines A p D R
  comparisons := (polyPlan A p D (withZeros C R)).comparisons
  comparisons_clockFree := (polyPlan A p D (withZeros C R)).comparisons_clockFree
  buffer_requests := fun _ hp => hp
  safe_interval := le_rfl
  collar_window := le_rfl
  truncation := (polyPlan A p D (withZeros C R)).truncation
  truncation_terms := (polyPlan A p D (withZeros C R)).truncation_terms
  child_use := (polyPlan A p D (withZeros C R)).child_use
  backgroundTruncation := (polyPlan A p D (withZeros C R)).backgroundTruncation
  backgroundTruncation_terms := (polyPlan A p D (withZeros C R)).backgroundTruncation_terms
  background_child_use := (polyPlan A p D (withZeros C R)).background_child_use

theorem polyControlPlan_parent_requested (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (polyControlPlan A p D R).working.transitions) :
    (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈ (polyControlPlan A p D R).working.labels :=
  Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem ht))

theorem polyPrepared_controlsLoose (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C) (R : PacketRequest m n k b) :
    RequestControlsLoose ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working) R :=
  ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).controlsLoose
    (polyControlPlan A p D R).working).trans
      (.of_controlsSame (polyControlWorking_controlsSame A p D R))

/-- With input preparations that keep all controls, the joint preparation keeps
all controls. -/
theorem polyOrdinaryEvaluationMap_controlsSame (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    (hsame : ∀ i (R : PacketRequest m n k b), ((A.evaluationMap i).prepare R).ControlsSame R)
    (R : PacketRequest m n k b) :
    ((polyOrdinaryEvaluationMap A p).prepare R).ControlsSame R :=
  (joinPreparedRequests_controlsSame _ _ fun i => hsame i _).trans
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem polyOrdinaryEvaluationMap_growthExtension (A : LooseSourceTuple C s)
    (p : PacketPolynomial s) (L R : PacketRequest m n k b) (h : L.GrowthExtension R) :
    ((polyOrdinaryEvaluationMap A p).prepare L).GrowthExtension
      ((polyOrdinaryEvaluationMap A p).prepare R) :=
  commonSourcePreparation_growthExtension A
    (polyOrdinarySourceRequest_growthExtension A.toPacketTuple p
      (polyTransitionClosure_growthExtension A.toPacketTuple p h))

theorem polyOrdinaryEvaluationMap_raiseSideWeight (A : LooseSourceTuple C s)
    (p : PacketPolynomial s) (R : PacketRequest m n k b) (W : ℝ) :
    (polyOrdinaryEvaluationMap A p).prepare (R.raiseSideWeight W) =
      ((polyOrdinaryEvaluationMap A p).prepare R).raiseSideWeight W := by
  change (commonSourcePreparation A
    (polyOrdinarySourceRequest A.toPacketTuple p
      (polyTransitionClosure A.toPacketTuple p (R.raiseSideWeight W)))).request = _
  rw [polyTransitionClosure_raiseSideWeight, polyOrdinarySourceRequest_raiseSideWeight]
  exact commonSourcePreparation_raiseSideWeight A _ W

/-- The size of a polynomial: one more than the norms of its constants,
counted with multiplicity through sums and products. -/
def polySize : PacketPolynomial s → ℝ
  | .constant c => ‖c‖ + 1
  | .input _ => 1
  | .add f g => polySize f + polySize g
  | .mul f g => polySize f * polySize g

/-- The degree of a polynomial expression. -/
def polyDegree : PacketPolynomial s → ℕ
  | .constant _ => 0
  | .input _ => 1
  | .add f g => max (polyDegree f) (polyDegree g)
  | .mul f g => polyDegree f + polyDegree g

/-- The longest derivative word of a request. -/
def polyMaxWordLength (R : PacketRequest m n k b) : ℕ := R.derivatives.sup List.length

/-- The growth constant of polynomial raws whose inputs grow at `C_in`, on a
region where the current scale is at least `c`. -/
def polyGrowthConst (A : PacketTuple C s) (p : PacketPolynomial s)
    (L : Finset (Bool × PacketLabel m))
    (W : Finset (List (ComplexDerivativeSlot (n + k)))) (C_in c : ℝ) : ℝ :=
  let Nf : ℝ := (polyRequestMaxFiberCard A p L : ℝ)
  let Ns : ℝ := ((2 ^ (W.sup List.length) : ℕ) : ℝ)
  polyRawLogCoeff₁ (max 0 C_in) Nf Ns p + polyRawLogCoeff₀ (max 0 C_in) 0 Nf Ns p / c

theorem polyGrowthConst_nonneg (A : PacketTuple C s) (p : PacketPolynomial s)
    (L : Finset (Bool × PacketLabel m))
    (W : Finset (List (ComplexDerivativeSlot (n + k)))) (C_in : ℝ) {c : ℝ} (hc : 0 < c) :
    0 ≤ polyGrowthConst A p L W C_in c :=
  add_nonneg (polyRawLogCoeff₁_nonneg _ _ _ (le_max_left _ _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) p)
    (div_nonneg (polyRawLogCoeff₀_nonneg _ _ _ _ le_rfl (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) p) hc.le)

/-- Growth of the input labels prepared for a request, from growth `K` of the
jointly prepared base labels, through the input transports. -/
def polyInputGrowth (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    (L : PacketRequest m n k b) (K : ℝ) : ℝ :=
  |K| + ∑ e, |(A.evaluationMap e).growthTransport
    (polyOrdinarySourceRequest A.toPacketTuple p (polyTransitionClosure A.toPacketTuple p L)) K|

/-- The finite list for polynomial growth and losses consists of the
listed labels and the main domain uses, counted once per key.
Source: 03-separation.tex:91–147 and 04-calculus.tex:245–313,407–429. -/
def polyGrowthLabels (R : PacketRequest m n k b) : Finset (Bool × PacketLabel m) := by
  classical
  exact (displayedFactorKeys R.labels R.domainUses).toFinset

/-- Every label read by the preparation is included in this finite count.
Source: 03-separation.tex:91–147 and 04-calculus.tex:245–313. -/
theorem mem_polyGrowthLabels {R : PacketRequest m n k b} {sign : Bool} {α : PacketLabel m}
    (h : R.RequestedMainLabel sign α) : (sign, α) ∈ polyGrowthLabels R := by
  classical
  exact List.mem_toFinset.mpr (mem_displayedFactorKeys h)

/-- Growth of the polynomial labels of a request from growth `K` of the
prepared base labels: the polynomial growth constant at input growth
`polyInputGrowth`, on points where the scale is at least one, together with
the base constant for the background labels.
Source: 04-calculus.tex:245–313. -/
def polyGrowthTransport (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    (L : PacketRequest m n k b) (K : ℝ) : ℝ :=
  polyGrowthConst A.toPacketTuple p (polyGrowthLabels L) L.derivatives (polyInputGrowth A p L K) 1 + |K| + 1

open Classical in
/-- Growth coefficients evaluated at the actual finite child labels of all
recursive source transitions, rather than only the output parent labels.
Source: 04-calculus.tex:280–309. -/
def polySourceChildGrowth {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) (K : ℝ) : ℝ :=
  ∑ t ∈ R.transitions.toFinset,
    ∑ q ∈ (polyTransitionSources A.toPacketTuple t.sign p t.band
        t.prefixValues t.budget).toFinset,
      |polyGrowthConst A.toPacketTuple q.1
        ((sourcePrefixTruncation (polyRawFamily A.toPacketTuple q.1).tree t.sign
          t.band q.2.1 q.2.2).terms.image fun a =>
            (t.sign, PacketLabel.child t.band q.2.1 a))
        R.derivatives (polyInputGrowth A p R K) 1|

/-- A margin-dependent contribution to the side weight for the source children.
Source: 04-calculus.tex:299–304; 03-separation.tex:142–147. -/
def polyFringeSideNeed {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) (K : ℝ) : ℝ :=
  4 * (polySourceChildGrowth A p R K + 1) / polySourceMargin A.toPacketTuple p R


/-- The side weight absorbing outer-label growth at the finite positive
source-exponent margins, together with the side weights the input transports need.
Source: 04-calculus.tex:288–306; 03-separation.tex:142–147. -/
def polySideNeed (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) (K : ℝ) : ℝ :=
  4 * (polyGrowthTransport A p R K + 1) + |polyFringeSideNeed A p R K| +
    ∑ e, |(A.evaluationMap e).sideNeed
      (polyOrdinarySourceRequest A.toPacketTuple p (polyTransitionClosure A.toPacketTuple p R)) K|

theorem polyInputGrowth_raiseSideWeight (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    (L : PacketRequest m n k b) (W K : ℝ) :
    polyInputGrowth A p (L.raiseSideWeight W) K = polyInputGrowth A p L K := by
  unfold polyInputGrowth
  simp only [polyTransitionClosure_raiseSideWeight, polyOrdinarySourceRequest_raiseSideWeight,
    LooseEvaluationMap.growthTransport_raiseSideWeight]

theorem polyGrowthTransport_raiseSideWeight (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    (L : PacketRequest m n k b) (W K : ℝ) :
    polyGrowthTransport A p (L.raiseSideWeight W) K = polyGrowthTransport A p L K := by
  unfold polyGrowthTransport
  rw [polyInputGrowth_raiseSideWeight]
  rfl

/-- The base request of the polynomial plan: the prepared request with the
side weight absorbing the outer losses at the base growth constant.
Source: 04-calculus.tex:288–306. -/
def polyBaseRequest (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C) (R : PacketRequest m n k b) :
    PacketRequest m n k b :=
  let M := polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p
  let S := (polyControlPlan A p D R).working
  (M.prepare S).raiseSideWeight
    (polySideNeed { A with evaluationMap := evalMap } p S
      (D.uniform_forward_anchors.growthBound (M.prepare S)))

theorem polyPrepared_growthExtension_base (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C) (R : PacketRequest m n k b) :
    ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).GrowthExtension (polyBaseRequest A evalMap p D R) :=
  PacketRequest.growthExtension_raiseSideWeight _ _

/-- Planned packet request for `polyOrdinaryTerminalCore A p` backed by `evalMap`.
Its background truncations are those of the base plan: the base responses use
them, and their terms are source terms, whose child uses the control plan
contains. -/
def polyPreparedPlan (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C) (R : PacketRequest m n k b) :
    PlannedPacketRequest (polyOrdinaryTerminalCore A p) R :=
  let M := polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p
  let P₀ := polyControlPlan A p D R
  let P_C := D.plan (polyBaseRequest A evalMap p D R)
  let h_ref : P₀.working.Refines P_C.working :=
    (M.refines P₀.working).trans
      ((polyPrepared_growthExtension_base A evalMap p D R).refines.trans P_C.refines)
  { overlayBasePlan P₀ P_C h_ref
      (polyPrepared_controlsLoose A evalMap p D R).angularBufferPowers
      (polyPrepared_controlsLoose A evalMap p D R).safeIntervalLength
      (polyPrepared_controlsLoose A evalMap p D R).collarWindowConstant with
    backgroundTruncation := fun l sign j t ht =>
      P_C.backgroundTruncation l sign j t (h_ref.2.2.2.2.2.2.1 t ht)
    backgroundTruncation_terms := fun l sign j t ht =>
      P_C.backgroundTruncation_terms l sign j t (h_ref.2.2.2.2.2.2.1 t ht)
    background_child_use := fun l sign j t ht hmt a ha =>
      P₀.background_child_use l sign j t ht hmt a
        (Hilbert16.OrdinaryPacketPackages.plannedBackgroundTerm_mem_source P_C l sign j t
          (h_ref.2.2.2.2.2.2.1 t ht) hmt
          (P_C.backgroundTruncation_terms l sign j t _ hmt) ha) }

theorem polyPreparedPlan_ordinaryRoom (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C) (R : PacketRequest m n k b) (t : Space n)
    (ht : (fun j => (t j : ℂ)) ∈ (polyPreparedPlan A evalMap p D R).working.ordinary.larger) :
    t ∈ (polyOrdinaryTerminalCore A p).ordinaryDomain := by
  let M := polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p
  let P₀ := polyControlPlan A p D R
  let P_C := D.plan (polyBaseRequest A evalMap p D R)
  have h_ref : P₀.working.Refines P_C.working :=
    (M.refines P₀.working).trans
      ((polyPrepared_growthExtension_base A evalMap p D R).refines.trans P_C.refines)
  rcases h_ref with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h_large, _⟩
  exact polyOrdinaryPlan_ordinaryRoom A p D (withZeros C R) t (h_large (show _ ∈ P_C.working.ordinary.larger from ht))

theorem polyPreparedCoherence (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C) :
    PacketCoherence (polyOrdinaryTerminalCore A p) (polyCoherenceOrder A p D)
      (polyPreparedPlan A evalMap p D) := by
  refine ⟨fun R R' ι ι' Atests Atests' E E' _ _ => ?_,
    fun R R' ι ι' Atests Atests' E E' _ _ => ?_⟩
  refine ⟨⟨[]⟩, ⟨[]⟩, (fun _ h => by cases h), (fun _ h => by cases h),
    fun i i' z a _ _ _ _ hjet hlift _ _ _ _ r r' => ?_⟩
  have htag : (a.evaluation (E i)).lift = (a.evaluation (E' i')).lift := hlift
  have hinput : (Atests.test i).input z = (Atests'.test i').input z := by
    simp only [PacketTest.input, hjet.1, hjet.2.1]
  revert r'
  rw [← htag, ← hinput]
  intro r'
  exact RepresentativeAt.same_germ r r'
  -- The flag atoms: the same argument.
  refine ⟨⟨[]⟩, ⟨[]⟩, (fun _ h => by cases h), (fun _ h => by cases h),
    fun i i' z a _ _ _ _ hjet hlift _ _ _ _ r r' => ?_⟩
  have htag : (a.evaluation (E i)).lift = (a.evaluation (E' i')).lift := hlift
  have hinput : (Atests.test i).input z = (Atests'.test i').input z := by
    simp only [PacketTest.input, hjet.1, hjet.2.1]
  revert r'
  rw [← htag, ← hinput]
  intro r'
  exact RepresentativeAt.same_germ r r'

#print axioms polyOrdinaryTerminalAtlas
#print axioms polyOrdinaryTerminalCore
#print axioms polyOrdinaryTerminalAt
#print axioms polyOrdinarySourceRequest_refines
#print axioms polyOrdinaryEvaluationOfPreparedBandSources
#print axioms polyOrdinaryEvaluationOfSourceTuple
#print axioms polyOrdinaryEvaluationMap
#print axioms polyOrdinaryEvaluationWithTerminalLifts
#print axioms polyOrdinaryResponseWithTerminalLifts
#print axioms polyOrdinaryCompatibleExtensionOfBounds
#print axioms polyOrdinaryPlan
#print axioms polyOrdinaryCoherence
#print axioms polyOrdinaryCentralOperation
#print axioms polyControlWorking_controlsSame
#print axioms listsFixedZeros_polyControlWorking
#print axioms polyControlPlan
#print axioms polyPreparedPlan
#print axioms polyPreparedPlan_ordinaryRoom
#print axioms polyPreparedCoherence

end Hilbert16.PacketCalculus

