import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.SourceResponses
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.ExponentialOrdinary
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.OrdinaryPacketPackages.Pending.PlannedBackgroundTerms
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.CanonicalRoom
import Hilbert16.PacketCalculus.OrdinaryArithmetic
import Hilbert16.PacketCalculus.OutputEstimatesPendingRooms
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.RaisedOverlay
import Hilbert16.PacketCalculus.RawProductCoefficients
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Item lists of the ordinary-terminal polynomial packet

The polynomial packet prepares a request in three steps: the transition closure (the parents and
the child uses of its transitions), the source request (the raw sources of every label and use,
the factor transitions of every transition at their raised budgets, their labels, and the
coefficient domains of the recursive terminal leaves as requirements), and the join of the input
preparations. The ordinary room of a later finite request is fixed inside the finitely many
coefficient domains that the request uses (03-separation.tex:91–98). So the polynomial core lists,
item by item, the base domains of the items the first two steps generate, on the base core and on
every input core, and the leaf requirements of each transition. The join reads the input
preparations, whose own room-fit clauses carry the rest.
The finite convolution coefficient is defined here, before the item lists that read its domains.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,245–313.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Hilbert16.Retest Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

open Classical in
/-- Replace a representative by the zero function when a condition `P` holds
(given that `P` implies the germ vanishes). -/
def ordinaryVanishOn (P : Prop) {c : ComplexOrdinaryGerm b}
    (O : OrdinaryCoefficient n b c) (hc : P → c = 0) :
    OrdinaryCoefficient n b c where
  domain := O.domain
  domain_open := O.domain_open
  contains_germ := O.contains_germ
  value := fun x => if P then 0 else O.value x
  analytic := by
    intro x hx
    by_cases h : P
    · have hfun : (fun y => if P then (0 : ℂ) else O.value y) = fun _ => 0 := by
        funext y
        simp only [h, ite_true]
      rw [hfun]
      exact analyticAt_const
    · have hfun : (fun y => if P then (0 : ℂ) else O.value y) = O.value := by
        funext y
        simp only [h, ite_false]
      rw [hfun]
      exact O.analytic x hx
  coefficient_germ := by
    by_cases h : P
    · have hfun : (fun t : Space n =>
          if P then (0 : ℂ) else O.value (fun j => (t j : ℂ))) =
        fun _ => 0 := by
        funext t
        simp only [h, ite_true]
      rw [hfun, hc h]
      rfl
    · have hfun : (fun t : Space n =>
          if P then (0 : ℂ) else O.value (fun j => (t j : ℂ))) =
        fun t => O.value (fun j => (t j : ℂ)) := by
        funext t
        simp only [h, ite_false]
      rw [hfun]
      exact O.coefficient_germ

/-- The finite convolution coefficient, defined recursively so that constants,
sums, and reachable-fiber products are exact, and input coefficients vanish
whenever the leaf child is absent at the terminal band. Source: 04-calculus.tex:245–268. -/
def polyTerminalCoefficient (A : PacketTuple C s) :
    (p : PacketPolynomial s) → (sign : Bool) → (ν : Space m) →
    OrdinaryCoefficient n b
      (((polyRawFamily A p).tree.array sign).coeff
        (exponentOfCoordinates m ν))
  | .constant z, _, ν => constOrdinaryCoefficient z ν
  | .input i, sign, ν =>
    ordinaryCoefficientRewrite (by simp only [polyRawFamily])
      (ordinaryVanishOn
        (∃ j : Fin m, j.val + 1 = m ∧ ν j ∉ (A.core i).tree.children sign j (PacketLabel.takePrefix ν j))
        ((A.core i).coefficient sign ν)
        (fun ⟨j, _, hj⟩ => (A.core i).tree.absent_leaf sign ν j hj))
  | .add f g, sign, ν =>
    ordinaryCoefficientAdd (polyTerminalCoefficient A f sign ν)
      (polyTerminalCoefficient A g sign ν)
  | .mul f g, sign, ν => by
    classical
    let F := polyRawFamily A f
    let G := polyRawFamily A g
    have hterm : ∀ q : RawProductIndex F G sign (Fin.last m) ν,
        OrdinaryCoefficient n b
          ((F.tree.array sign).coeff (exponentOfCoordinates m q.val.1) *
            (G.tree.array sign).coeff (exponentOfCoordinates m q.val.2)) :=
      fun q => ordinaryCoefficientMul
        (polyTerminalCoefficient A f sign q.val.1)
        (polyTerminalCoefficient A g sign q.val.2)
    have hsum := ordinaryCoefficientSum (fun q : RawProductIndex F G sign (Fin.last m) ν => hterm q)
    have hconv : (∑ q : RawProductIndex F G sign (Fin.last m) ν,
        ((F.tree.array sign).coeff (exponentOfCoordinates m q.val.1) *
          (G.tree.array sign).coeff (exponentOfCoordinates m q.val.2))) =
        (((polyRawFamily A (PacketPolynomial.mul f g)).tree.array sign).coeff
          (exponentOfCoordinates m ν)) := by
      have hleaf := rawProduct_leaf_coefficient F G sign ν
      have htree : ((polyRawFamily A (PacketPolynomial.mul f g)).tree.array sign) =
          ((F.tree.array sign) * (G.tree.array sign)) := rfl
      rw [htree]
      exact hleaf.symm
    exact ordinaryCoefficientRewrite hconv hsum

/-! ### Terminal-use domains -/

/-- Ordinary domain required by a single domain use when it requests a main
terminal label. Source: 04-calculus.tex:95–109,245–268. -/
def polyTerminalUseDomain (A : PacketTuple C s) (p : PacketPolynomial s)
    (u : PacketDomainUse m) : Set (ComplexSpace n) :=
  match u.backgroundNode with
  | some _ => Set.univ
  | none =>
      if h : u.label.1.val = m then
        (polyTerminalCoefficient A p u.sign (castLeaf u.label h)).domain
      else Set.univ

theorem polyTerminalUseDomain_open (A : PacketTuple C s) (p : PacketPolynomial s)
    (u : PacketDomainUse m) :
    IsOpen (polyTerminalUseDomain A p u) := by
  unfold polyTerminalUseDomain
  cases u.backgroundNode with
  | some _ => exact isOpen_univ
  | none =>
      by_cases h : u.label.1.val = m
      · rw [dite_eq_left h]
        exact (polyTerminalCoefficient A p u.sign (castLeaf u.label h)).domain_open
      · rw [dite_eq_right h]
        exact isOpen_univ

theorem contains_germ_polyTerminalUseDomain (A : PacketTuple C s) (p : PacketPolynomial s)
    (u : PacketDomainUse m) :
    (fun j => (b j : ℂ)) ∈ polyTerminalUseDomain A p u := by
  unfold polyTerminalUseDomain
  cases u.backgroundNode with
  | some _ => exact Set.mem_univ _
  | none =>
      by_cases h : u.label.1.val = m
      · rw [dite_eq_left h]
        exact (polyTerminalCoefficient A p u.sign (castLeaf u.label h)).contains_germ
      · rw [dite_eq_right h]
        exact Set.mem_univ _

/-- A requested label read as a band use without background node, so that a
requested leaf label contributes its terminal coefficient domain. -/
def polyLabelUse (C : PacketCore Tag F n b) (x : Bool × PacketLabel m) : PacketDomainUse m :=
  { sign := x.1, label := x.2, backgroundNode := none, owner := C.firstBand, region := .band }

/-! ### Item lists -/

/-- The base core and the input cores of a packet tuple: the cores on which the polynomial
preparation's requests are evaluated (the join keeps the source request's own items for the base
core, and each input map reads it on its input core). -/
def polyBaseCores (A : PacketTuple C s) : List (PacketCore Tag F n b) :=
  C :: (List.finRange s).map A.core

/-- The base domains of a label pair on every base and input core. -/
def polyBaseLabel (A : PacketTuple C s) (x : Bool × PacketLabel m) : List (Set (ComplexSpace n)) :=
  (polyBaseCores A).flatMap fun X => ItemDomainLists.baseLabel X ItemDomainLists.empty x

/-- The base domains of a domain use on every base and input core. -/
def polyBaseUse (A : PacketTuple C s) (u : PacketDomainUse m) : List (Set (ComplexSpace n)) :=
  (polyBaseCores A).flatMap fun X => ItemDomainLists.baseUse X ItemDomainLists.empty u

/-- The base domains of a transition on every base and input core. -/
def polyBaseTransition (A : PacketTuple C s) (t : TransitionRequest m) :
    List (Set (ComplexSpace n)) :=
  (polyBaseCores A).flatMap fun X => ItemDomainLists.baseTransition X ItemDomainLists.empty t

/-- The label pairs that the source request generates from one label pair: the pair and its raw
source prefixes (`polySourceLabels` of the pair). -/
def polyLabelSources (A : PacketTuple C s) (p : PacketPolynomial s) (x : Bool × PacketLabel m) :
    List (Bool × PacketLabel m) :=
  x :: (polyRawSourcePrefixes A x.1 p x.2.1 x.2.2).toList.map fun β => (x.1, ⟨x.2.1, β⟩)

/-- The domain uses that the source request generates from one use: the use and its raw sources
(`polySourceDomainUses` of the use). -/
def polyUseSources (A : PacketTuple C s) (p : PacketPolynomial s) (u : PacketDomainUse m) :
    List (PacketDomainUse m) :=
  u :: polySourceDomainUses A p [u]

/-- The parent label pair of a transition (`polyTransitionLabels` of the transition). -/
def polyTransitionParent (t : TransitionRequest m) : Bool × PacketLabel m :=
  (t.sign, ⟨t.band.castSucc, t.prefixValues⟩)

/-- The fringe uses of the children of the source truncation of a transition in the polynomial
tree (`polyTransitionUses` of the transition). -/
def polyTransitionFringeUses (A : PacketTuple C s) (p : PacketPolynomial s)
    (t : TransitionRequest m) : List (PacketDomainUse m) :=
  (sourcePrefixTruncation (polyPacketAtlas A p).tree t.sign t.band t.prefixValues
    t.budget).terms.toList.map fun a =>
      { sign := t.sign, label := PacketLabel.child t.band t.prefixValues a,
        backgroundNode := none, owner := t.band, region := PacketRegion.fringe }

open Classical in
/-- The input labels that the source request generates from one transition: the source prefixes
of the parent of every sub-expression transition and of its children below the cutoff
(`polySourceTransitionLabels` of the transition). -/
def polyTransitionSourceLabels (A : PacketTuple C s) (p : PacketPolynomial s)
    (t : TransitionRequest m) : Finset (Bool × PacketLabel m) :=
  (polyTransitionSources A t.sign p t.band t.prefixValues t.budget).toFinset.biUnion fun q =>
    ((polyRawSourcePrefixes A t.sign q.1 t.band.castSucc q.2.1).image fun β =>
        (t.sign, (⟨t.band.castSucc, β⟩ : PacketLabel m))) ∪
      (sourcePrefixTruncation (polyRawFamily A q.1).tree t.sign t.band q.2.1 q.2.2).terms.biUnion
        fun a => (polyRawSourcePrefixes A t.sign q.1 ⟨t.band.val + 1, by omega⟩
          (Fin.snoc q.2.1 a)).image fun β =>
            (t.sign, (⟨⟨t.band.val + 1, by omega⟩, β⟩ : PacketLabel m))

/-- The input transitions that the source request generates from one transition, at their raised
budgets (`polySourceTransitions` of the transition). -/
def polyTransitionSourceTransitions (A : PacketTuple C s) (p : PacketPolynomial s)
    (t : TransitionRequest m) : List (TransitionRequest m) :=
  (polyTransitionSources A t.sign p t.band t.prefixValues t.budget).flatMap fun q =>
    match q.1 with
    | .input _ => [⟨t.sign, t.band, q.2.1, q.2.2⟩]
    | _ => []

/-- The last-band leaves of the recursive source transitions of one transition, each with the
sub-expression whose ordinary coefficient it reads (`polyRecursiveTerminalLeaves` of the
transition). -/
def polyTransitionLeaves (A : PacketTuple C s) (p : PacketPolynomial s)
    (t : TransitionRequest m) : List (PacketPolynomial s × Bool × Space m) :=
  if hlast : t.band.val + 1 = m then
    (polyTransitionSources A t.sign p t.band t.prefixValues t.budget).flatMap
      fun (v : PacketPolynomial s × Space t.band.val × ℝ) =>
      (sourcePrefixTruncation (polyRawFamily A v.1).tree t.sign t.band v.2.1
        v.2.2).terms.toList.map fun (a : ℝ) =>
          (v.1, t.sign, castLeaf (PacketLabel.child t.band v.2.1 a) hlast)
  else []

/-- An announced nonterminal label pays for its raw inputs on its own band. -/
def polyLabelBandSources (A : PacketTuple C s) (p : PacketPolynomial s)
    (x : Bool × PacketLabel m) : List (PacketDomainUse m) :=
  if below : x.2.1.val < m then
    polySourceDomainUses A p [⟨x.1, x.2, none, ⟨x.2.1.val, below⟩, .band⟩]
  else []

/-- A transition generates its finite output and operand fringe uses,
and requests the inputs of its parent on the owning band. -/
def polyTransitionItemUses (A : PacketTuple C s) (p : PacketPolynomial s)
    (t : TransitionRequest m) : List (PacketDomainUse m) :=
  (polyTransitionFringeUses A p t).flatMap (polyUseSources A p) ++
    polyLabelBandSources A p (polyTransitionParent t) ++ polySourceTransitionUsesAt A p t

/-- The kept ball of the terminal-use domain of a domain use (`keptBall`, CanonicalRoom.lean): the
entry by which an item that generates this domain keeps a later source room inside the ball that the
source room is cut by. It reads only the domain.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–109. -/
def polyUseBall (A : PacketTuple C s) (p : PacketPolynomial s) (u : PacketDomainUse m) :
    Set (ComplexSpace n) :=
  keptBall b (polyTerminalUseDomain A p u)

/-- The kept balls of the coefficient domains of the recursive terminal leaves of one transition. -/
def polyLeafBalls (A : PacketTuple C s) (p : PacketPolynomial s) (t : TransitionRequest m) :
    List (Set (ComplexSpace n)) :=
  (polyTransitionLeaves A p t).map fun x => keptBall b (polyTerminalCoefficient A x.1 x.2.1 x.2.2).domain

/-- The list of a label pair of the polynomial core: the base domains, on the base and every input
core, of the pair and of its raw sources, and the kept ball of the terminal-use domain of the pair.
Source: 03-separation.tex:91–98,106–112; 04-calculus.tex:46–77,95–127,245–268. -/
def polyLabelLists (A : PacketTuple C s) (p : PacketPolynomial s) (x : Bool × PacketLabel m) :
    List (Set (ComplexSpace n)) :=
  (polyLabelSources A p x).flatMap (polyBaseLabel A) ++ [polyUseBall A p (polyLabelUse C x)] ++
    (polyLabelBandSources A p x).flatMap (polyBaseUse A)

/-- The list of a domain use of the polynomial core: the base domains, on the base and every input
core, of the use and of its raw sources, and the kept ball of the terminal-use domain of the use.
Source: 03-separation.tex:91–98,106–112; 04-calculus.tex:46–77,95–127,291–313. -/
def polyUseLists (A : PacketTuple C s) (p : PacketPolynomial s) (u : PacketDomainUse m) :
    List (Set (ComplexSpace n)) :=
  (polyUseSources A p u).flatMap (polyBaseUse A) ++ [polyUseBall A p u]

/-- The list of a transition of the polynomial core: the base domains, on the base and every input
core, of the transition and of its input transitions at their raised budgets, of its parent and the
parent's sources and of its source labels, the lists of its fringe uses, the coefficient
domains of its recursive terminal leaves (the requirements it adds), and the kept balls of the
terminal-use domain of its parent and of its leaf domains.
Source: 03-separation.tex:91–98,106–112,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/
def polyTransitionLists (A : PacketTuple C s) (p : PacketPolynomial s) (t : TransitionRequest m) :
    List (Set (ComplexSpace n)) :=
  (t :: polyTransitionSourceTransitions A p t).flatMap (polyBaseTransition A) ++
    (polyLabelSources A p (polyTransitionParent t) ++
      (polyTransitionSourceLabels A p t).toList).flatMap (polyBaseLabel A) ++
    (polyTransitionFringeUses A p t).flatMap (polyUseLists A p) ++
    (polyTransitionLeaves A p t).map (fun x => (polyTerminalCoefficient A x.1 x.2.1 x.2.2).domain) ++
    (polyUseBall A p (polyLabelUse C (polyTransitionParent t)) :: polyLeafBalls A p t) ++
    (polyTransitionItemUses A p t).flatMap (polyBaseUse A)

end Hilbert16.PacketCalculus
