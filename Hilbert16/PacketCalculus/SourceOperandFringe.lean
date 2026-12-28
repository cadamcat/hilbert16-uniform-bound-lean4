import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Polynomial operands on the selected incoming fringe

Source: 03-separation.tex:91–147; 04-calculus.tex:95–109,245–313.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A raw child of a selected sub-expression transition is used on that
transition's fringe. -/
theorem source_child_fringe_use (A : PacketTuple C s) (p : PacketPolynomial s)
    (W : PacketRequest m n k b) (t : TransitionRequest m) (ht : t ∈ W.transitions)
    (q : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hq : (q, α, M) ∈ polyTransitionSources A t.sign p t.band t.prefixValues t.budget)
    (a : ℝ) (ha : a ∈ (sourcePrefixTruncation (polyRawFamily A q).tree t.sign t.band α M).terms)
    (β : Space (PacketLabel.child t.band α a).1.val)
    (hβ : β ∈ polyRawSourcePrefixes A t.sign q (PacketLabel.child t.band α a).1
      (PacketLabel.child t.band α a).2) :
    (⟨t.sign, ⟨(PacketLabel.child t.band α a).1, β⟩, none, t.band, .fringe⟩ :
      PacketDomainUse m) ∈ (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).domainUses := by
  classical
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
  refine List.mem_flatMap.mpr ⟨(q, α, M), hq, ?_⟩
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, Finset.mem_toList.mpr ha,
    List.mem_map.mpr ⟨β, Finset.mem_toList.mpr hβ, rfl⟩⟩)

section Operand

variable (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
  (p : PacketPolynomial s) (W Q : PacketRequest m n k b)
  (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare W).Refines Q)
  {T : PacketTest F n b Q} (E : PacketEvaluation C T)

/-- All main input occurrences of one side of a transition are available
on one open intersection containing the paid points of its fringe. -/
def polyOperandFringe (sign : Bool) (j : Fin m) : Set ℂ := by
  classical
  let R := polyOrdinarySourceRequest A p (polyTransitionClosure A p W)
  exact (T.geometry.room sign j).domain ∩
    ⋂ e : Fin s, ⋂ u ∈ R.domainUses.toFinset,
      if u.sign = sign ∧ u.owner = j ∧ u.region = .fringe ∧ u.backgroundNode = none ∧ u.Owned then
        (polyOperandEvaluation A evalMap p W Q hMO E e).domain u.sign u.label
      else Set.univ

theorem polyOperandFringe_open (sign : Bool) (j : Fin m) :
    IsOpen (polyOperandFringe A evalMap p W Q hMO E sign j) := by
  classical
  refine (T.geometry.room sign j).isOpen_domain.inter (isOpen_iInter_of_finite fun e => ?_)
  apply isOpen_biInter_finset
  intro u _
  split
  · exact (polyOperandEvaluation A evalMap p W Q hMO E e).domain_open _ _
  · exact isOpen_univ

theorem polyOperandFringe_mem (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).fringe)
    (reads : PolyOperandReadsAt A evalMap p W Q hMO E z) :
    z ∈ polyOperandFringe A evalMap p W Q hMO E sign j := by
  classical
  refine ⟨(BandRoom.fringe_subset_belowSide _ hz).1, Set.mem_iInter.mpr fun e =>
    Set.mem_iInter.mpr fun u => Set.mem_iInter.mpr fun listed => ?_⟩
  split
  · rename_i selected
    obtain ⟨side, owner, region, main, owned⟩ := selected
    exact reads e u.sign u.label (Or.inr ⟨u, List.mem_toFinset.mp listed, main, rfl, rfl, owned,
      by rw [side, owner, region]; exact hz⟩)
  · exact Set.mem_univ _

theorem polyOperandFringe_subset (sign : Bool) (j : Fin m) (e : Fin s)
    (u : PacketDomainUse m)
    (used : u ∈ (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).domainUses)
    (selected : u.sign = sign ∧ u.owner = j ∧ u.region = .fringe ∧ u.backgroundNode = none ∧ u.Owned) :
    polyOperandFringe A evalMap p W Q hMO E sign j ⊆
      (polyOperandEvaluation A evalMap p W Q hMO E e).domain u.sign u.label := by
  classical
  intro z hz
  have item := Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hz.2 e) u) (List.mem_toFinset.mpr used)
  simpa only [ite_eq_left selected] using item

end Operand

#print axioms source_child_fringe_use
#print axioms polyOperandFringe_open
#print axioms polyOperandFringe_mem
#print axioms polyOperandFringe_subset

end Hilbert16.PacketCalculus
