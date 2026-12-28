import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Local polynomial raw germs from their finite operand prefixes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus
open scoped Topology BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A local representative at one determination has a representative
with the same germ at the other determination and independent input.
Source: 04-calculus.tex:90–109,223–241. -/
def SampleGermCopies {d : ℕ} (g : LiftedFunction Tag d) (old new : Tag) (x : ComplexSpace d) : Prop :=
  ∀ r : RepresentativeAt g old x, ∃ q : RepresentativeAt g new x,
    g.value r.representative =ᶠ[𝓝 x] g.value q.representative

private theorem copyRawTuple (A : PacketTuple C s) (sign : Bool) (label : PacketLabel m)
    (old new : Tag) (x : ComplexSpace (n + k))
    (copies : ∀ i, SampleGermCopies ((A.core i).raw sign label) old new x)
    (r : PolyRawRep A sign label) (marked : r.lift = old) (inside : x ∈ polyRawDomain A sign label r) :
    ∃ q : PolyRawRep A sign label, q.lift = new ∧ x ∈ polyRawDomain A sign label q ∧
      ∀ i, ((A.core i).raw sign label).value (r.rep i) =ᶠ[𝓝 x] ((A.core i).raw sign label).value (q.rep i) := by
  have localCopies (i : Fin s) := copies i
    ⟨r.rep i, Set.mem_iInter.mp inside i, (r.coherent i).trans marked⟩
  choose q germ using localCopies
  exact ⟨⟨new, fun i => (q i).representative, fun i => (q i).same_lift⟩, rfl,
    Set.mem_iInter.mpr (fun i => (q i).contains), germ⟩

/-- Polynomial raw arithmetic transports local germ agreement through
the finite collision fiber of the selected prefix. The premises only
use the source prefixes occurring at that label in the polynomial.
Source: 04-calculus.tex:90–109,223–241,245–313. -/
theorem polyRawFamily_sampleGermCopies (A : PacketTuple C s) (p : PacketPolynomial s)
    (sign : Bool) (d : Fin (m + 1)) (α : Space d.val) (old new : Tag) (x : ComplexSpace (n + k))
    (copies : ∀ β ∈ polyRawSourcePrefixes A sign p d α, ∀ i,
      SampleGermCopies ((A.core i).raw sign ⟨d, β⟩) old new x) :
    SampleGermCopies ((polyRawFamily A p).raw sign ⟨d, α⟩) old new x := by
  classical
  induction p generalizing α with
  | constant c =>
      intro r
      obtain ⟨q, tag, domain, _⟩ := copyRawTuple A sign ⟨d, α⟩ old new x
        (copies α (Finset.mem_singleton_self α)) r.representative r.same_lift r.contains
      exact ⟨⟨q, domain, tag⟩, EventuallyEq.rfl⟩
  | input e =>
      intro r
      obtain ⟨q, tag, domain, germs⟩ := copyRawTuple A sign ⟨d, α⟩ old new x
        (copies α (Finset.mem_singleton_self α)) r.representative r.same_lift r.contains
      exact ⟨⟨q, domain, tag⟩, germs e⟩
  | add left right hleft hright =>
      intro r
      let a : RepresentativeAt ((polyRawFamily A left).raw sign ⟨d, α⟩) old x :=
        ⟨r.representative.repF, r.contains.1, r.representative.coherentF.trans r.same_lift⟩
      let b' : RepresentativeAt ((polyRawFamily A right).raw sign ⟨d, α⟩) old x :=
        ⟨r.representative.repG, r.contains.2, r.representative.coherentG.trans r.same_lift⟩
      obtain ⟨u, hU⟩ := hleft α (fun β hβ => copies β (Finset.mem_union_left _ hβ)) a
      obtain ⟨v, hV⟩ := hright α (fun β hβ => copies β (Finset.mem_union_right _ hβ)) b'
      exact ⟨⟨⟨new, u.representative, v.representative, u.same_lift, v.same_lift⟩, ⟨u.contains, v.contains⟩, rfl⟩,
        hU.add hV⟩
  | mul left right hleft hright =>
      intro r
      let U := polyRawFamily A left
      let V := polyRawFamily A right
      have inside := (RawProductRepresentative.mem_domain r.representative x).mp r.contains
      have leftCopies (j : RawProductIndex U V sign d α) :=
        hleft j.val.1 (fun β hβ => copies β (Finset.mem_biUnion.mpr
          ⟨j.val, j.property, Finset.mem_union_left _ hβ⟩))
          ⟨r.representative.left j, (inside j).1, (r.representative.left_lift j).trans r.same_lift⟩
      have rightCopies (j : RawProductIndex U V sign d α) :=
        hright j.val.2 (fun β hβ => copies β (Finset.mem_biUnion.mpr
          ⟨j.val, j.property, Finset.mem_union_right _ hβ⟩))
          ⟨r.representative.right j, (inside j).2, (r.representative.right_lift j).trans r.same_lift⟩
      choose a ha using leftCopies
      choose b' hb using rightCopies
      let q : RawProductRepresentative U V sign d α :=
        ⟨new, fun j => (a j).representative, fun j => (b' j).representative,
          fun j => (a j).same_lift, fun j => (b' j).same_lift⟩
      refine ⟨⟨q, (q.mem_domain x).mpr (fun j => ⟨(a j).contains, (b' j).contains⟩), rfl⟩, ?_⟩
      have terms := eventually_all.mpr fun j => (ha j).mul (hb j)
      filter_upwards [terms] with y eq
      exact Finset.sum_congr rfl fun j _ => eq j

/-- The source prefixes of a nonterminal frame polynomial raw suffice
for a local copy at the selected output mark.
Source: 04-calculus.tex:90–109,223–241,245–313. -/
theorem framePoly_nonterminal_sampleGermCopies (A : PacketTuple C s) (p : PacketPolynomial s)
    (sign : Bool) (j : Fin m) (α : Space j.val) (old new : Tag) (x : ComplexSpace (n + k))
    (copies : ∀ β ∈ polyRawSourcePrefixes A sign p j.castSucc α, ∀ i,
      SampleGermCopies ((A.core i).raw sign ⟨j.castSucc, β⟩) old new x) :
    SampleGermCopies ((framePolyCore A p).raw sign ⟨j.castSucc, α⟩) old new x := by
  change SampleGermCopies (polyOrdinaryTerminalRaw A p sign ⟨j.castSucc, α⟩) old new x
  rw [polyOrdinaryTerminalRaw_nonterminal A p sign _ j.isLt.ne]
  exact polyRawFamily_sampleGermCopies A p sign j.castSucc α old new x copies

#print axioms polyRawFamily_sampleGermCopies
#print axioms framePoly_nonterminal_sampleGermCopies

end Hilbert16.CleanRoom.JointGrowth
