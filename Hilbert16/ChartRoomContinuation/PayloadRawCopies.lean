import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.Retest.FormalArray
/-! # Representatives of polynomial payload raws at retained determinations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- At each tag a raw representative can be copied with its original
independent-input domain and function. -/
def RawRepresentativeCopies {d : ℕ} (g : LiftedFunction Tag d) : Prop :=
  ∀ tag (r : g.Representative), ∃ q : g.Representative,
    g.tag q = tag ∧ g.domain q = g.domain r ∧ g.value q = g.value r

private theorem polyInput_copies
    (A : PacketTuple C s)
    (copies : ∀ i sign α, RawRepresentativeCopies ((A.core i).raw sign α))
    (p : PacketPolynomial s) (sign : Bool) (α : PacketLabel m) :
    RawRepresentativeCopies (polyRawEval A p sign α) := by
  intro tag r
  choose q htag hdomain hvalue using fun i => copies i sign α tag (r.rep i)
  let next : PolyRawRep A sign α := ⟨tag, q, htag⟩
  refine ⟨next, rfl, ?_, ?_⟩
  · show polyRawDomain A sign α next = polyRawDomain A sign α r
    simp only [polyRawDomain, next, hdomain]
  · funext x
    change p.eval (fun i => ((A.core i).raw sign α).value (q i) x) =
      p.eval (fun i => ((A.core i).raw sign α).value (r.rep i) x)
    exact polyEval_congr p fun i => congrFun (hvalue i) x

private theorem liftedAdd_copies {d : ℕ} {L R : LiftedFunction Tag d}
    (left : RawRepresentativeCopies L) (right : RawRepresentativeCopies R) :
    RawRepresentativeCopies (liftedAdd L R) := by
  intro tag r
  obtain ⟨l, htL, hdL, hvL⟩ := left tag r.repF
  obtain ⟨q, htR, hdR, hvR⟩ := right tag r.repG
  let next : AddRep L R := ⟨tag, l, q, htL, htR⟩
  refine ⟨next, rfl, ?_, ?_⟩
  · change L.domain l ∩ R.domain q = L.domain r.repF ∩ R.domain r.repG
    rw [hdL, hdR]
  · funext x
    change L.value l x + R.value q x = L.value r.repF x + R.value r.repG x
    rw [hvL, hvR]

private theorem liftedRawProduct_copies
    {L R : RawCoefficientFamily Tag m n k b}
    (left : ∀ sign α, RawRepresentativeCopies (L.raw sign α))
    (right : ∀ sign α, RawRepresentativeCopies (R.raw sign α))
    (sign : Bool) (d : Fin (m + 1)) (ν : Space d.val) :
    RawRepresentativeCopies (liftedRawProduct L R sign d ν) := by
  intro tag r
  choose l htL hdL hvL using fun q : RawProductIndex L R sign d ν =>
    left sign ⟨d, q.val.1⟩ tag (r.left q)
  choose q htR hdR hvR using fun j : RawProductIndex L R sign d ν =>
    right sign ⟨d, j.val.2⟩ tag (r.right j)
  let next : RawProductRepresentative L R sign d ν := ⟨tag, l, q, htL, htR⟩
  refine ⟨next, rfl, ?_, ?_⟩
  · change next.domain = r.domain
    ext x
    rw [next.mem_domain x, RawProductRepresentative.mem_domain r x]
    simp only [next, hdL, hdR]
  · funext x
    change next.value x = r.value x
    unfold RawProductRepresentative.value
    apply Finset.sum_congr rfl
    intro j _
    change (L.raw sign ⟨d, j.val.1⟩).value (l j) x *
        (R.raw sign ⟨d, j.val.2⟩).value (q j) x =
      (L.raw sign ⟨d, j.val.1⟩).value (r.left j) x *
        (R.raw sign ⟨d, j.val.2⟩).value (r.right j) x
    rw [hvL, hvR]

private theorem polyFamily_copies (A : PacketTuple C s)
    (copies : ∀ i sign α, RawRepresentativeCopies ((A.core i).raw sign α))
    (p : PacketPolynomial s) : ∀ sign α, RawRepresentativeCopies ((polyRawFamily A p).raw sign α) := by
  classical
  induction p with
  | constant c =>
      intro sign α tag r
      change ∃ q : PolyRawRep A sign α, _
      choose q htag hdomain _ using fun i => copies i sign α tag (r.rep i)
      let next : PolyRawRep A sign α := ⟨tag, q, htag⟩
      refine ⟨next, rfl, ?_, rfl⟩
      change polyRawDomain A sign α next = polyRawDomain A sign α r
      simp only [polyRawDomain, next, hdomain]
  | input i => exact polyInput_copies A copies (.input i)
  | add left right hleft hright =>
      intro sign α
      exact liftedAdd_copies (hleft sign α) (hright sign α)
  | mul left right hleft hright =>
      intro sign α
      exact liftedRawProduct_copies hleft hright sign α.1 α.2

/-- Seed copies for the operands pass to every raw coefficient of the
polynomial. Terminal coefficients use their ordinary function at any tag.
Source: `04-calculus.tex:95–109,245–313`. -/
theorem framePolyPayload_rawCopies (A : PacketTuple C s) (p : PacketPolynomial s)
    (Z : ItemDomainLists m n b)
    (copies : ∀ i sign α, RawRepresentativeCopies ((A.core i).raw sign α)) :
    ∀ sign α, RawRepresentativeCopies ((framePolyPayloadCore A p Z).raw sign α) := by
  classical
  intro sign α
  change RawRepresentativeCopies (polyOrdinaryTerminalRaw A p sign α)
  unfold polyOrdinaryTerminalRaw
  split_ifs
  · intro tag _
    exact ⟨tag, rfl, rfl, rfl⟩
  · exact polyFamily_copies A copies p sign α

#print axioms framePolyPayload_rawCopies

end Hilbert16.FramePolynomial.ChartRoomAssembly
