import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffineStarts
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.Room
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.FramePolynomial.Atom
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.LateralMonomial
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.RawProductFunctions
/-! # Germs of calculated functions at two marks

The raw functions of a polynomial, of an exponential monomial in the scales and of an ordinary coordinate in one band are
computed from the functions of their operands in the same band and at the same mark. So their germs at two marks are the
same when those of the operands are.
Source: `04-calculus.tex:90–109,141–158,185–196,223–241,245–285,288–354`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial Hilbert16.FramePolynomial
open Hilbert16.OrdinaryPacketPackages Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {sign : Bool} {j : Fin m} {t t' : Tag} {y : ComplexSpace (n + k)}

/-- Scalars over one frame differ in their raw functions alone. Source: `04-calculus.tex:90–109,223–241`. -/
theorem SameGerms.of_raw {P Z : FrameAtom C} (h : SameGerms P.core sign j t t' y)
    (raw : ∀ α : PacketLabel m, α.1.val = j.val → SameGermAt (Z.core.raw sign α) t t' y) :
    SameGerms Z.core sign j t t' y := by
  refine ⟨raw, fun l α at_j => ?_, fun l => ?_, fun l => ?_⟩
  · rw [Z.backgroundAtlas_frame.trans P.backgroundAtlas_frame.symm]
    exact h.backgroundRaw l α at_j
  · rw [Z.background_frame.trans P.background_frame.symm]
    exact h.background l
  · rw [Z.logarithm_frame.trans P.logarithm_frame.symm]
    exact h.logarithm l

theorem FrameAt.of_frame (P : FrameAtom C) (h : FrameAt C sign j t y) : FrameAt P.core sign j t y := by
  intro l
  rw [P.background_frame, P.logarithm_frame]
  exact h l

/-! ### Polynomials -/

/-- The raw functions of a polynomial in one band.
Source: `04-calculus.tex:90–109,223–241,245–285`. -/
theorem polyRawFamily_sameGerm (X : PacketTuple C s) (h : ∀ i, SameGerms (X.core i) sign j t t' y) (p : PacketPolynomial s) :
    ∀ α : PacketLabel m, α.1.val = j.val → SameGermAt ((polyRawFamily X p).raw sign α) t t' y := by
  have tuple (α : PacketLabel m) (at_j : α.1.val = j.val) (r : PolyRawRep X sign α) (here : y ∈ polyRawDomain X sign α r)
      (mark : r.lift = t) : ∃ r' : PolyRawRep X sign α, y ∈ polyRawDomain X sign α r' ∧ r'.lift = t' ∧
        ∀ i, ((X.core i).raw sign α).value (r.rep i) =ᶠ[𝓝 y] ((X.core i).raw sign α).value (r'.rep i) := by
    have inside := mem_iInter.mp here
    choose r' same using fun i => (h i).raw α at_j ⟨r.rep i, inside i, (r.coherent i).trans mark⟩
    exact ⟨⟨t', fun i => (r' i).representative, fun i => (r' i).same_lift⟩, mem_iInter.mpr fun i => (r' i).contains, rfl,
      same⟩
  induction p with
  | constant z =>
    intro α at_j r
    obtain ⟨r', inside, mark, _⟩ := tuple α at_j r.representative r.contains r.same_lift
    exact ⟨⟨r', inside, mark⟩, EventuallyEq.rfl⟩
  | input i =>
    intro α at_j r
    obtain ⟨r', inside, mark, same⟩ := tuple α at_j r.representative r.contains r.same_lift
    exact ⟨⟨r', inside, mark⟩, same i⟩
  | add f g ihf ihg =>
    intro α at_j r
    obtain ⟨left, sameLeft⟩ := ihf α at_j
      ⟨r.representative.repF, r.contains.1, r.representative.coherentF.trans r.same_lift⟩
    obtain ⟨right, sameRight⟩ := ihg α at_j
      ⟨r.representative.repG, r.contains.2, r.representative.coherentG.trans r.same_lift⟩
    exact ⟨⟨⟨t', left.representative, right.representative, left.same_lift, right.same_lift⟩,
      ⟨left.contains, right.contains⟩, rfl⟩, sameLeft.add sameRight⟩
  | mul f g ihf ihg =>
    intro α at_j r
    have inside := (RawProductRepresentative.mem_domain r.representative y).mp r.contains
    choose left sameLeft using fun q : RawProductIndex (polyRawFamily X f) (polyRawFamily X g) sign α.1 α.2 =>
      ihf ⟨α.1, q.val.1⟩ at_j ⟨r.representative.left q, (inside q).1, (r.representative.left_lift q).trans r.same_lift⟩
    choose right sameRight using fun q : RawProductIndex (polyRawFamily X f) (polyRawFamily X g) sign α.1 α.2 =>
      ihg ⟨α.1, q.val.2⟩ at_j ⟨r.representative.right q, (inside q).2, (r.representative.right_lift q).trans r.same_lift⟩
    refine ⟨rawProductRepresentativeAt _ _ sign α.1 α.2 t' y left right, ?_⟩
    filter_upwards [eventually_all.mpr sameLeft, eventually_all.mpr sameRight] with x first second
    exact Finset.sum_congr rfl fun q _ => congrArg₂ (· * ·) (first q) (second q)

/-- A polynomial in scalars over one frame. Source: `04-calculus.tex:223–241,245–313`. -/
theorem framePoly_sameGerms (X : PacketTuple C s) (p : PacketPolynomial s) (context : SameGerms C sign j t t' y)
    (h : ∀ i, SameGerms (X.core i) sign j t t' y) : SameGerms (framePolyAtom X p).core sign j t t' y := by
  refine SameGerms.of_raw (P := FrameAtom.context C) context fun α at_j => ?_
  change SameGermAt (polyOrdinaryTerminalRaw X p sign α) t t' y
  rw [polyOrdinaryTerminalRaw_nonterminal X p sign α (by have := j.isLt; omega)]
  exact polyRawFamily_sameGerm X h p α at_j

/-! ### Exponential monomials -/

section Monomial

variable {K : PacketCore Tag F n b}

/-- One common determination of the logarithms and backgrounds of a band, moved to another mark.
Source: `04-calculus.tex:141–158,315–354`. -/
theorem currentRoom_sameGerm (R : CurrentRoom K sign j) (here : y ∈ R.domain) (mark : R.lift = t)
    (h : SameGerms K sign j t t' y) : ∃ R' : CurrentRoom K sign j, y ∈ R'.domain ∧ R'.lift = t' ∧
      (∀ l, (K.logarithm sign j l).value (R.logarithm l) =ᶠ[𝓝 y] (K.logarithm sign j l).value (R'.logarithm l)) ∧
      ∀ l, (K.background sign j l).value (R.background l) =ᶠ[𝓝 y] (K.background sign j l).value (R'.background l) := by
  obtain ⟨logs, backgrounds⟩ := (R.mem_domain y).mp here
  choose log sameLog using fun l => h.logarithm l ⟨R.logarithm l, logs l, (R.logarithm_lift l).trans mark⟩
  choose back sameBack using fun l => h.background l ⟨R.background l, backgrounds l, (R.background_lift l).trans mark⟩
  let R' : CurrentRoom K sign j := ⟨t', fun l => (log l).representative, fun l => (back l).representative,
    fun l => (log l).same_lift, fun l => (back l).same_lift⟩
  exact ⟨R', (R'.mem_domain y).mpr ⟨fun l => (log l).contains, fun l => (back l).contains⟩, rfl, sameLog, sameBack⟩

theorem monomialValue_germ (γ : Space m) {R R' : CurrentRoom K sign j}
    (same : ∀ l, (K.logarithm sign j l).value (R.logarithm l) =ᶠ[𝓝 y] (K.logarithm sign j l).value (R'.logarithm l)) :
    R.monomialValue γ =ᶠ[𝓝 y] R'.monomialValue γ := by
  filter_upwards [eventually_all.mpr same] with x equal
  simp only [CurrentRoom.monomialValue, equal]

/-- The monomial of the first band, whose representatives can come from both signs.
Source: `04-calculus.tex:315–354`. -/
theorem symmetricMonomial_sameGerm (γ : Space m) (first : j.val = 0) (frame : FrameAt K sign j t y)
    (h : SameGerms K sign j t t' y) : SameGermAt (symmetricMonomial K γ) t t' y := by
  obtain rfl : j = K.firstBand := Fin.ext (first.trans K.firstBand_zero.symm)
  intro r
  let back := fun l => (frame l).1.some
  let log := fun l => (frame l).2.some
  let R : CurrentRoom K sign K.firstBand := ⟨t, fun l => (log l).representative, fun l => (back l).representative,
    fun l => (log l).same_lift, fun l => (back l).same_lift⟩
  have here : y ∈ R.domain := (R.mem_domain y).mpr ⟨fun l => (log l).contains, fun l => (back l).contains⟩
  obtain ⟨R', inside, mark, same, _⟩ := currentRoom_sameGerm R here rfl h
  exact ⟨⟨⟨sign, R'⟩, inside, mark⟩, (r.representative.2.first_monomial_germ R r.same_lift γ y ⟨r.contains, here⟩).trans
    (monomialValue_germ γ same)⟩

theorem bandMonomial_sameGerm (γ : Space m) (h : SameGerms K sign j t t' y) :
    SameGermAt (bandMonomial K sign j γ) t t' y := by
  intro r
  obtain ⟨R', inside, mark, same, _⟩ := currentRoom_sameGerm r.representative r.contains r.same_lift h
  exact ⟨⟨R', inside, mark⟩, monomialValue_germ γ same⟩

/-- A finite sum of Taylor terms in one band. Source: `04-calculus.tex:315–354`. -/
theorem taylorLifted_sameGerm (terms : List (TaylorTerm m j.val)) (h : SameGerms K sign j t t' y) :
    SameGermAt (taylorLifted K sign j terms) t t' y := by
  intro r
  have here := (r.representative.mem_domain y).mp r.contains
  obtain ⟨R', inside, mark, logs, backgrounds⟩ := currentRoom_sameGerm r.representative.room here.1 r.same_lift h
  choose factor sameFactor using fun f : termFactors terms => h.backgroundRaw f.1.1 ⟨j.castSucc, f.1.2⟩ rfl
    ⟨r.representative.factor f, here.2 f, (r.representative.factor_lift f).trans r.same_lift⟩
  let S : TaylorRoom K sign j terms := ⟨R', fun f => (factor f).representative, fun f => (factor f).same_lift.trans mark.symm⟩
  refine ⟨⟨S, (S.mem_domain y).mpr ⟨inside, fun f => (factor f).contains⟩, mark⟩, ?_⟩
  filter_upwards [eventually_all.mpr logs, eventually_all.mpr backgrounds, eventually_all.mpr sameFactor] with x log back fac
  have factors : ∀ f : termFactors terms, r.representative.factorValue x f = S.factorValue x f := fac
  change TaylorRoom.value r.representative x = TaylorRoom.value S x
  unfold TaylorRoom.value TaylorRoom.termValue
  simp only [factors, log, back]
  rfl

/-- The raw functions of an exponential monomial in one band. Source: `04-calculus.tex:223–241,288–354`. -/
theorem displayedRaw_sameGerm (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) (frame : FrameAt K sign j t y)
    (h : SameGerms K sign j t t' y) (α : PacketLabel m) (at_j : α.1.val = j.val) :
    SameGermAt (displayedRaw F K γ scaleCoeff scaleRep sign α) t t' y := by
  have notLeaf : α.1.val ≠ m := by have := j.isLt; omega
  by_cases root : α.1.val = 0
  · rw [displayedRaw_of_root F K γ scaleCoeff scaleRep sign α root]
    exact symmetricMonomial_sameGerm γ (at_j.symm.trans root) frame h
  · obtain rfl : j = labelBand α notLeaf := Fin.ext at_j.symm
    by_cases agrees : labelAgrees γ α
    · rw [displayedRaw_of_tail F K γ scaleCoeff scaleRep sign α root notLeaf agrees]
      exact bandMonomial_sameGerm _ h
    · rw [displayedRaw_of_offPath F K γ scaleCoeff scaleRep sign α root notLeaf agrees]
      exact taylorLifted_sameGerm _ h

end Monomial

/-! ### Coordinates -/

/-- An ordinary coordinate has the frame and the representatives of its operand.
Source: `04-calculus.tex:90–109,185–196`. -/
theorem coordinate_sameGerms (P : RealPacketField Tag F n b) (i : Fin n) (h : SameGerms P.core sign j t t' y) :
    SameGerms (coordinateCore P i) sign j t t' y := by
  refine ⟨fun α at_j r => ?_, h.backgroundRaw, h.background, h.logarithm⟩
  obtain ⟨r', _⟩ := h.raw α at_j ⟨r.representative, r.contains, r.same_lift⟩
  exact ⟨⟨r'.representative, r'.contains, r'.same_lift⟩, EventuallyEq.rfl⟩

#print axioms framePoly_sameGerms
#print axioms displayedRaw_sameGerm
#print axioms coordinate_sameGerms

end Hilbert16.CleanRoom.JointGrowth
