import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.RetargetedSourceEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BandTerms
import Hilbert16.CleanRoom.DerivativeSample
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.ExponentialAtoms
import Hilbert16.CleanRoom.ExponentialDatum
import Hilbert16.CleanRoom.FactorAtoms
import Hilbert16.CleanRoom.RawTerms
import Hilbert16.CleanRoom.TaylorTerms
import Hilbert16.CleanRoom.TransferAlgebra
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LateralMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Transfer of the current exponential to the next determination -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation.Exponential

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} (γ : Space m) {D : PacketData C}
  {Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b (D.plan Q).working ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}
  {items : List (PacketAtom C)} {points : ι → ℂ} {cost : ComplexPathLiftControl}
  (L : ComplexPacketLiftFamily A E items points cost) (q : ι)

/-- First identify the actual old representative with the one
on the selected side. The two sides of the first band have the
same germ at a common tag. Transfer that particular monomial.
Source: `04-calculus.tex:95–109,315–354`. -/
theorem first_transfer (s : Bool)
    (inside : points q ∈ ((A.test q).geometry.room s C.firstBand).domain)
    (agree : BandAgreement C s C.firstBand.castSucc ((A.test q).input (points q))
      ((E q).lift s C.firstBand) ((L.evaluation q).lift s C.firstBand)) :
    Transfers (symmetricMonomial C γ) ((A.test q).input (points q))
      ((E q).lift s C.firstBand) ((L.evaluation q).lift s C.firstBand) := by
  obtain ⟨_,r,_,hz,tag,room⟩ :=
    bandMonomial_local_coverage (E q) s C.firstBand γ _ inside
  have hr := room _ ⟨hz,inside⟩
  obtain ⟨u,same⟩ := agree.monomial γ ⟨r,hr,tag⟩
  intro v
  exact ⟨⟨⟨s,u.representative⟩,u.contains,u.same_lift⟩,
    (v.same_germ ⟨⟨s,r⟩,hr,tag⟩).trans same⟩

/-- A nonterminal label uses either the current shift or the
finite Taylor list. All factors belong to the same returned lift.
Source: `04-calculus.tex:245–264,315–354`. -/
theorem band_value (s : Bool) (j : Fin m) (v : Space j.val)
    (inside : points q ∈ ((A.test q).geometry.room s j).domain)
    (listed : ∀ a ∈ rawList C γ s ⟨j.castSucc,v⟩, a ∈ items) :
    Transfers ((currentCore C γ).raw s ⟨j.castSucc,v⟩) ((A.test q).input (points q))
      ((E q).lift s j) ((L.evaluation q).lift s j) := by
  have agree := band_transfer L q s ⟨j.castSucc,v⟩
    (fun a ha => listed a (List.mem_append_left _ ha))
  simp only [PacketEvaluation.raw_lift] at agree
  change Transfers (displayedRaw F C γ (coeff C) (rep C) s ⟨j.castSucc,v⟩) _ _ _
  by_cases root : j.val = 0
  · have eq : j = C.firstBand := Fin.ext (root.trans C.firstBand_zero.symm)
    subst j
    rw [displayedRaw_of_root F C γ (coeff C) (rep C) s _ root]
    exact first_transfer γ L q s inside agree
  have notLast : (⟨j.castSucc,v⟩ : PacketLabel m).1.val ≠ m := j.isLt.ne
  by_cases onPath : labelAgrees γ ⟨j.castSucc,v⟩
  · rw [displayedRaw_of_tail F C γ (coeff C) (rep C) s _ root notLast onPath]
    exact agree.monomial (tailExponent γ j)
  · rw [displayedRaw_of_offPath F C γ (coeff C) (rep C) s _ root notLast onPath]
    apply Transfers.taylor
    · intro R hx mark
      obtain ⟨S,hs,tag,scales⟩ := agree.room R hx mark
      exact ⟨S,hs,tag,scales.and (agree.background_germs R hx mark S hs tag)⟩
    · intro f
      have moved := atom_transfer L q _ (listed _ (factor_mem C γ s j v f))
      change Transfers ((C.backgroundAtlas f.val.1).raw s ⟨j.castSucc,f.val.2⟩) _
        (((E q).backgroundRaw f.val.1 s ⟨j.castSucc,f.val.2⟩).lift)
        (((L.evaluation q).backgroundRaw f.val.1 s ⟨j.castSucc,f.val.2⟩).lift) at moved
      rw [(E q).backgroundRaw_lift f.val.1 s j f.val.2,
        (L.evaluation q).backgroundRaw_lift f.val.1 s j f.val.2] at moved
      exact moved

#print axioms first_transfer
#print axioms band_value

end Hilbert16.CleanRoom.Calculation.Exponential
