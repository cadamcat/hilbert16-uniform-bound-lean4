import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.HitLogPullback
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompositeProfileSchema
import Hilbert16.CleanRoom.Tools.RegularWidthModeration
/-! # The common generators of the completed and lifted blocks

The old generators retain their moderation when the recorded
inputs are corrected. Their flag orders are compared in the
original regular width, then in the actual prescribed width at
the new hit. The lifted generator list is already moderate in its
own reference width, which has a fixed comparison with the global
reference width. Source: `05-elimination.tex:120–175,419–423,649–673,943–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E Z : Endpoint source} {w : StageWidth I} {η : ℕ → ℝ}

private theorem cast_generator_mem {M N : ℕ} (eq : M=N) {G : Finset (Space N)} {γ : Space M} :
    γ ∈ cast (congrArg (fun l => Finset (Space l)) eq.symm) G ↔ γ ∘ Fin.cast eq.symm ∈ G := by
  subst N
  simp

/-- The final hit tests of the common composite generator list
follow from the original completed references and the actual
lifted generator test, with two fixed width comparisons. -/
theorem generators_append_schema (C : Segment X I E) (S : Segment E E Z)
    (D : PrefixData I) (H : PrefixData E) (hn : I.n=E.n)
    (calculus : Packages.FormulaPacketClosure source) (reg : w.Regular I)
    (kept : I.AnchorsKept E C.earlier)
    (first : C.GeneratorsAt E (w.current I ∘ I.anchors.point) D)
    (last : S.GeneratorsAt Z η H)
    (a b : ℕ)
    (before : ∀ᶠ i in atTop, 0 < (C.extend S).hitScale (w.current I ∘ I.anchors.point) i ∧
      ((C.extend S).hitScale (w.current I ∘ I.anchors.point) i)^a ≤ w.current I ((C.extend S).atStart (Z.anchors.point i)))
    (after : ∀ᶠ i in atTop, 0 < (C.extend S).hitScale (w.current I ∘ I.anchors.point) i ∧
      ((C.extend S).hitScale (w.current I ∘ I.anchors.point) i)^b ≤ S.hitScale η i) :
    (C.extend S).GeneratorsAt Z (w.current I ∘ I.anchors.point) (D.appendSchema H C.sameFlag C.sameFree hn) := by
  classical
  let Q := C.extend S
  let ρ := w.current I ∘ I.anchors.point
  obtain ⟨tail,eq,old⟩ := first
  obtain ⟨tail',eq',new⟩ := last
  refine ⟨Or.inl rfl,Q.sameFlag,fun γ gen => ?_⟩
  change Factors.moderate γ (fun i l => Z.field.scale (Q.hitAt Z (Or.inl rfl) i) (Fin.cast Q.sameFlag l)) (Q.hitScale ρ)
  rw [Q.scale_at_suffix (Or.inl rfl) Q.sameFlag]
  change γ ∈ D.generators ∪ cast (congrArg (fun l => Finset (Space l)) C.sameFlag.symm) H.generators at gen
  rcases Finset.mem_union.mp gen with prev | succ
  · have paid := old γ prev
    change Factors.moderate γ (fun a l => E.field.scale (C.hitAt E tail a) (Fin.cast eq l)) (C.hitScale ρ) at paid
    rw [C.scale_at_suffix tail eq] at paid
    have exactWidth : ∀ᶠ i in atTop, C.hitScale ρ i = w.current I (C.atStart (E.anchors.point i)) := by
      filter_upwards [kept] with i hi
      exact (congrArg (w.current I) hi).symm
    obtain ⟨N,test⟩ := paid
    have test' : Factors.moderate γ (I.field.scale ∘ I.inputAt E C.earlier ∘ E.anchors.point)
        (w.current I ∘ I.inputAt E C.earlier ∘ E.anchors.point) := by
      refine ⟨N,?_⟩
      filter_upwards [test,exactWidth] with i ht he
      let g := Real.exp (-(∑ j, γ j * I.field.scale (C.atStart (E.anchors.point i)) j))
      change w.current I (C.atStart (E.anchors.point i))^N ≤ g ∧
        w.current I (C.atStart (E.anchors.point i))^N ≤ g⁻¹
      rwa [← he]
    exact C.earlier.width_moderate_transfer_at_reference Q.earlier calculus reg test' a before
  · let γ' : Space E.m := γ ∘ Fin.cast C.sameFlag.symm
    have member : γ' ∈ H.generators := (cast_generator_mem C.sameFlag).mp succ
    have paid := new γ' member
    change Factors.moderate γ' (fun a l => Z.field.scale (S.hitAt Z tail' a) (Fin.cast eq' l)) (S.hitScale η) at paid
    rw [S.scale_at_suffix tail' eq'] at paid
    have pulled := C.earlier.pull_moderate C.sameFlag.symm S.earlier paid
    have coeff : γ' ∘ Fin.cast C.sameFlag = γ := by
      funext i
      simp only [γ',Function.comp_apply,Fin.cast_cast,Fin.cast_eq_self]
    change Factors.moderate (γ' ∘ Fin.cast C.sameFlag)
      (fun i => I.field.scale (Q.atStart (Z.anchors.point i))) (S.hitScale η) at pulled
    rw [coeff] at pulled
    obtain ⟨N,test⟩ := pulled
    refine ⟨b*N,?_⟩
    filter_upwards [test,after] with i ht ha
    have comp : (Q.hitScale ρ i)^(b*N) ≤ (S.hitScale η i)^N := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (pow_pos ha.1 _).le ha.2 _
    exact ⟨comp.trans ht.1,comp.trans ht.2⟩

#print axioms generators_append_schema

end Hilbert16.CleanRoom.Segment
