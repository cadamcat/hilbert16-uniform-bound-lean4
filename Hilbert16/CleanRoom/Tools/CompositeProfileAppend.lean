import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AllSites
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HitLogPullback
import Hilbert16.CleanRoom.InsertionIndex
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RecordedGerms
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AnchoredChargeCompose
import Hilbert16.CleanRoom.Tools.CompositeGeneratorRoom
import Hilbert16.CleanRoom.Tools.CompositeProfileSchema
import Hilbert16.CleanRoom.Tools.ExtendedSuffixIntervals
import Hilbert16.CleanRoom.Tools.MatchedThicknessFloorCore
import Hilbert16.CleanRoom.Tools.RegularWidthModeration
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
/-! # The common structural data of a composite whose prefix changes the dimension

The common data of a composite calculation concatenate the shapes, equation
lists, analytic arguments and generators of both parts. None of them involves
the number of ordinary inputs; only the record and exogenous orders do, and the
common profile of a family takes those from the shape and the retention at every
inner boundary. So the concatenation holds for a prefix which eliminates inputs,
with the orders given, and it pays the structural data and the generator tests
of the composite as for a prefix of the same dimension.
Source: `05-elimination.tex:408–423,649–673,793–816,943–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E Z : Endpoint source}

/-- Concatenate the fixed profile data, with given record and exogenous orders. -/
def PrefixData.appendWith (D : PrefixData I) (H : PrefixData E)
    (hm : I.m=E.m) (hk : I.k=E.k) (rec exo : ℕ → List (Fin (I.n + I.k))) : PrefixData I :=
  let dims := congrArg₂ Shape hm hk
  { shape := D.shape ++ cast (congrArg List dims.symm) H.shape
    equations := fun a => D.equations a ++ if D.shape.length ≤ a then H.equations (a-D.shape.length) else []
    arguments := fun a => D.arguments a ++ if D.shape.length ≤ a then H.arguments (a-D.shape.length) else []
    generators := D.generators ∪ cast (congrArg (fun l => Finset (Space l)) hm.symm) H.generators
    powers := D.powers
    trial := D.trial
    graphDerivative := D.graphDerivative
    regularInverse := D.regularInverse
    recordOrder := rec
    exogenousOrder := exo }

namespace Segment

/-- Fixed data of both parts pays the composite structural data.
No choice of generators or argument germs depends on the later
accuracy of the second member. -/
theorem agrees_append_with (C : Segment X I E) (S : Segment E E Z)
    (calculus : Packages.FormulaPacketClosure source)
    (D : PrefixData I) (H : PrefixData E) (rec exo : ℕ → List (Fin (I.n + I.k)))
    (first : D.agrees C) (last : H.agrees S) :
    (D.appendWith H C.sameFlag C.sameFree rec exo).agrees (C.extend S) := by
  classical
  have same : I.frame=E.frame := by rw [← I.first_frame,← E.first_frame,C.earlier.same_first]
  rcases I with ⟨TagI,MI,KI,NI,dI,FI,bI,YI,AI,HI⟩
  rcases E with ⟨TagE,ME,KE,NE,dE,FE,bE,YE,AE,HE⟩
  change (⟨MI,KI,FI⟩ : Σ (m : ℕ) (k : ℕ), FlagSignature m k) = ⟨ME,KE,FE⟩ at same
  have hm := congrArg (fun f : Σ (m : ℕ) (k : ℕ), FlagSignature m k => f.1) same
  have hk := congrArg (fun f : Σ (m : ℕ) (k : ℕ), FlagSignature m k => f.2.1) same
  have hf : HEq FI FE := by cases same; rfl
  change MI=ME at hm
  change KI=KE at hk
  subst ME KE
  obtain rfl := eq_of_heq hf
  let I := HI.endpoint
  let E := HE.endpoint
  let Q := C.extend S
  have steps : Q.changes = C.changes ++ S.changes := by
    rw [Segment.extend_changes]
    change C.changes ++ S.changes.map (Change.cast rfl rfl) = _
    rw [show (Change.cast (m := MI) (k := KI) rfl rfl) = id from funext fun _ => rfl,List.map_id]
  refine (Q.agrees_iff_of_sites (Q.admitted_sites_of_calculus calculus) _).mpr ⟨?_,?_,?_,?_⟩
  · change Q.shape = D.shape ++ H.shape
    rw [Segment.shape,steps,List.filterMap_append]
    exact congrArg₂ List.append first.1 last.1
  · intro a
    change Q.equations a = D.equations a ++ if D.shape.length ≤ a then H.equations (a-D.shape.length) else []
    rw [C.equations_extend, first.2.1 a,first.1,last.2.1]
  · intro a
    change AnalyticSite.signatures (Q.sites a)
      (D.arguments a ++ if D.shape.length ≤ a then H.arguments (a-D.shape.length) else [])
    rw [C.sites_extend,first.1]
    by_cases large : D.shape.length ≤ a
    · simp only [large,if_pos]
      exact AnalyticSite.signatures_append (first.2.2.1 a) (last.2.2.1 _)
    · simp [large]
      exact first.2.2.1 a
  · intro γ mem
    change γ ∈ Factors.inventory FI I.instructions Q.changes at mem
    rw [steps,Factors.inventory_append,show I.instructions ++ C.changes.flatMap Change.instructions = E.instructions from C.expands] at mem
    change Factors.generated (D.generators ∪ H.generators) γ
    rcases List.mem_append.mp mem with old | new
    · exact AddSubmonoid.closure_mono (by intro x hx; exact Finset.mem_union_left _ hx) (first.2.2.2.2 γ old)
    · exact AddSubmonoid.closure_mono (by intro x hx; exact Finset.mem_union_right _ hx) (last.2.2.2.2 γ new)


#print axioms agrees_append_with

variable {w : StageWidth I} {η : ℕ → ℝ}

private theorem cast_generator_mem' {M N : ℕ} (eq : M=N) {G : Finset (Space N)} {γ : Space M} :
    γ ∈ cast (congrArg (fun l => Finset (Space l)) eq.symm) G ↔ γ ∘ Fin.cast eq.symm ∈ G := by
  subst N
  simp

/-- The final hit tests of the common composite generator list
follow from the original completed references and the actual
lifted generator test, with two fixed width comparisons. -/
theorem generators_append_with (C : Segment X I E) (S : Segment E E Z)
    (D : PrefixData I) (H : PrefixData E) (rec exo : ℕ → List (Fin (I.n + I.k)))
    (calculus : Packages.FormulaPacketClosure source) (reg : w.Regular I)
    (kept : I.AnchorsKept E C.earlier)
    (first : C.GeneratorsAt E (w.current I ∘ I.anchors.point) D)
    (last : S.GeneratorsAt Z η H)
    (a b : ℕ)
    (before : ∀ᶠ i in atTop, 0 < (C.extend S).hitScale (w.current I ∘ I.anchors.point) i ∧
      ((C.extend S).hitScale (w.current I ∘ I.anchors.point) i)^a ≤ w.current I ((C.extend S).atStart (Z.anchors.point i)))
    (after : ∀ᶠ i in atTop, 0 < (C.extend S).hitScale (w.current I ∘ I.anchors.point) i ∧
      ((C.extend S).hitScale (w.current I ∘ I.anchors.point) i)^b ≤ S.hitScale η i) :
    (C.extend S).GeneratorsAt Z (w.current I ∘ I.anchors.point) (D.appendWith H C.sameFlag C.sameFree rec exo) := by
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
    have member : γ' ∈ H.generators := (cast_generator_mem' C.sameFlag).mp succ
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


#print axioms generators_append_with

end Segment

end Hilbert16.CleanRoom
