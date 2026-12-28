import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AllSites
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InsertionIndex
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RecordedGerms
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AnchoredChargeCompose
import Hilbert16.CleanRoom.Tools.ExtendedSuffixIntervals
import Hilbert16.CleanRoom.Tools.MatchedThicknessFloorCore
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
/-! # The common structural data of a composite calculation

Combine the fixed completed regular block and the common lifted
profile at the same structural boundary. Equation lists and analytic
argument germs are concatenated at the boundary. The combined finite
generator list pays all subsequent multiplicities of both parts.
Source: `05-elimination.tex:408–423,649–673,943–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E Z : Endpoint source}

namespace AnalyticSite

theorem signatures_append {l l' : List (AnalyticSite source)} {a a' : List AnalyticProfile}
    (h : signatures l a) (h' : signatures l' a') : signatures (l++l') (a++a') := by
  constructor
  · intro p hp
    have read : ∃ t ∈ l++l', t.profile = some p := by
      rcases List.mem_append.mp hp with old | new
      · obtain ⟨j,hj⟩ := h.1 p old
        exact ⟨l.get j,List.mem_append_left _ (List.get_mem _ _),hj⟩
      · obtain ⟨j,hj⟩ := h'.1 p new
        exact ⟨l'.get j,List.mem_append_right _ (List.get_mem _ _),hj⟩
    obtain ⟨t,ht,eq⟩ := read
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨j,eq⟩
  · intro site mem
    rcases List.mem_append.mp mem with old | new
    · rcases h.2 site old with identity | ⟨p,hp,eq⟩
      · exact Or.inl identity
      · exact Or.inr ⟨p,List.mem_append_left _ hp,eq⟩
    · rcases h'.2 site new with identity | ⟨p,hp,eq⟩
      · exact Or.inl identity
      · exact Or.inr ⟨p,List.mem_append_right _ hp,eq⟩

end AnalyticSite

open Classical in
/-- Concatenate the fixed profile data. The powers supplied here
are subsequently replaced by the prescribed common composite powers.
At the common boundary the equation and argument lists combine,
and the independent record order begins that of the continuation. -/
def PrefixData.appendSchema (D : PrefixData I) (H : PrefixData E)
    (hm : I.m=E.m) (hk : I.k=E.k) (hn : I.n=E.n) : PrefixData I :=
  let slots := congrArg₂ Nat.add hn hk
  let dims := congrArg₂ Shape hm hk
  { shape := D.shape ++ cast (congrArg List dims.symm) H.shape
    equations := fun a => D.equations a ++ if D.shape.length ≤ a then H.equations (a-D.shape.length) else []
    arguments := fun a => D.arguments a ++ if D.shape.length ≤ a then H.arguments (a-D.shape.length) else []
    generators := D.generators ∪ cast (congrArg (fun l => Finset (Space l)) hm.symm) H.generators
    powers := D.powers
    trial := D.trial
    graphDerivative := D.graphDerivative
    regularInverse := D.regularInverse
    recordOrder := fun j => if j < D.shape.length then D.recordOrder j else
      cast (congrArg (fun l => List (Fin l)) slots.symm) (H.recordOrder (j-D.shape.length))
    exogenousOrder := fun j => if j < D.shape.length then D.exogenousOrder j else
      cast (congrArg (fun l => List (Fin l)) slots.symm) (H.exogenousOrder (j-D.shape.length)) }

namespace Segment

set_option backward.isDefEq.respectTransparency false in
/-- Fixed data of both parts pays the composite structural data.
No choice of generators or argument germs depends on the later
accuracy of the second member. -/
theorem agrees_append_schema (C : Segment X I E) (S : Segment E E Z)
    (calculus : Packages.FormulaPacketClosure source)
    (D : PrefixData I) (H : PrefixData E) (hn : I.n=E.n)
    (first : D.agrees C) (last : H.agrees S) :
    (D.appendSchema H C.sameFlag C.sameFree hn).agrees (C.extend S) := by
  classical
  have same : I.frame=E.frame := by rw [← I.first_frame,← E.first_frame,C.earlier.same_first]
  rcases I with ⟨TagI,MI,KI,NI,dI,FI,bI,YI,AI,HI⟩
  rcases E with ⟨TagE,ME,KE,NE,dE,FE,bE,YE,AE,HE⟩
  change NI=NE at hn
  subst NE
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
  let profile := D.appendSchema H C.sameFlag C.sameFree rfl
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

#print axioms agrees_append_schema

end Segment
end Hilbert16.CleanRoom
