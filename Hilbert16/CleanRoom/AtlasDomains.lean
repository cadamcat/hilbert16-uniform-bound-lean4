import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.RetestRooms
/-! # The common domain of a projected determination -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {Tag T : Type} {n N m k : ℕ} {F : FlagSignature m k}
  {f : LiftedFunction Tag n} {g : LiftedFunction T N}
  {mark : FlagLift F} {u : Tag} {v : T} {x : ComplexSpace n}
  {π : ComplexSpace N → ComplexSpace n}

/-- The domain of the old atlas at the selected mark. It is
independent of the lists and rooms of any later test.
Source: `04-calculus.tex:95–109,1107–1117`. -/
def atlasDomain (f : LiftedFunction Tag n) (mark : FlagLift F) : Set (ComplexSpace n) :=
  {x | ∃ r : f.Representative, HEq (f.tag r) mark ∧ x ∈ f.domain r}

theorem atlasDomain_open (f : LiftedFunction Tag n) (mark : FlagLift F) :
    IsOpen (atlasDomain f mark) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨r,lift,mem⟩
  filter_upwards [(f.domain_open r).mem_nhds mem] with y hy
  exact ⟨r,lift,hy⟩

theorem atlasDomain_iff (tag : HEq u mark) :
    x ∈ atlasDomain f mark ↔ Nonempty (RepresentativeAt f u x) := by
  constructor
  · rintro ⟨r,lift,mem⟩
    exact ⟨⟨r,mem,eq_of_heq (lift.trans tag.symm)⟩⟩
  · rintro ⟨r⟩
    exact ⟨r.representative,(heq_of_eq r.same_lift).trans tag,r.contains⟩

theorem evaluated_in_atlas {D : Set ℂ} {input : ℂ → ComplexSpace n}
    (E : LiftedEvaluation f D input) {z : ℂ} (sample : z ∈ D)
    (canonical : HEq E.lift mark) : input z ∈ atlasDomain f mark :=
  (atlasDomain_iff canonical).mpr ⟨(E.sample_representative sample).choose⟩

/-- On an overlapping old determination the actual refined
sample has both representatives, with equality of their germs.
No representative outside the old atlas is required.
Source: `04-calculus.tex:95–109,128–134,1107–1117`. -/
def onDetermination (π : ComplexSpace N → ComplexSpace n)
    (f : LiftedFunction Tag n) (g : LiftedFunction T N)
    (mark : FlagLift F) (v : T) (y : ComplexSpace N) : Prop :=
  π y ∈ atlasDomain f mark → ∃ u : Tag, HEq u mark ∧ Present π f g u v y

theorem onDetermination.at_sample {y : ComplexSpace N}
    (h : onDetermination π f g mark v y) (cont : ContinuousAt π y) (tag : HEq u mark)
    (old : RepresentativeAt f u (π y)) :
    ∃ new : RepresentativeAt g v y,
      g.value new.representative =ᶠ[𝓝 y] f.value old.representative ∘ π := by
  obtain ⟨a,prior,r,w,eq⟩ := h ((atlasDomain_iff tag).mpr ⟨old⟩)
  have markEq : a = u := eq_of_heq (prior.trans tag.symm)
  subst a
  refine ⟨w,?_⟩
  have localEq : f.value r.representative =ᶠ[𝓝 (π y)] f.value old.representative := by
    filter_upwards [(f.domain_open _).mem_nhds r.contains,
      (f.domain_open _).mem_nhds old.contains] with x hx hx'
    exact f.overlap _ _ (r.same_lift.trans old.same_lift.symm) ⟨hx,hx'⟩
  exact eq.trans (localEq.comp_tendsto cont)

#print axioms onDetermination.at_sample
#print axioms atlasDomain_open
#print axioms atlasDomain_iff
#print axioms evaluated_in_atlas
#print axioms onDetermination

end Hilbert16.CleanRoom.Refinement
