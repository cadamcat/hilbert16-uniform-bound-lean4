import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakeningData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Free inputs far along the paths of controlled families

A controlled family has common bounds throughout each member's full forward domain beginning at the prescribed backstep,
with common constants of the flag inequalities, once the finitely many numerical rate and gap inequalities of the
request hold there past one common far threshold (`03-separation.tex:92–98`; `04-calculus.tex:46–55,66–72`). The far
threshold is expressed in these inequalities on the full forward domain, not by the eventual entry of each test into a
smaller room (`07-regular.tex:598–603`). So a set of free inputs is reached far along the paths (`FarPathFree`) when
for every request there is a refinement such that for every request refining it and every controlled family of that
request there is one common far threshold (`CommonFar`: rate and gap expressions only) with the free input of every
member in the set at every time strictly past the prescribed backstep before its working anchor at which the threshold
holds. The threshold comes after the family, as it reads the common bounds of the family, and before the member and
the time; there is no start chosen for a path.

The property passes to larger sets (`FarPathFree.mono`) and, since it holds for every request refining the refinement,
to finite intersections (`FarPathFree.inter`, `FarPathFree.iInter`); the positive orthant has it
(`farPathFree_positive`). A common far threshold is met along every member from some time on
(`CommonFar.eventually_ready`), so far free inputs keep every member of a controlled family of a refining request from
some time on (`FarPathFree.eventually`).
Source: `02-flags.tex:288–336`; `03-separation.tex:78–112`; `04-calculus.tex:46–72`; `07-regular.tex:593–603`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ}

/-- The free inputs of a set are reached far along the paths of controlled families: for every request there is a
refinement such that for every request refining it and every controlled family of that request there is one common far
threshold with the free input of every member in the set at every time strictly past the prescribed backstep before
its working anchor at which the threshold holds.
Source: `03-separation.tex:92–98`; `04-calculus.tex:46–55,66–72`; `07-regular.tex:598–603`. -/
def FarPathFree (F : FlagSignature m k) (b : Space n) (W : Set (Space k)) : Prop :=
  ∀ R : PacketRequest m n k b, ∃ R' : PacketRequest m n k b, R.Refines R' ∧
    ∀ (R'' : PacketRequest m n k b) (ι : Type) (A : ControlledPacketTests F b R'' ι), R'.Refines R'' →
      ∃ far : RateThreshold m, CommonFar A far ∧
        ∀ (i : ι) (u : ℝ), (A.test i).workingAnchor - R''.backstep < u → far.Ready (A.test i).path u →
          (fun j : Fin k => (Complex.exp ((A.test i).path.freeLog u j)).re) ∈ W

variable {F : FlagSignature m k} {b : Space n}

/-- Far free inputs in a set are far free inputs in every larger set. -/
theorem FarPathFree.mono {W W' : Set (Space k)} (h : FarPathFree F b W) (sub : W ⊆ W') : FarPathFree F b W' :=
  fun R => by
    obtain ⟨R', refines, families⟩ := h R
    refine ⟨R', refines, fun R'' ι A w => ?_⟩
    obtain ⟨far, common, inside⟩ := families R'' ι A w
    exact ⟨far, common, fun i u past ready => sub (inside i u past ready)⟩

/-- Every free input lies in the whole space, past the empty threshold. -/
theorem farPathFree_univ (F : FlagSignature m k) (b : Space n) : FarPathFree F b univ := fun R =>
  ⟨R, PacketRequest.refines_refl R, fun _ _ _ _ => ⟨⟨[]⟩, CommonFar.nil, fun _ _ _ _ => mem_univ _⟩⟩

/-- Far free inputs in two sets are far free inputs in their intersection: the second refinement is taken over the
first, and the two thresholds are joined. -/
theorem FarPathFree.inter {W W' : Set (Space k)} (h : FarPathFree F b W) (h' : FarPathFree F b W') :
    FarPathFree F b (W ∩ W') := fun R => by
  obtain ⟨R₀, refines₀, families₀⟩ := h R
  obtain ⟨R₁, refines₁, families₁⟩ := h' R₀
  refine ⟨R₁, refines₀.trans refines₁, fun R'' ι A w => ?_⟩
  obtain ⟨far₀, common₀, inside₀⟩ := families₀ R'' ι A (refines₁.trans w)
  obtain ⟨far₁, common₁, inside₁⟩ := families₁ R'' ι A w
  refine ⟨⟨far₀.comparisons ++ far₁.comparisons⟩, common₀.append common₁, fun i u past ready => ?_⟩
  obtain ⟨ready₀, ready₁⟩ := (RateThreshold.ready_append far₀ far₁).mp ready
  exact ⟨inside₀ i u past ready₀, inside₁ i u past ready₁⟩

/-- Far free inputs in finitely many sets are far free inputs in their intersection. -/
theorem FarPathFree.iInter {I : Type} [Fintype I] {W : I → Set (Space k)} (h : ∀ i, FarPathFree F b (W i)) :
    FarPathFree F b (⋂ i, W i) := by
  classical
  have finite (J : Finset I) : FarPathFree F b (⋂ i ∈ J, W i) := by
    induction J using Finset.induction_on with
    | empty => simpa using farPathFree_univ F b
    | @insert i J _ ih =>
      refine ((h i).inter ih).mono fun v hv => mem_iInter₂.mpr fun j hj => ?_
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hv.1
      · exact mem_iInter₂.mp hv.2 j hj
  simpa using finite Finset.univ

/-- The positive orthant is reached past the empty threshold: past the backstep the free logarithms of a member are
real, since its path starts before the backstep. Source: `02-flags.tex:288–336`. -/
theorem farPathFree_positive (F : FlagSignature m k) (b : Space n) : FarPathFree F b {v | ∀ j, 0 < v j} := fun R =>
  ⟨R, PacketRequest.refines_refl R, fun _ _ A _ => ⟨⟨[]⟩, CommonFar.nil, fun i u past _ => by
    intro j
    show 0 < (Complex.exp ((A.test i).path.freeLog u j)).re
    rw [Complex.exp_re, (A.test i).path.freeLog_real u ((A.test i).path_backstep.trans_lt past) j,
      Real.cos_zero, mul_one]
    exact Real.exp_pos _⟩⟩

/-- At one refinement with a common far threshold for every controlled family of every request refining it, every
member of such a family keeps its free input in the set from some time on. Source: `04-calculus.tex:46–72`. -/
theorem farPath_family_eventually {W : Set (Space k)} {R' : PacketRequest m n k b}
    (families : ∀ (R'' : PacketRequest m n k b) (ι : Type) (A : ControlledPacketTests F b R'' ι), R'.Refines R'' →
      ∃ far : RateThreshold m, CommonFar A far ∧
        ∀ (i : ι) (u : ℝ), (A.test i).workingAnchor - R''.backstep < u → far.Ready (A.test i).path u →
          (fun j : Fin k => (Complex.exp ((A.test i).path.freeLog u j)).re) ∈ W)
    {Q : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b Q ι) (w : R'.Refines Q) (i : ι) :
    ∃ s : ℝ, ∀ u : ℝ, s < u → (fun j : Fin k => (Complex.exp ((A.test i).path.freeLog u j)).re) ∈ W := by
  obtain ⟨far, common, inside⟩ := families Q ι A w
  obtain ⟨s, hs⟩ := eventually_atTop.mp ((common.eventually_ready i).and
    (eventually_gt_atTop ((A.test i).workingAnchor - Q.backstep)))
  exact ⟨s, fun u hu => inside i u (hs u hu.le).2 (hs u hu.le).1⟩

/-- Far free inputs keep every member of every controlled family of a request refining the refinement from some time
on. Source: `04-calculus.tex:46–72`. -/
theorem FarPathFree.eventually {W : Set (Space k)} (h : FarPathFree F b W) (R : PacketRequest m n k b) :
    ∃ R' : PacketRequest m n k b, R.Refines R' ∧ ∀ {Q : PacketRequest m n k b} {ι : Type}
      (A : ControlledPacketTests F b Q ι), R'.Refines Q → ∀ i, ∃ s : ℝ, ∀ u : ℝ, s < u →
        (fun j : Fin k => (Complex.exp ((A.test i).path.freeLog u j)).re) ∈ W := by
  obtain ⟨R', refines, families⟩ := h R
  exact ⟨R', refines, fun {Q} {ι} A w i => farPath_family_eventually families A w i⟩

#print axioms FarPathFree.mono
#print axioms farPathFree_univ
#print axioms FarPathFree.inter
#print axioms FarPathFree.iInter
#print axioms farPathFree_positive
#print axioms farPath_family_eventually
#print axioms FarPathFree.eventually

end Hilbert16.CleanRoom
