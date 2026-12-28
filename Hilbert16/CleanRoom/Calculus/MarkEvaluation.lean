import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.TagEvaluation
import Hilbert16.CleanRoom.Calculus.TagValue
import Hilbert16.ImplicitRoots.Defects
import Hilbert16.PacketCalculus.TriangularAnalytic
/-! # The evaluation of a core at the determinations of a test

A flag evaluation gives a determination for every band. With one more determination for the terminal labels, every raw
function of the core and of its backgrounds is evaluated at the points of the test whose input lies in the domain of a
representative with the determination of its band. When beyond a threshold the inputs at all requested occurrences lie in
such domains, this is an evaluation of the core, with the given bands and cutoffs.
Source: `03-separation.tex:78–112`; `04-calculus.tex:46–57,90–109,141–158,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}

/-- The points of a test whose input has a representative with one determination. -/
def markDomain (T : PacketTest F n b R) (g : LiftedFunction Tag (n + k)) (τ : Tag) : Set ℂ :=
  (T.ordinary.domain ∩ T.path.domain) ∩ T.input ⁻¹' liftedTagDomain g τ

theorem markDomain_open (T : PacketTest F n b R) (g : LiftedFunction Tag (n + k)) (τ : Tag) : IsOpen (markDomain T g τ) :=
  (testInput_contDiffOn T).continuousOn.isOpen_inter_preimage (T.ordinary.domain_open.inter T.path.domain_open)
    (liftedTagDomain_open g τ)

/-- The evaluation of a lifted function at one determination, on all points where it has a representative. -/
def markEvaluation (T : PacketTest F n b R) (g : LiftedFunction Tag (n + k)) (τ : Tag) :
    LiftedEvaluation g (markDomain T g τ) T.input :=
  tagEvaluation g τ (markDomain T g τ) T.input
    (fun _ hz => (Hilbert16.PacketCalculus.PacketTest.input_analyticAt T hz.1.1 hz.1.2).continuousAt) fun _ hz => hz.2

theorem mem_tagDomain {d : ℕ} {g : LiftedFunction Tag d} {τ : Tag} {x : ComplexSpace d} (h : Nonempty (RepresentativeAt g τ x)) :
    x ∈ liftedTagDomain g τ := ⟨h.some.representative, h.some.same_lift, h.some.contains⟩

theorem room_mem {T : PacketTest F n b R} {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    z ∈ T.ordinary.domain ∩ T.path.domain := ⟨(T.room_ordinary_range hz).1, T.geometry.path_domain sign j hz⟩

/-- Every evaluation at a determination has the derivatives of the function glued there. -/
theorem jet_of_mark {d : ℕ} {g g' : LiftedFunction Tag d} (same : g = g') {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (V : LiftedEvaluation g D input) {τ : Tag} (lift : V.lift = τ) {z : ℂ} (hz : z ∈ D) :
    input z ∈ liftedTagDomain g' τ ∧ ∀ w, V.jet w z = complexIndependentJet w (liftedTagValue g' τ) (input z) := by
  subst same lift
  obtain ⟨W, r, _, zW, tag, read⟩ := V.locally_represented z hz
  obtain ⟨dom, jets⟩ := read z ⟨zW, hz⟩
  refine ⟨⟨r, tag, dom⟩, fun w => (jets w).trans ?_⟩
  exact Hilbert16.ImplicitRoots.complexIndependentJet_congr (g.domain_open r) (fun y hy => (liftedTagValue_actual g tag hy).symm) w dom

section Marks

variable {C : PacketCore Tag F n b} {T : PacketTest F n b R}

/-- The determination of a label: the one of its band, or the terminal one. -/
def labelMark (mark : Bool → Fin m → Tag) (last : Bool → Tag) (sign : Bool) (α : PacketLabel m) : Tag :=
  if h : α.1.val < m then mark sign ⟨α.1.val, h⟩ else last sign

theorem labelMark_band (mark : Bool → Fin m → Tag) (last : Bool → Tag) (sign : Bool) (j : Fin m) (α : Space j.val) :
    labelMark mark last sign ⟨j.castSucc, α⟩ = mark sign j := dite_eq_left (show j.castSucc.val < m from j.isLt)

theorem labelMark_leaf (mark : Bool → Fin m → Tag) (last : Bool → Tag) (sign : Bool) (ν : Space m) :
    labelMark mark last sign (PacketLabel.leaf m ν) = last sign := dite_eq_right (lt_irrefl m)

/-- At a point of a test, the raw functions at all requested occurrences have representatives with the determinations of their
labels. Source: `03-separation.tex:91–98`; `04-calculus.tex:46–57,95–109,141–158`. -/
structure MarkedAt (C : PacketCore Tag F n b) (T : PacketTest F n b R) (mark : Bool → Fin m → Tag) (last : Bool → Tag) (z : ℂ) :
    Prop where
  main : ∀ sign α, T.MainDemandAt R sign α z → Nonempty (RepresentativeAt (C.raw sign α) (labelMark mark last sign α) (T.input z))
  background : ∀ v ∈ R.domainUses, ∀ l, v.backgroundNode = some l → v.Owned → z ∈ T.ownerRegion v.sign v.owner v.region →
    Nonempty (RepresentativeAt ((C.backgroundAtlas l).raw v.sign v.label) (labelMark mark last v.sign v.label) (T.input z))

theorem MainDemandAt.room {S : PacketRequest m n k b} {sign : Bool} {α : PacketLabel m} {z : ℂ} (h : T.MainDemandAt S sign α z) :
    ∃ sign j, z ∈ (T.geometry.room sign j).domain := by
  rcases h with ⟨j, _, _, _, hz⟩ | ⟨v, _, _, _, _, _, hz⟩
  · exact ⟨sign, j, T.ownerRegion_subset_domain _ _ _ hz⟩
  · exact ⟨v.sign, v.owner, T.ownerRegion_subset_domain _ _ _ hz⟩

/-- The evaluation of a core at the determinations of a flag evaluation and at terminal ones, on all points where the raw
functions have representatives there. Source: `03-separation.tex:78–112`; `04-calculus.tex:46–57,90–109,141–158,223–241`. -/
def markedEvaluation (seed : PacketFlagEvaluation C T) (last : Bool → Tag) (H : RateThreshold m)
    (ready : ∀ᶠ u in atTop, H.Ready T.path u) (covered : ∀ z : ℂ, T.InWindow H z.re → MarkedAt C T seed.lift last z) :
    PacketEvaluation C T :=
  seed.extend
    { domain := fun sign α => markDomain T (C.raw sign α) (labelMark seed.lift last sign α)
      domain_open := fun _ _ => markDomain_open _ _ _
      raw := fun sign α => markEvaluation T (C.raw sign α) (labelMark seed.lift last sign α)
      coverageThreshold := H
      coverage_ready := ready
      requested_band := fun sign j α asked z hz => by
        have demand : T.MainDemandAt R sign ⟨j.castSucc, α⟩ z := Or.inl ⟨j, α, rfl, asked, hz.1⟩
        exact ⟨room_mem (T.ownerRegion_subset_domain _ _ _ hz.1), mem_tagDomain ((covered z hz.2).main _ _ demand)⟩
      raw_lift := fun sign j α => labelMark_band _ _ sign j α
      backgroundRawDomain := fun l sign α => markDomain T ((C.backgroundAtlas l).raw sign α) (labelMark seed.lift last sign α)
      backgroundRawDomain_open := fun _ _ _ => markDomain_open _ _ _
      backgroundRaw := fun l sign α => markEvaluation T ((C.backgroundAtlas l).raw sign α) (labelMark seed.lift last sign α)
      backgroundRaw_lift := fun _ sign j α => labelMark_band _ _ sign j α
      terminalLift := last
      raw_terminal_lift := fun sign ν => labelMark_leaf _ _ sign ν
      backgroundRaw_terminal_lift := fun _ sign ν => labelMark_leaf _ _ sign ν
      background_zero_prefix := fun l sign j z hz => ⟨room_mem hz, by
        have := (jet_of_mark (C.background_raw_identity sign j l) (seed.background sign j l) (seed.background_lift sign j l) hz).1
        rwa [← labelMark_band seed.lift last sign j 0] at this⟩
      background_zero_value := fun l sign j w z hz => by
        have := (jet_of_mark (C.background_raw_identity sign j l) (seed.background sign j l) (seed.background_lift sign j l) hz).2 w
        rw [← labelMark_band seed.lift last sign j 0] at this
        exact this.symm
      requested_domains := fun v asked owned => by
        cases node : v.backgroundNode with
        | none =>
          exact fun z hz => ⟨room_mem (T.ownerRegion_subset_domain _ _ _ hz.1),
            mem_tagDomain ((covered z hz.2).main _ _ (Or.inr ⟨v, asked, node, rfl, rfl, owned, hz.1⟩))⟩
        | some l =>
          exact fun z hz => ⟨room_mem (T.ownerRegion_subset_domain _ _ _ hz.1),
            mem_tagDomain ((covered z hz.2).background v asked l node owned hz.1)⟩ }

variable (seed : PacketFlagEvaluation C T) (last : Bool → Tag) (H : RateThreshold m)
  (ready : ∀ᶠ u in atTop, H.Ready T.path u) (covered : ∀ z : ℂ, T.InWindow H z.re → MarkedAt C T seed.lift last z)

theorem markedEvaluation_flag : (markedEvaluation seed last H ready covered).flag = seed := rfl

/-- The marked evaluation covers all requested occurrences beyond the threshold. -/
theorem markedEvaluation_cover {z : ℂ} (hz : T.InWindow H z.re) :
    T.CoverAt (markedEvaluation seed last H ready covered).domain (markedEvaluation seed last H ready covered).backgroundRawDomain z := by
  refine ⟨fun sign α demand => ?_, fun v asked l node owned region => ?_⟩
  · obtain ⟨_, _, room⟩ := MainDemandAt.room demand
    exact ⟨room_mem room, mem_tagDomain ((covered z hz).main _ _ demand)⟩
  · exact ⟨room_mem (T.ownerRegion_subset_domain _ _ _ region), mem_tagDomain ((covered z hz).background v asked l node owned region)⟩

end Marks

#print axioms markedEvaluation
#print axioms markedEvaluation_cover

end Hilbert16.CleanRoom
