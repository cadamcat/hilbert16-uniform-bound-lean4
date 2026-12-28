import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakeningData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Restricting raw evaluation domains to retained rooms -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Every band room domain is open. -/
private theorem restrictRaw_isOpen_room {sign : Bool} (B : BandRoom sign) :
    IsOpen B.domain := by
  have height : Continuous (signedHeight sign) := continuous_const.mul Complex.continuous_im
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt (B.continuous_lower.comp Complex.continuous_re) height).inter
      (isOpen_lt height (B.continuous_upper.comp Complex.continuous_re)))

/-- The union, over both signs, of the band rooms whose index is at most `i`. -/
private def retainedRoomUnion {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (i : ℕ) : Set ℂ :=
  ⋃ (sign : Bool) (j : Fin m) (_ : j.val ≤ i), (T.geometry.room sign j).domain

private theorem retainedRoomUnion_isOpen {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (i : ℕ) :
    IsOpen (retainedRoomUnion T i) := by
  unfold retainedRoomUnion
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    restrictRaw_isOpen_room _

private theorem mem_retainedRoomUnion {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) {i : ℕ} {z : ℂ} :
    z ∈ retainedRoomUnion T i ↔
      ∃ (sign : Bool) (j : Fin m), j.val ≤ i ∧ z ∈ (T.geometry.room sign j).domain := by
  simp only [retainedRoomUnion, Set.mem_iUnion, exists_prop]

private theorem room_subset_retainedRoomUnion {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (sign : Bool) (j : Fin m) {i : ℕ} (hj : j.val ≤ i) :
    (T.geometry.room sign j).domain ⊆ retainedRoomUnion T i :=
  fun _ hz => (mem_retainedRoomUnion T).2 ⟨sign, j, hj, hz⟩

/-- Restricting a lifted evaluation to a smaller domain keeps its lift and its jets. -/
private def restrictLiftedEvaluation {Tag : Type} {n : ℕ} {g : LiftedFunction Tag n}
    {D D' : Set ℂ} {input : ℂ → ComplexSpace n} (E : LiftedEvaluation g D input)
    (h : D' ⊆ D) : LiftedEvaluation g D' input where
  lift := E.lift
  jet := E.jet
  locally_represented := fun z hz => by
    obtain ⟨W, r, hW, hzW, htag, hfun⟩ := E.locally_represented z (h hz)
    exact ⟨W, r, hW, hzW, htag, fun w hw => hfun w ⟨hw.1, h hw.2⟩⟩

/-- Raw evaluation domains may be restricted to rooms retaining the label's index.
Intersect each old domain with the open union of the rooms of indices at most the label index,
and retain its jets and local representatives. Requested band domains lie in this union. A
requested domain use of a main raw has owner equal to the label index, owner one below the
label index on a fringe, or a terminal label, so its guard gives the required inclusion.
Keep all backgrounds, background raws, logarithms, cutoffs and lifts unchanged.
Source: `04-calculus.tex:90–158,245–313`. -/
theorem PacketEvaluation.exists_raw_domains_in_retained_rooms_window {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketEvaluation C T) :
    ∃ E' : PacketEvaluation C T, E'.lift = E.lift ∧ E'.terminalLift = E.terminalLift ∧
      (∀ z, T.CoverAt E.domain E.backgroundRawDomain z →
        T.CoverAt E'.domain E'.backgroundRawDomain z) ∧
      ∀ sign α z, z ∈ E'.domain sign α →
        ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧
          z ∈ (T.geometry.room sign' j).domain := by
  refine ⟨{ E with
    domain := fun sign α => E.domain sign α ∩ retainedRoomUnion T α.1.val
    domain_open := fun sign α => (E.domain_open sign α).inter (retainedRoomUnion_isOpen T _)
    raw := fun sign α => restrictLiftedEvaluation (E.raw sign α) inter_subset_left
    requested_band := fun sign j α hmem z hz =>
      ⟨E.requested_band sign j α hmem hz, room_subset_retainedRoomUnion T sign j le_rfl
        (T.admittedRegion_subset_domain _ sign j .band hz)⟩
    requested_domains := ?_ }, rfl, rfl, ?_, ?_⟩
  · intro u hu hown
    have hE := E.requested_domains u hu hown
    have hle : u.owner.val ≤ u.label.1.val := by
      rcases hown with h | ⟨h, -⟩ | h
      · exact h.le
      · omega
      · have := u.owner.isLt
        omega
    cases hn : u.backgroundNode <;> simp only [hn] at hE ⊢
    · refine Set.subset_inter hE ?_
      intro z hz
      exact room_subset_retainedRoomUnion T u.sign u.owner hle
        (T.admittedRegion_subset_domain _ _ _ _ hz)
    · exact hE
  · intro z covered
    refine ⟨fun sign α demand => ⟨covered.1 sign α demand, ?_⟩, covered.2⟩
    rcases demand with ⟨j, p, rfl, _, hz⟩ | ⟨v, _, _, rfl, rfl, owned, hz⟩
    · exact room_subset_retainedRoomUnion T sign j le_rfl (T.ownerRegion_subset_domain _ _ _ hz)
    · have hle : v.owner.val ≤ v.label.1.val := by
        rcases owned with h | ⟨h, -⟩ | h
        · exact h.le
        · omega
        · have := v.owner.isLt
          omega
      exact room_subset_retainedRoomUnion T v.sign v.owner hle (T.ownerRegion_subset_domain _ _ _ hz)
  · intro sign α z hz
    exact (mem_retainedRoomUnion T).1 hz.2

/-- Forget the terminal lift and preservation of coverage after restriction.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,141–158. -/
theorem PacketEvaluation.exists_raw_domains_in_retained_rooms {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketEvaluation C T) :
    ∃ E' : PacketEvaluation C T, E'.lift = E.lift ∧
      ∀ sign α z, z ∈ E'.domain sign α →
        ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧
          z ∈ (T.geometry.room sign' j).domain := by
  obtain ⟨E', same, _, _, rooms⟩ := E.exists_raw_domains_in_retained_rooms_window
  exact ⟨E', same, rooms⟩

end Hilbert16.Blueprint
