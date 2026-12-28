import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Restricting nonterminal raw domains to their own band rooms -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint

/-- A band room's domain is open: it is cut out by two strict inequalities between continuous
functions and a half-plane condition. -/
private theorem rawRoom_domain_isOpen {sign : Bool} (B : BandRoom sign) : IsOpen B.domain := by
  have hheight : Continuous (signedHeight sign) := by
    unfold signedHeight
    exact continuous_const.mul Complex.continuous_im
  have h1 : IsOpen {z : ℂ | B.start < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {z : ℂ | B.lower z.re < signedHeight sign z} :=
    isOpen_lt (B.continuous_lower.comp Complex.continuous_re) hheight
  have h3 : IsOpen {z : ℂ | signedHeight sign z < B.upper z.re} :=
    isOpen_lt hheight (B.continuous_upper.comp Complex.continuous_re)
  unfold BandRoom.domain
  exact h1.and (h2.and h3)

/-- The room that restricts a label: the domain of its own band for a nonterminal label,
and no restriction for a terminal label. -/
private def rawDomainRoom {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (sign : Bool) (ℓ : PacketLabel m) :
    Set ℂ :=
  if h : ℓ.1.val < m then (T.geometry.room sign ⟨ℓ.1.val, h⟩).domain else Set.univ

private theorem rawDomainRoom_isOpen {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (sign : Bool) (ℓ : PacketLabel m) :
    IsOpen (rawDomainRoom T sign ℓ) := by
  unfold rawDomainRoom
  split_ifs
  · exact rawRoom_domain_isOpen _
  · exact isOpen_univ

/-- A nonterminal label of band `j` is restricted to the domain of room `j`. -/
private theorem rawDomainRoom_castSucc {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (sign : Bool) (j : Fin m)
    (α : Space j.val) :
    rawDomainRoom T sign ⟨j.castSucc, α⟩ = (T.geometry.room sign j).domain := by
  show (if h : j.val < m then (T.geometry.room sign ⟨j.val, h⟩).domain else Set.univ) = _
  simp [j.isLt]

/-- Restricting a lifted evaluation to a smaller domain keeps its lift and jets: the
local representatives that cover the old domain also cover the new one. -/
private def restrictLiftedEvaluation {Tag : Type} {n : ℕ} {g : LiftedFunction Tag n}
    {D D' : Set ℂ} {input : ℂ → ComplexSpace n} (E : LiftedEvaluation g D input)
    (h : D' ⊆ D) : LiftedEvaluation g D' input where
  lift := E.lift
  jet := E.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hzW, hr, hrep⟩ := E.locally_represented z (h hz)
    exact ⟨W, r, hW, hzW, hr, fun w hw => hrep w ⟨hw.1, h hw.2⟩⟩

/-- The region of a finite domain use, as a set of the owner's band room. -/
private def useRegionSet {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (sign : Bool) (owner : Fin m) :
    PacketRegion → Set ℂ
  | .band => (T.geometry.room sign owner).domain
  | .collar => (T.geometry.room sign owner).collar
  | .fringe => (T.geometry.room sign owner).fringe

/-- Under the permitted cases of a request, the region of a use lies in the room of the
use's label: own band (the room contains its collar and fringe), the fringe of the
preceding band (which lies in the next room), or a terminal label (no restriction). -/
private theorem useRegionSet_subset_rawDomainRoom {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} (T : PacketTest F n b R) (sign : Bool)
    (owner : Fin m) (label : PacketLabel m) (reg : PacketRegion)
    (hcond : owner.val = label.1.val ∨ (owner.val + 1 = label.1.val ∧ reg = .fringe) ∨
      label.1.val = m) :
    useRegionSet T sign owner reg ⊆ rawDomainRoom T sign label := by
  by_cases hlt : label.1.val < m
  · have hroom : rawDomainRoom T sign label =
        (T.geometry.room sign ⟨label.1.val, hlt⟩).domain := by
      simp [rawDomainRoom, hlt]
    rw [hroom]
    rcases hcond with h | ⟨h, hreg⟩ | h
    · have hown : owner = ⟨label.1.val, hlt⟩ := Fin.ext h
      subst hown
      cases reg
      · exact Set.Subset.rfl
      · exact fun z hz => hz.1
      · exact fun z hz => hz.1
    · have hlt' : owner.val + 1 < m := by omega
      have hnext : (⟨owner.val + 1, hlt'⟩ : Fin m) = ⟨label.1.val, hlt⟩ := Fin.ext h
      subst hreg
      refine (T.geometry.fringe_overlap sign owner hlt').trans ?_
      rw [hnext]
    · exact absurd h (Nat.ne_of_lt hlt)
  · have hroom : rawDomainRoom T sign label = Set.univ := by
      simp [rawDomainRoom, hlt]
    rw [hroom]
    exact Set.subset_univ _

/-- An admitted point of a use's region lies in that region of the owner's room.
Source: 03-separation.tex:115–147. -/
private theorem admittedRegion_subset_useRegionSet {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} (T : PacketTest F n b R) (H : RateThreshold m)
    (sign : Bool) (owner : Fin m) (reg : PacketRegion) :
    T.admittedRegion H sign owner reg ⊆ useRegionSet T sign owner reg := by
  intro z hz
  cases reg with
  | band => exact BandRoom.belowSide_subset_domain _ hz.1
  | collar => exact hz.1
  | fringe => exact hz.1

/-- Restrict each nonterminal raw domain to its own band's room, keeping every lift and
background raw jet. For a label of depth `d < m`, intersect its old domain with
`(T.geometry.room sign ⟨d, hd⟩).domain`; keep terminal domains. Restrict each raw evaluation
by retaining its lift and jets and restricting `locally_represented`. Room domains are open
by continuity of lower and upper contours. All unchanged fields come from `E`.
For `requested_band` the own room is the intersecting room. For `requested_domains`, an
own-band use stays inside that room; a child use is on the preceding fringe, which is inside
the child's room by `fringe_overlap`; terminal uses are unchanged. These are exactly the three
permitted cases in the main-raw clause of `requested_domains`.
Source: `03-separation.tex:106–109,132–147`; `04-calculus.tex:90–109,141–158`. -/
theorem exists_evaluation_rawDomains_in_rooms_covered {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketEvaluation C T) :
    ∃ E' : PacketEvaluation C T,
      E'.lift = E.lift ∧
      (∀ l sign α w z, (E'.backgroundRaw l sign α).jet w z =
        (E.backgroundRaw l sign α).jet w z) ∧
      E'.terminalLift = E.terminalLift ∧
      (∀ z, T.CoverAt E.domain E.backgroundRawDomain z →
        T.CoverAt E'.domain E'.backgroundRawDomain z) ∧
      ∀ sign (j : Fin m) (α : Space j.val),
        E'.domain sign ⟨j.castSucc, α⟩ ⊆ (T.geometry.room sign j).domain := by
  refine ⟨{ domain := fun sign α => E.domain sign α ∩ rawDomainRoom T sign α
            domain_open := fun sign α =>
              (E.domain_open sign α).inter (rawDomainRoom_isOpen T sign α)
            raw := fun sign α => restrictLiftedEvaluation (E.raw sign α) Set.inter_subset_left
            coverageThreshold := E.coverageThreshold
            coverage_ready := E.coverage_ready
            requested_band := ?_
            lift := E.lift
            root_lifts := E.root_lifts
            raw_lift := E.raw_lift
            background := E.background
            logarithm := E.logarithm
            background_lift := E.background_lift
            logarithm_lift := E.logarithm_lift
            background_identity := E.background_identity
            logarithm_identity := E.logarithm_identity
            backgroundRawDomain := E.backgroundRawDomain
            backgroundRawDomain_open := E.backgroundRawDomain_open
            backgroundRaw := E.backgroundRaw
            backgroundRaw_lift := E.backgroundRaw_lift
            terminalLift := E.terminalLift
            raw_terminal_lift := E.raw_terminal_lift
            backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
            background_zero_prefix := E.background_zero_prefix
            background_zero_value := E.background_zero_value
            requested_domains := ?_
            cutoffDomain := E.cutoffDomain
            cutoff := E.cutoff }, rfl, fun _ _ _ _ _ => rfl, rfl, ?_, ?_⟩
  · intro sign j α hmem
    show T.admittedRegion E.coverageThreshold sign j .band ⊆
      E.domain sign ⟨j.castSucc, α⟩ ∩ rawDomainRoom T sign ⟨j.castSucc, α⟩
    rw [rawDomainRoom_castSucc]
    exact Set.subset_inter (E.requested_band sign j α hmem)
      (admittedRegion_subset_useRegionSet T E.coverageThreshold sign j .band)
  · intro u hu
    have hE := E.requested_domains u hu
    cases hb : u.backgroundNode with
    | none =>
      rw [hb] at hE
      dsimp only at hE ⊢
      intro hcond
      exact Set.subset_inter (hE hcond)
        ((admittedRegion_subset_useRegionSet T E.coverageThreshold u.sign u.owner u.region).trans
          (useRegionSet_subset_rawDomainRoom T u.sign u.owner u.label u.region hcond))
    | some l =>
      rw [hb] at hE
      exact hE
  · intro z covered
    refine ⟨fun sign α demand => ⟨covered.1 sign α demand, ?_⟩, covered.2⟩
    rcases demand with ⟨j, p, rfl, _, hz⟩ | ⟨v, _, _, rfl, rfl, owned, hz⟩
    · change z ∈ rawDomainRoom T sign ⟨j.castSucc, p⟩
      rw [rawDomainRoom_castSucc]
      exact BandRoom.belowSide_subset_domain _ hz
    · apply useRegionSet_subset_rawDomainRoom T v.sign v.owner v.label v.region owned
      cases hreg : v.region <;> rw [hreg] at hz
      · exact BandRoom.belowSide_subset_domain _ hz
      · exact hz
      · exact hz
  · intro sign j α z hz
    have hz2 : z ∈ rawDomainRoom T sign ⟨j.castSucc, α⟩ := hz.2
    rw [rawDomainRoom_castSucc] at hz2
    exact hz2

/-- Forget the terminal lift and pointwise coverage after restriction.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,141–158. -/
theorem exists_evaluation_rawDomains_in_rooms {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketEvaluation C T) :
    ∃ E' : PacketEvaluation C T,
      E'.lift = E.lift ∧
      (∀ l sign α w z, (E'.backgroundRaw l sign α).jet w z =
        (E.backgroundRaw l sign α).jet w z) ∧
      ∀ sign (j : Fin m) (α : Space j.val),
        E'.domain sign ⟨j.castSucc, α⟩ ⊆ (T.geometry.room sign j).domain := by
  obtain ⟨E', same, bg, _, _, rooms⟩ := exists_evaluation_rawDomains_in_rooms_covered E
  exact ⟨E', same, bg, rooms⟩

end Hilbert16.AdditiveA
