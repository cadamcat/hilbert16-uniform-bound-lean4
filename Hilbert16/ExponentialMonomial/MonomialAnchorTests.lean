import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.AffineSourceEvaluation
import Hilbert16.ExponentialMonomial.DisplayedRegime
import Hilbert16.FlagContours.Buffered
import Hilbert16.FlagPaths.PathConstruction
import Hilbert16.ExponentialMonomial.TaylorCoverage
/-!
# Anchor tests for the displayed exponential monomial

Independent tests are built directly from the target sequence: the targets
carry their own saturated flag, so flag path construction supplies
diverging paths re-anchored at the target points, rooms extend anchor
neighborhoods inside tag-matched representative domains, and evaluations
read off the covering representatives. For an off-path Taylor coefficient,
each requested background factor is taken at the actual point of the
owning band or at a point of the preceding fringe.
Source: 04-calculus.tex:704–794; 02-flags.tex:288–350.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest
open Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem nonempty_representativeAt_of_eq {Tag : Type} {d : ℕ}
    {g k : LiftedFunction Tag d} (h : g = k) (lift : Tag) (x : ComplexSpace d)
    (hk : Nonempty (RepresentativeAt k lift x)) :
    Nonempty (RepresentativeAt g lift x) := by
  subst h
  exact hk

private theorem ordinaryProjection_test_input {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (z : ℂ) :
    ordinaryProjection (T.input z) = T.ordinary.value z := by
  funext j
  simp [ordinaryProjection, ordinaryProjectionCLM, PacketTest.input]

private theorem displayedTestBandSource {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (T.geometry.room sign j).domain) :
    z ∈ T.ordinary.domain ∩ T.path.domain :=
  ⟨(T.room_ordinary_range hz).1, T.geometry.path_domain sign j hz⟩

private theorem displayedTestRegionDomain {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (u : PacketDomainUse m) (z : ℂ)
    (hz : z ∈ match u.region with
      | .band => (T.geometry.room u.sign u.owner).domain
      | .collar => (T.geometry.room u.sign u.owner).collar
      | .fringe => (T.geometry.room u.sign u.owner).fringe) :
    z ∈ (T.geometry.room u.sign u.owner).domain := by
  cases h : u.region with
  | band => simpa only [h] using hz
  | collar =>
    exact (show z ∈ (T.geometry.room u.sign u.owner).collar by simpa only [h] using hz).1
  | fringe =>
    exact (show z ∈ (T.geometry.room u.sign u.owner).fringe by simpa only [h] using hz).1

/-- The rooms on which a displayed raw label is evaluated: the room of its own
band for a band label, the union of the band rooms for a leaf label. The
displayed raws are local formulas in the current scales, which the test
geometry determines on the rooms. -/
def displayedLabelRoom {W : PacketRequest m n k b} (TW : PacketTest F n b W)
    (sign : Bool) (α : PacketLabel m) : Set ℂ :=
  if h : α.1.val < m then (TW.geometry.room sign ⟨α.1.val, h⟩).domain
  else ⋃ j, (TW.geometry.room sign j).domain

theorem displayedLabelRoom_open {W : PacketRequest m n k b} (TW : PacketTest F n b W)
    (sign : Bool) (α : PacketLabel m) : IsOpen (displayedLabelRoom TW sign α) := by
  unfold displayedLabelRoom
  split
  · exact (TW.geometry.room sign _).domain_open
  · exact isOpen_iUnion fun j => (TW.geometry.room sign j).domain_open

theorem mem_displayedLabelRoom_band {W : PacketRequest m n k b} (TW : PacketTest F n b W)
    (sign : Bool) (j : Fin m) (α : Space j.val) {z : ℂ}
    (hz : z ∈ (TW.geometry.room sign j).domain) :
    z ∈ displayedLabelRoom TW sign ⟨j.castSucc, α⟩ := by
  unfold displayedLabelRoom
  rw [dif_pos (show (⟨j.castSucc, α⟩ : PacketLabel m).1.val < m from j.isLt)]
  exact hz

theorem displayedLabelRoom_band {W : PacketRequest m n k b} (TW : PacketTest F n b W)
    (sign : Bool) (j : Fin m) (α : Space j.val) :
    displayedLabelRoom TW sign ⟨j.castSucc, α⟩ = (TW.geometry.room sign j).domain := by
  unfold displayedLabelRoom
  rw [dif_pos (show (⟨j.castSucc, α⟩ : PacketLabel m).1.val < m from j.isLt)]
  rfl

/-- A requested use of a raw label lies in the rooms of the label. -/
theorem displayedUse_labelRoom {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (u : PacketDomainUse m) (z : ℂ)
    (hvalid : u.owner.val = u.label.1.val ∨
      (u.owner.val + 1 = u.label.1.val ∧ u.region = .fringe) ∨ u.label.1.val = m)
    (hz : z ∈ match u.region with
      | .band => (T.geometry.room u.sign u.owner).domain
      | .collar => (T.geometry.room u.sign u.owner).collar
      | .fringe => (T.geometry.room u.sign u.owner).fringe) :
    z ∈ displayedLabelRoom T u.sign u.label := by
  have hzroom := displayedTestRegionDomain T u z hz
  unfold displayedLabelRoom
  split
  · rename_i h
    rcases hvalid with h1 | ⟨h2, hreg⟩ | h3
    · have he : (⟨u.label.1.val, h⟩ : Fin m) = u.owner := Fin.ext h1.symm
      rw [he]
      exact hzroom
    · have hfr : z ∈ (T.geometry.room u.sign u.owner).fringe := by
        simpa only [hreg] using hz
      have he : (⟨u.owner.val + 1, h2 ▸ h⟩ : Fin m) = ⟨u.label.1.val, h⟩ := Fin.ext h2
      rw [← he]
      exact T.geometry.fringe_overlap u.sign u.owner (h2 ▸ h) hfr
    · omega
  · exact Set.mem_iUnion.mpr ⟨u.owner, hzroom⟩

/-- Covered domain for a raw label of `displayedCore F C γ scaleCoeff scaleRep`. -/
def displayedCoveredDomain (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {W : PacketRequest m n k b} (TW : PacketTest F n b W)
    (depthLift : Bool → Fin (m + 1) → Tag)
    (sign : Bool) (α : PacketLabel m) : Set ℂ :=
  {z | z ∈ (TW.ordinary.domain ∩ TW.path.domain) ∩ displayedLabelRoom TW sign α ∧
    Nonempty (RepresentativeAt
      ((displayedCore F C γ scaleCoeff scaleRep).raw sign α)
      (depthLift sign α.1)
      (TW.input z))}

theorem displayedCoveredDomain_open (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {W : PacketRequest m n k b} (TW : PacketTest F n b W)
    (depthLift : Bool → Fin (m + 1) → Tag)
    (sign : Bool) (α : PacketLabel m) :
    IsOpen (displayedCoveredDomain F C γ scaleCoeff scaleRep TW depthLift sign α) :=
  sourceCoverageDomain_open
    ((displayedCore F C γ scaleCoeff scaleRep).raw sign α)
    ((TW.ordinary.domain ∩ TW.path.domain) ∩ displayedLabelRoom TW sign α)
    ((TW.ordinary.domain_open.inter TW.path.domain_open).inter
      (displayedLabelRoom_open TW sign α))
    TW.input
    (TW.input_continuousOn.mono fun _ hz => hz.1)
    (depthLift sign α.1)

theorem displayedCoveredDomain_continuous (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {W : PacketRequest m n k b} (TW : PacketTest F n b W)
    (depthLift : Bool → Fin (m + 1) → Tag)
    (sign : Bool) (α : PacketLabel m) :
    ContinuousOn TW.input
      (displayedCoveredDomain F C γ scaleCoeff scaleRep TW depthLift sign α) :=
  TW.input_continuousOn.mono fun _ hz => hz.1.1

/-- The factor of a used band label is read below its own side, also
when the label is requested on a preceding fringe.
Source: 02-flags.tex:581–634 and 03-separation.tex:115–147. -/
theorem displayedUse_belowSide {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (v : PacketDomainUse m) (j : Fin m)
    (level : j.val = v.label.1.val) (owned : v.Owned) {z : ℂ}
    (hz : z ∈ T.ownerRegion v.sign v.owner v.region) :
    z ∈ (T.geometry.room v.sign j).belowSide := by
  rcases owned with own | ⟨next, fr⟩ | last
  · have e : j = v.owner := Fin.ext (level.trans own.symm)
    subst j
    cases reg : v.region with
    | band => rw [reg] at hz; exact hz
    | fringe => rw [reg] at hz; exact BandRoom.fringe_subset_belowSide _ hz
    | collar =>
      rw [reg] at hz
      change z ∈ (T.geometry.room v.sign v.owner).collar at hz
      have side := (T.geometry.room v.sign v.owner).side_positive z.re hz.1.1
      have ordered := (T.geometry.room v.sign v.owner).ordered z.re hz.1.1
      exact ⟨hz.1, by linarith [(abs_lt.mp hz.2).2, ordered.2.1]⟩
  · rw [fr] at hz
    change z ∈ (T.geometry.room v.sign v.owner).fringe at hz
    have eq : v.owner.val + 1 = j.val := next.trans level.symm
    have hl : v.owner.val + 1 < m := eq.symm ▸ j.isLt
    have hj : (⟨v.owner.val + 1, hl⟩ : Fin m) = j := Fin.ext eq
    rw [← hj]
    have room := T.geometry.fringe_overlap v.sign v.owner hl hz
    have hs : T.geometry.commonStart < z.re := by
      simpa only [T.geometry.common_start] using hz.1.1
    have hn := T.geometry.contours_nested v.sign v.owner hl z.re hs
    have hp := (T.geometry.room v.sign v.owner).side_positive z.re hz.1.1
    have hc := (T.geometry.room v.sign ⟨v.owner.val + 1, hl⟩).collar_positive z.re room.1
    have hq := (T.geometry.room v.sign ⟨v.owner.val + 1, hl⟩).side_positive z.re room.1
    have ho := (T.geometry.room v.sign ⟨v.owner.val + 1, hl⟩).ordered z.re room.1
    exact ⟨room, by linarith [hz.2.2, ho.2.1]⟩
  · exact (j.isLt.ne (level.trans last)).elim

/-- All Taylor factors at the selected point have their original
background representatives. Source: 03-separation.tex:91–147 and
04-calculus.tex:95–109,315–354. -/
theorem displayedTaylorFactors_evaluated (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T) (sign : Bool) (band : Fin m)
    (α : Space band.val)
    (hp : ∀ u ∈ taylorFactorUses C γ (sign, ⟨band.castSucc, α⟩),
      u ∈ (displayedSourceRequest F C γ scaleCoeff scaleRep R).domainUses)
    {z : ℂ} (cover : T.CoverAt E.domain E.backgroundRawDomain z)
    (hz : z ∈ (T.geometry.room sign band).belowSide) :
    ∀ f ∈ termFactors (labelTerms C γ sign band.val band.isLt.le α),
      z ∈ E.backgroundRawDomain f.1 sign ⟨band.castSucc, f.2⟩ := by
  intro f hf
  have hu : PacketDomainUse.mk sign ⟨band.castSucc, f.2⟩ (some f.1) ⟨band.val, band.isLt⟩
      PacketRegion.band ∈ taylorFactorUses C γ (sign, ⟨band.castSucc, α⟩) := by
    unfold taylorFactorUses
    rw [dif_pos (show ((sign, (⟨band.castSucc, α⟩ : PacketLabel m)) : Bool × PacketLabel m).2.1.val < m
      from band.isLt)]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨f, Finset.mem_toList.mpr hf, rfl⟩)
  exact cover.2 _ (hRQ.2.2.2.1 _ (hp _ hu)) f.1 rfl (Or.inl rfl) hz

open Classical in
/-- For an off-path Taylor label use the actual open domains of its
finite list of background factors, including the zero prefixes.
Source: 04-calculus.tex:95–109,245–268,315–354. -/
def displayedFactorRegion {C : PacketCore Tag F n b} {Q : PacketRequest m n k b}
    {T : PacketTest F n b Q} (E : PacketEvaluation C T) (γ : Space m)
    (sign : Bool) (α : PacketLabel m) : Set ℂ :=
  if α.1.val = 0 ∨ α.1.val = m ∨ labelAgrees γ α then Set.univ
  else ⋂ u ∈ (taylorFactorUses C γ (sign, α)).toFinset,
    match u.backgroundNode with
    | none => Set.univ
    | some l => E.backgroundRawDomain l u.sign u.label

/-- Each label uses a finite intersection of open input domains.
Source: 04-calculus.tex:95–109,245–268,315–354. -/
theorem displayedFactorRegion_open {C : PacketCore Tag F n b} {Q : PacketRequest m n k b}
    {T : PacketTest F n b Q} (E : PacketEvaluation C T) (γ : Space m)
    (sign : Bool) (α : PacketLabel m) : IsOpen (displayedFactorRegion E γ sign α) := by
  classical
  unfold displayedFactorRegion
  split
  · exact isOpen_univ
  · apply isOpen_biInter_finset
    intro u _
    cases h : u.backgroundNode with
    | none => exact isOpen_univ
    | some l => exact E.backgroundRawDomain_open l u.sign u.label

/-- Every off-path factor is read at the owner of the actual label.
When reading a child on the preceding fringe the point is already below
the child's side. Source: 02-flags.tex:581–634, 03-separation.tex:91–147
and 04-calculus.tex:95–109,315–354. -/
theorem displayedFactorRegion_of_cover {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (γ : Space m) (sign : Bool) (α : PacketLabel m) {z : ℂ}
    (cover : T.CoverAt E.domain E.backgroundRawDomain z)
    (used : ∀ u ∈ taylorFactorUses C γ (sign, α), u ∈ Q.domainUses)
    (below : ∀ j : Fin m, j.val = α.1.val → z ∈ (T.geometry.room sign j).belowSide) :
    z ∈ displayedFactorRegion E γ sign α := by
  classical
  unfold displayedFactorRegion
  split
  · exact Set.mem_univ _
  · refine Set.mem_iInter.mpr fun u => Set.mem_iInter.mpr fun hu => ?_
    have h := List.mem_toFinset.mp hu
    have huQ := used u h
    unfold taylorFactorUses at h
    split_ifs at h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨f, _, rfl⟩ := List.mem_map.mp h
        exact cover.2 _ huQ f.1 rfl (Or.inl rfl) (below _ rfl)
      · obtain ⟨l, _, rfl⟩ := List.mem_map.mp h
        exact cover.2 _ huQ l rfl (Or.inl rfl) (below _ rfl)
    · cases h

/-- A factor of a used label is evaluated on the owning region of that use.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,315–354. -/
theorem displayedFactorRegion_of_owned_use {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (γ : Space m) (v : PacketDomainUse m) (main : v.backgroundNode = none) (owned : v.Owned)
    {z : ℂ} (cover : T.CoverAt E.domain E.backgroundRawDomain z)
    (used : ∀ u ∈ taylorFactorUsesAt C γ v, u ∈ Q.domainUses)
    (point : z ∈ T.ownerRegion v.sign v.owner v.region) :
    z ∈ displayedFactorRegion E γ v.sign v.label := by
  classical
  have read (l : Fin m) (β : Space v.label.1.val) (j : Fin m)
      (factor : (⟨v.sign, ⟨v.label.1, β⟩, some l, j, .band⟩ : PacketDomainUse m) ∈
        taylorFactorUses C γ (v.sign, v.label)) :
      z ∈ E.backgroundRawDomain l v.sign ⟨v.label.1, β⟩ := by
    let u : PacketDomainUse m := ⟨v.sign, ⟨v.label.1, β⟩, some l, v.owner, v.region⟩
    have readAt : u ∈ taylorFactorUsesAt C γ v := by
      unfold taylorFactorUsesAt
      rw [if_pos main]
      exact List.mem_map.mpr ⟨_, factor, rfl⟩
    exact cover.2 u (used u readAt) l rfl owned point
  unfold displayedFactorRegion
  split
  · exact Set.mem_univ _
  · refine Set.mem_iInter.mpr fun u => Set.mem_iInter.mpr fun hu => ?_
    have factor := List.mem_toFinset.mp hu
    unfold taylorFactorUses at factor
    split_ifs at factor
    · rcases List.mem_append.mp factor with raw | zero
      · obtain ⟨f, _, rfl⟩ := List.mem_map.mp raw
        exact read f.1 f.2 _ (List.mem_toFinset.mp hu)
      · obtain ⟨l, _, rfl⟩ := List.mem_map.mp zero
        exact read l 0 _ (List.mem_toFinset.mp hu)
    · exact (List.not_mem_nil factor).elim

/-- Membership of an off-path raw exposes each Taylor factor at that
very point. Source: 04-calculus.tex:95–109,315–354. -/
theorem displayedFactorRegion_factor {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (γ : Space m) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hj : j.val ≠ 0) (off : ¬ labelAgrees γ ⟨j.castSucc, α⟩)
    {z : ℂ} (hz : z ∈ displayedFactorRegion E γ sign ⟨j.castSucc, α⟩) :
    ∀ f ∈ termFactors (labelTerms C γ sign j.val j.isLt.le α),
      z ∈ E.backgroundRawDomain f.1 sign ⟨j.castSucc, f.2⟩ := by
  classical
  intro f hf
  unfold displayedFactorRegion at hz
  rw [if_neg (by
    rintro (h | h | h)
    · exact hj h
    · exact j.isLt.ne h
    · exact off h)] at hz
  let v : PacketDomainUse m := ⟨sign, ⟨j.castSucc, f.2⟩, some f.1, j, .band⟩
  have hv : v ∈ taylorFactorUses C γ (sign, ⟨j.castSucc, α⟩) := by
    unfold taylorFactorUses
    rw [dif_pos (show j.castSucc.val < m from j.isLt)]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨f, Finset.mem_toList.mpr hf, rfl⟩)
  exact Set.mem_iInter.mp (Set.mem_iInter.mp hz v) (List.mem_toFinset.mpr hv)

/-- Push a base `PacketEvaluation C T` on a request `Q` refining
`displayedSourceRequest F C γ scaleCoeff scaleRep R` forward to a
`PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep)` on the merged
request `displayedMergeRequest F C γ scaleCoeff scaleRep R Q`.
Source: 04-calculus.tex:315–354,704–794. -/
private def displayedEvaluationWithCoverage (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T) :
    {out : PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep)
      (T.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q hRQ)) //
      (∀ z, T.CoverAt E.domain E.backgroundRawDomain z →
        (T.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q hRQ)).CoverAt
          out.domain out.backgroundRawDomain z) ∧
      ∀ sign α word z, z ∉ out.domain sign α → (out.raw sign α).jet word z = 0 } := by
  let hWQ := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q hRQ
  let TW := T.weaken hWQ
  let EW := E.weaken hWQ
  let depthLift : Bool → Fin (m + 1) → Tag :=
    fun sign => Fin.lastCases (E.terminalLift sign) (fun j => E.lift sign j)
  have hbandLift : ∀ sign (j : Fin m), depthLift sign j.castSucc = EW.lift sign j := by
    intro sign j
    simp [depthLift, EW, PacketEvaluation.weaken]
  let dom := fun sign α =>
    displayedCoveredDomain F C γ scaleCoeff scaleRep TW depthLift sign α ∩
      displayedFactorRegion E γ sign α
  have opened : ∀ sign α, IsOpen (dom sign α) := fun sign α =>
    (displayedCoveredDomain_open F C γ scaleCoeff scaleRep TW depthLift sign α).inter
      (displayedFactorRegion_open E γ sign α)
  have cont : ∀ sign α, ContinuousOn TW.input (dom sign α) := fun sign α =>
    (displayedCoveredDomain_continuous F C γ scaleCoeff scaleRep TW depthLift sign α).mono
      Set.inter_subset_left
  have hrequestedBand : ∀ sign (j : Fin m) (α : Space j.val),
      (sign, ⟨j.castSucc, α⟩) ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).labels →
      ∀ z ∈ (TW.geometry.room sign j).belowSide,
        T.CoverAt E.domain E.backgroundRawDomain z →
        z ∈ dom sign ⟨j.castSucc, α⟩ := by
    intro sign j α _hlabel z below cover
    have hz := below.1
    refine ⟨?_, displayedFactorRegion_of_cover E γ sign ⟨j.castSucc, α⟩ cover
      (fun u hu => hRQ.2.2.2.1 _
        (taylorFactorUses_subset_of_label F C γ scaleCoeff scaleRep R _hlabel u hu))
      (fun d hd => by
        have eq : d = j := Fin.ext hd
        subst d
        exact T.ownerRegion_weaken_subset hWQ sign j .band below)⟩
    refine ⟨⟨displayedTestBandSource TW sign j z hz, mem_displayedLabelRoom_band TW sign j α hz⟩,
      ?_⟩
    replace hz : z ∈ (T.geometry.room sign j).domain := T.weaken_domain_subset hWQ hz
    by_cases hj : j.val = 0
    · have hjF : j = C.firstBand := Fin.ext (hj.trans C.firstBand_zero.symm)
      have hraw : (displayedCore F C γ scaleCoeff scaleRep).raw sign ⟨j.castSucc, α⟩ =
          symmetricMonomial C γ :=
        displayedRaw_of_root F C γ scaleCoeff scaleRep sign ⟨j.castSucc, α⟩ hj
      apply nonempty_representativeAt_of_eq hraw
      obtain ⟨W_z, r_z, _, hzW, htag, hloc⟩ :=
        symmetricMonomial_local_coverage E sign γ z (hjF ▸ hz)
      refine ⟨⟨r_z, hloc z ⟨hzW, hjF ▸ hz⟩, ?_⟩⟩
      rw [htag, hbandLift sign j, hjF]
      rfl
    · have hm : (⟨j.castSucc, α⟩ : PacketLabel m).1.val ≠ m := ne_of_lt j.isLt
      by_cases hagree : labelAgrees γ ⟨j.castSucc, α⟩
      · have hraw : (displayedCore F C γ scaleCoeff scaleRep).raw sign ⟨j.castSucc, α⟩ =
            bandMonomial C sign (labelBand ⟨j.castSucc, α⟩ hm)
              (tailExponent γ (labelBand ⟨j.castSucc, α⟩ hm)) :=
          displayedRaw_of_tail F C γ scaleCoeff scaleRep sign ⟨j.castSucc, α⟩ hj hm hagree
        apply nonempty_representativeAt_of_eq hraw
        have hband : labelBand ⟨j.castSucc, α⟩ hm = j := Fin.ext rfl
        rw [hband]
        obtain ⟨W_z, r_z, _, hzW, htag, hloc⟩ :=
          bandMonomial_local_coverage E sign j (tailExponent γ j) z hz
        refine ⟨⟨r_z, hloc z ⟨hzW, hz⟩, ?_⟩⟩
        rw [htag, hbandLift sign j]
        rfl
      · have hraw : (displayedCore F C γ scaleCoeff scaleRep).raw sign ⟨j.castSucc, α⟩ =
            taylorLifted C sign (labelBand ⟨j.castSucc, α⟩ hm)
              (labelTerms C γ sign j.val (Nat.le_of_lt_succ j.castSucc.isLt) α) :=
          displayedRaw_of_offPath F C γ scaleCoeff scaleRep sign ⟨j.castSucc, α⟩ hj hm hagree
        apply nonempty_representativeAt_of_eq hraw
        rw [hbandLift sign j]
        exact taylorLifted_coverage_at E sign j _ hz
          (displayedTaylorFactors_evaluated F C γ scaleCoeff scaleRep hRQ E sign j α
            (taylorFactorUses_subset_of_label F C γ scaleCoeff scaleRep R _hlabel) cover
            (T.ownerRegion_weaken_subset hWQ sign j .band below))
  have hrequestedMain : ∀ v ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).domainUses,
      v.backgroundNode = none →
      v.Owned → ∀ z ∈ TW.ownerRegion v.sign v.owner v.region,
        T.CoverAt E.domain E.backgroundRawDomain z →
        z ∈ dom v.sign v.label := by
    intro v hv hbg hvalid z inside cover
    have factorRegion := displayedFactorRegion_of_owned_use E γ v hbg hvalid cover
      (fun u hu => hRQ.2.2.2.1 _
        (taylorFactorUses_subset_of_use F C γ scaleCoeff scaleRep R hv hbg u hu))
      (T.ownerRegion_weaken_subset hWQ v.sign v.owner v.region inside)
    refine ⟨?_, factorRegion⟩
    have hz : z ∈ match v.region with
        | .band => (TW.geometry.room v.sign v.owner).domain
        | .collar => (TW.geometry.room v.sign v.owner).collar
        | .fringe => (TW.geometry.room v.sign v.owner).fringe := by
      cases reg : v.region <;> rw [reg] at inside <;> first | exact inside | exact inside.1
    have inRoom := displayedTestRegionDomain TW v z hz
    have hzroom := T.weaken_domain_subset hWQ inRoom
    refine ⟨⟨displayedTestBandSource TW v.sign v.owner z inRoom,
      displayedUse_labelRoom TW v z hvalid hz⟩, ?_⟩
    by_cases hm : v.label.1.val = m
    · have h0 : v.label.1.val ≠ 0 := by
        have hpos := C.firstBand.isLt
        omega
      have hraw : (displayedCore F C γ scaleCoeff scaleRep).raw v.sign v.label =
          ordinaryLifted Tag k
            (displayedCoeff F C γ scaleCoeff scaleRep v.sign (castLeaf v.label hm)) :=
        displayedRaw_of_leaf F C γ scaleCoeff scaleRep v.sign v.label hm h0
      apply nonempty_representativeAt_of_eq hraw
      refine ⟨⟨depthLift v.sign v.label.1, ?_, rfl⟩⟩
      change ordinaryProjection (T.input z) ∈
        (displayedCoeff F C γ scaleCoeff scaleRep v.sign (castLeaf v.label hm)).domain
      rw [ordinaryProjection_test_input T z]
      have hordQ : T.ordinary.value z ∈ Q.ordinary.larger :=
        (T.room_ordinary_range hzroom).2
      have hordSrc : T.ordinary.value z ∈
          (displayedSourceRoom F C γ scaleCoeff scaleRep R).larger :=
        hRQ.2.2.2.2.2.2.2.2.2.2.2.2.1 hordQ
      have huses : T.ordinary.value z ∈
          displayedTerminalUsesDomain F C γ scaleCoeff scaleRep
            (displayedSourceUses F C γ scaleCoeff R) :=
        displayedSourceRoom_larger_subset_terminal F C γ scaleCoeff scaleRep R hordSrc
      have huse : T.ordinary.value z ∈
          displayedTerminalUseDomain F C γ scaleCoeff scaleRep v :=
        displayedTerminalUsesDomain_subset_of_mem F C γ scaleCoeff scaleRep hv huses
      simpa [displayedTerminalUseDomain, hbg, dite_eq_left hm] using huse
    · by_cases h0 : v.label.1.val = 0
      · have hraw : (displayedCore F C γ scaleCoeff scaleRep).raw v.sign v.label =
            symmetricMonomial C γ :=
          displayedRaw_of_root F C γ scaleCoeff scaleRep v.sign v.label h0
        apply nonempty_representativeAt_of_eq hraw
        have hdF : v.label.1 = C.firstBand.castSucc :=
          Fin.ext (h0.trans C.firstBand_zero.symm)
        have hdl : depthLift v.sign v.label.1 = E.lift v.sign C.firstBand := by
          rw [hdF, hbandLift v.sign C.firstBand]
          rfl
        rw [hdl]
        have hown : v.owner = C.firstBand := by
          apply Fin.ext
          rw [C.firstBand_zero]
          rcases hvalid with h1 | ⟨h2, _⟩ | h3
          · omega
          · omega
          · exact absurd h3 hm
        obtain ⟨W_z, r_z, _, hzW, htag, hloc⟩ :=
          symmetricMonomial_local_coverage E v.sign γ z (hown ▸ hzroom)
        exact ⟨⟨r_z, hloc z ⟨hzW, hown ▸ hzroom⟩, htag⟩⟩
      · by_cases hagree : labelAgrees γ v.label
        · let j := labelBand v.label hm
          have hraw : (displayedCore F C γ scaleCoeff scaleRep).raw v.sign v.label =
              bandMonomial C v.sign j (tailExponent γ j) :=
            displayedRaw_of_tail F C γ scaleCoeff scaleRep v.sign v.label h0 hm hagree
          apply nonempty_representativeAt_of_eq hraw
          have hd : v.label.1 = j.castSucc := Fin.ext rfl
          have hdl : depthLift v.sign v.label.1 = E.lift v.sign j := by
            rw [hd, hbandLift v.sign j]
            rfl
          rw [hdl]
          rcases hvalid with h1 | ⟨h2, hreg⟩ | h3
          · have hown : v.owner = j := Fin.ext h1
            obtain ⟨W_z, r_z, _, hzW, htag, hloc⟩ :=
              bandMonomial_local_coverage E v.sign j (tailExponent γ j) z (hown ▸ hzroom)
            exact ⟨⟨r_z, hloc z ⟨hzW, hown ▸ hzroom⟩, htag⟩⟩
          · have hz_fringe : z ∈ (T.geometry.room v.sign v.owner).fringe := by
              exact T.weaken_fringe_subset hWQ (by simpa only [hreg] using hz)
            have hj_eq : (⟨v.owner.val + 1, h2 ▸ j.isLt⟩ : Fin m) = j :=
              Fin.ext h2
            have hz_j : z ∈ (T.geometry.room v.sign j).domain := by
              rw [← hj_eq]
              exact T.geometry.fringe_overlap v.sign v.owner (h2 ▸ j.isLt) hz_fringe
            obtain ⟨W_z, r_z, _, hzW, htag, hloc⟩ :=
              bandMonomial_local_coverage E v.sign j (tailExponent γ j) z hz_j
            exact ⟨⟨r_z, hloc z ⟨hzW, hz_j⟩, htag⟩⟩
          · exact absurd h3 hm
        · let j := labelBand v.label hm
          have hraw : (displayedCore F C γ scaleCoeff scaleRep).raw v.sign v.label =
              taylorLifted C v.sign j
                (labelTerms C γ v.sign v.label.1.val (Nat.le_of_lt_succ v.label.1.isLt) v.label.2) :=
            displayedRaw_of_offPath F C γ scaleCoeff scaleRep v.sign v.label h0 hm hagree
          apply nonempty_representativeAt_of_eq hraw
          have hd : v.label.1 = j.castSucc := Fin.ext rfl
          have hdl : depthLift v.sign v.label.1 = E.lift v.sign j := by
            rw [hd, hbandLift v.sign j]
            rfl
          rw [hdl]
          have hz_j := T.ownerRegion_weaken_subset hWQ v.sign j .band
            (displayedUse_belowSide TW v j rfl hvalid inside)
          have hlabel : (⟨j.castSucc, v.label.2⟩ : PacketLabel m) = v.label :=
            Sigma.ext hd.symm HEq.rfl
          have hfac := displayedFactorRegion_factor E γ v.sign j v.label.2
            (show j.val ≠ 0 from h0) (hlabel.symm ▸ hagree) (hlabel.symm ▸ factorRegion)
          exact taylorLifted_coverage_at E v.sign j _ hz_j.1 hfac
  let out : PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep) TW :=
    { EW with
      domain := dom
      domain_open := opened
      raw := fun sign α =>
        ((displayedCore F C γ scaleCoeff scaleRep).raw sign α).evaluationOfPointCoverage
          (dom sign α) (opened sign α) TW.input (cont sign α)
          (depthLift sign α.1) (fun _ hz => hz.1.2)
      requested_band := fun sign j α ha z hz =>
        hrequestedBand sign j α ha z hz.1 (E.coverAtOfWindow hz.2)
      raw_lift := fun sign j _ => hbandLift sign j
      raw_terminal_lift := fun sign _ => by
        show depthLift sign (Fin.last m) = EW.terminalLift sign
        simp [depthLift, EW, PacketEvaluation.weaken]
      requested_domains := by
        intro v hv
        cases hbg : v.backgroundNode <;> simp only [hbg]
        · exact fun ho z hz => hrequestedMain v hv hbg ho z hz.1 (E.coverAtOfWindow hz.2)
        · simpa only [hbg] using EW.requested_domains v hv }
  refine ⟨out, ?_, ?_⟩
  · intro z cover
    constructor
    · intro sign α hd
      rcases hd with ⟨j, a, rfl, ha, hz⟩ | ⟨v, hv, hb, hs, he, ho, hz⟩
      · exact hrequestedBand sign j a ha z hz cover
      · rw [← hs, ← he]
        exact hrequestedMain v hv hb ho z hz cover
    · intro v hv l hb ho hz
      exact cover.2 v (hWQ.2.2.2.1 v hv) l hb ho (T.ownerRegion_weaken_subset hWQ _ _ _ hz)
  · intro sign α word z hz
    change z ∉ dom sign α at hz
    change (((displayedCore F C γ scaleCoeff scaleRep).raw sign α).evaluationOfPointCoverage
      (dom sign α) (opened sign α) TW.input (cont sign α)
      (depthLift sign α.1) (fun _ h => h.1.2)).jet word z = 0
    simp only [LiftedFunction.evaluationOfPointCoverage, evaluationOfLocalCoverage, dif_neg hz]

/-- Push a base `PacketEvaluation C T` on a request `Q` refining
`displayedSourceRequest F C γ scaleCoeff scaleRep R` forward to a
`PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep)` on the merged
request `displayedMergeRequest F C γ scaleCoeff scaleRep R Q`.
Source: 04-calculus.tex:315–354,704–794. -/
def displayedEvaluationOfBase (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T) :
    PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep)
      (T.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q hRQ)) :=
  (displayedEvaluationWithCoverage F C γ scaleCoeff scaleRep hRQ E).val

/-- Coverage of each particular input point passes to the displayed
evaluation at the same time and owner. Source: 03-separation.tex:91–147
and 04-calculus.tex:46–77,95–109,315–354. -/
theorem displayedEvaluationOfBase_coverAt (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    {z : ℂ} (cover : T.CoverAt E.domain E.backgroundRawDomain z) :
    (T.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q hRQ)).CoverAt
      (displayedEvaluationOfBase F C γ scaleCoeff scaleRep hRQ E).domain
      (displayedEvaluationOfBase F C γ scaleCoeff scaleRep hRQ E).backgroundRawDomain z :=
  (displayedEvaluationWithCoverage F C γ scaleCoeff scaleRep hRQ E).property.1 z cover

/-- The extension by zero is used only for the numerical jet bound.
Source: 04-calculus.tex:95–109,288–304,315–354. -/
theorem displayedEvaluationOfBase_jet_off (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n+k))) {z : ℂ}
    (hz : z ∉ (displayedEvaluationOfBase F C γ scaleCoeff scaleRep hRQ E).domain sign α) :
    ((displayedEvaluationOfBase F C γ scaleCoeff scaleRep hRQ E).raw sign α).jet word z = 0 :=
  (displayedEvaluationWithCoverage F C γ scaleCoeff scaleRep hRQ E).property.2 sign α word z hz

/-- An evaluated Taylor label carries all of its actual factor domains.
Source: 04-calculus.tex:95–109,315–354. -/
theorem displayedEvaluationOfBase_factorRegion (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) :
    (displayedEvaluationOfBase F C γ scaleCoeff scaleRep hRQ E).domain sign α ⊆
      displayedFactorRegion E γ sign α :=
  fun _ hz => hz.2

/-- At band zero the symmetric monomial is read directly from the
logarithms and backgrounds of the band. There is no Taylor factor
restriction at this root.
Source: 04-calculus.tex:95–109,315–354,407–415. -/
theorem displayedEvaluationOfBase_root {C : PacketCore Tag F n b} (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (hj : j.val = 0) (α : Space j.val) :
    (T.geometry.room sign j).domain ⊆
      (displayedEvaluationOfBase F C γ scaleCoeff scaleRep hRQ E).domain sign ⟨j.castSucc, α⟩ := by
  intro z hz
  let TW := T.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q hRQ)
  let lifts : Bool → Fin (m + 1) → Tag :=
    fun s => Fin.lastCases (E.terminalLift s) (fun d => E.lift s d)
  change z ∈ displayedCoveredDomain F C γ scaleCoeff scaleRep TW lifts sign ⟨j.castSucc, α⟩ ∩
    displayedFactorRegion E γ sign ⟨j.castSucc, α⟩
  have hzW : z ∈ (TW.geometry.room sign j).domain :=
    T.mem_weaken_domain (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q hRQ)
      hz (T.cut_lt_re_of_mem_room hz)
  refine ⟨⟨⟨displayedTestBandSource TW sign j z hzW,
    mem_displayedLabelRoom_band TW sign j α hzW⟩, ?_⟩, ?_⟩
  · have hjF : j = C.firstBand := Fin.ext (hj.trans C.firstBand_zero.symm)
    have hraw : (displayedCore F C γ scaleCoeff scaleRep).raw sign ⟨j.castSucc, α⟩ =
        symmetricMonomial C γ := displayedRaw_of_root F C γ scaleCoeff scaleRep sign _ hj
    apply nonempty_representativeAt_of_eq hraw
    obtain ⟨W, r, _, hzW, htag, hloc⟩ :=
      symmetricMonomial_local_coverage E sign γ z (hjF ▸ hz)
    refine ⟨⟨r, hloc z ⟨hzW, hjF ▸ hz⟩, ?_⟩⟩
    simpa [lifts, hjF] using htag
  · unfold displayedFactorRegion
    split
    · exact Set.mem_univ _
    · rename_i h
      exact (h (Or.inl hj)).elim

@[simp] theorem displayedEvaluationOfBase_lift (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T) :
    (displayedEvaluationOfBase F C γ scaleCoeff scaleRep hRQ E).lift = E.lift :=
  rfl

/-- The forward evaluation of the displayed core on a test of the prepared
request: the displayed evaluation of the base, weakened to the demand. -/
def displayedPreparedEvaluate (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) (T : PacketTest F n b (displayedSourceRequest F C γ scaleCoeff scaleRep R))
    (E : PacketEvaluation C T) :
    PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep)
      (T.weaken (displayedSourceRequest_refines F C γ scaleCoeff scaleRep R)) := by
  let hrefl := PacketRequest.refines_refl (displayedSourceRequest F C γ scaleCoeff scaleRep R)
  let E_merge := displayedEvaluationOfBase F C γ scaleCoeff scaleRep hrefl E
  let hleft := displayedMergeRequest_refines_left F C γ scaleCoeff scaleRep R
    (displayedSourceRequest F C γ scaleCoeff scaleRep R) hrefl
  exact E_merge.weaken hleft

/-- The displayed evaluation of a base test, placed on the overlay of the demand onto the base
request. The merged request and the overlay both carry the base backstep, and the finite demands
of the overlay are those of the demand, which the prepared request contains. -/
def displayedOverlayEvaluate (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    PreparedOverlayEvaluate C (displayedCore F C γ scaleCoeff scaleRep)
      (displayedSourceRequest F C γ scaleCoeff scaleRep)
      (displayedSourceRequest_refines F C γ scaleCoeff scaleRep) :=
  fun R O hPO _ E =>
    (displayedEvaluationOfBase F C γ scaleCoeff scaleRep hPO E).ofWeakenLabels
      (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R O hPO)
      (PacketRequest.overlay_refines_right
        ((displayedSourceRequest_refines F C γ scaleCoeff scaleRep R).trans hPO))
      (displayedMergeRequest_refines_left F C γ scaleCoeff scaleRep R O hPO).1
      (displayedSourceRequest_refines F C γ scaleCoeff scaleRep R).2.2.2.1
      le_rfl

/-- Transport `PacketTargets` on `(displayedPlan F C γ scaleCoeff scaleRep D R).working`
to `PacketTargets C` on `(D.plan (displayedBaseRequest F C γ scaleCoeff scaleRep D R)).working`.
All fields except `central` hold by `rfl`. -/
def displayedBaseTargets (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b)
    (targets : PacketTargets (displayedCore F C γ scaleCoeff scaleRep)
      ((displayedPlan F C γ scaleCoeff scaleRep D) R).working) :
    PacketTargets C (D.plan (displayedBaseRequest F C γ scaleCoeff scaleRep D R)).working where
  firstBand := targets.firstBand
  firstBand_zero := targets.firstBand_zero
  point := targets.point
  point_admissible := targets.point_admissible
  lift := targets.lift
  lift_real := targets.lift_real
  central := fun q =>
    (targets.lift_real q).symm ▸ C.realCentral (targets.point q) (targets.point_admissible q)
  logarithm := targets.logarithm
  background := targets.background
  logarithm_real := targets.logarithm_real
  background_real := targets.background_real
  ordinary_range := targets.ordinary_range
  flag := targets.flag
  flag_saturated := targets.flag_saturated
  flag_scale := targets.flag_scale
  flag_background := targets.flag_background

/-- Transport `IndependentAnchorTests` for `C` on the base working request to
`IndependentAnchorTests` for `displayedCore` on the displayed working request. -/
def displayedIndependentAnchorTestsOfBase (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b)
    (targets : PacketTargets (displayedCore F C γ scaleCoeff scaleRep)
      ((displayedPlan F C γ scaleCoeff scaleRep D) R).working)
    (I_C : IndependentAnchorTests
      (displayedBaseTargets F C D γ scaleCoeff scaleRep R targets)
      (D.plan (displayedBaseRequest F C γ scaleCoeff scaleRep D R)).comparisons) :
    IndependentAnchorTests targets
      ((displayedPlan F C γ scaleCoeff scaleRep D) R).comparisons :=
  I_C.ofEvaluation
    (displayedPlan_refines_base F C γ scaleCoeff scaleRep D R)
    rfl rfl rfl rfl
    (fun q => displayedEvaluationOfBase F C γ scaleCoeff scaleRep
      ((displayedSourceRequest_growthExtension_base F C γ scaleCoeff scaleRep D R).refines.trans
        (D.plan (displayedBaseRequest F C γ scaleCoeff scaleRep D R)).refines)
      (I_C.evaluation q))
    (fun _ _ => rfl)
    (by
      obtain ⟨H, selected, covered⟩ := I_C.coverage
      refine ⟨H, selected, fun q z hz => ?_⟩
      exact displayedEvaluationOfBase_coverAt F C γ scaleCoeff scaleRep
        ((displayedSourceRequest_growthExtension_base F C γ scaleCoeff scaleRep D R).refines.trans
          (D.plan (displayedBaseRequest F C γ scaleCoeff scaleRep D R)).refines)
        (I_C.evaluation q) (covered q z hz))

end Hilbert16.ExponentialMonomial
