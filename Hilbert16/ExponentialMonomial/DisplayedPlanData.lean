import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.SourceMargins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.OrdinaryPacketPackages.Pending.PlannedBackgroundTerms
import Hilbert16.PacketCalculus.CanonicalRoom
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.RoomCut
/-!
# Finite request plans for the displayed exponential monomial

Child truncations are taken from the displayed tree before any test family
is chosen, and the working request and finite comparisons incorporate the
base packet plan `D.plan` on the prepared source request. The ordinary room
stays inside both the original saturated regime and the finite terminal
coefficient domains.
Source: 04-calculus.tex:315–354.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set

variable {m n k : ℕ} {b : Space n}

section

open Classical

/-- Prepared source request for the displayed monomial: the request's own
uses, the parents and children of its transitions, their background children,
the zero prefixes, their own-band uses and the background-atlas uses of every
Taylor factor, on the itemwise cut room inside the original domain and
all terminal coefficient domains. Each requested transition is also requested
at its deepened budget. Its zero and factor prefixes receive that same
budget once, using the existing background occurrences. This preserves
the finite preparation and its order of choices.
Source: 03-separation.tex:132–147 and 04-calculus.tex:46–77,141–158,291–306,315–346. -/
def displayedSourceRequest {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with
    labels := displayedSourceLabels F C γ scaleCoeff R
    domainUses := displayedSourceUses F C γ scaleCoeff R
    transitions := displayedSourceTransitions C γ R ++ R.transitions.flatMap (displayedFactorTransitions C γ)
    ordinary := displayedSourceRoom F C γ scaleCoeff scaleRep R }

/-- The factor list pays the own-band reads of an announced label. -/
theorem taylorFactorUses_subset_of_label {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) {p : Bool × PacketLabel m}
    (hp : p ∈ displayedOutputLabels F C γ scaleCoeff R) :
    ∀ u ∈ taylorFactorUses C γ p, u ∈ (displayedSourceRequest F C γ scaleCoeff scaleRep R).domainUses :=
  fun _ hu => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨p, Finset.mem_toList.mpr hp, hu⟩)))

/-- The factor reads of a main occurrence keep that occurrence's owner and region. -/
theorem taylorFactorUses_subset_of_use {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) {v : PacketDomainUse m}
    (hv : v ∈ (displayedSourceRequest F C γ scaleCoeff scaleRep R).domainUses)
    (hb : v.backgroundNode = none) :
    ∀ u ∈ taylorFactorUsesAt C γ v,
      u ∈ (displayedSourceRequest F C γ scaleCoeff scaleRep R).domainUses := by
  intro u hu
  rcases List.mem_append.mp hv with main | extra
  · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨v, main, hu⟩)))
  · rcases List.mem_append.mp extra with factors | terminal
    · rcases List.mem_append.mp factors with labels | uses
      · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp labels
        exact (taylorFactorUses_background C γ p hp hb).elim
      · obtain ⟨w, _, used⟩ := List.mem_flatMap.mp uses
        exact ((taylorFactorUsesAt_sameOwner C γ w used).2.2 hb).elim
    · obtain ⟨l, _, signed⟩ := List.mem_flatMap.mp terminal
      obtain ⟨sign, _, rfl⟩ := List.mem_map.mp signed
      cases hb

theorem displayedSourceRequest_refines {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) :
    R.Refines (displayedSourceRequest F C γ scaleCoeff scaleRep R) := by
  refine ⟨(Finset.subset_union_left.trans Finset.subset_union_left).trans
    (displayedOutputLabels_subset_sourceLabels F C γ scaleCoeff R), Subset.rfl, Subset.rfl,
    fun u hu => List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hu)))),
    le_rfl, fun _ => le_rfl, fun _ h => List.mem_append_left _ (List.mem_append_left _ h),
    Subset.rfl, le_rfl, le_rfl,
    le_rfl, Set.inter_subset_left, Set.inter_subset_left, fun _ h => h⟩

theorem displayedSourceRequest_ordinary {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) (t : Space n)
    (ht : (fun j => (t j : ℂ)) ∈
      (displayedSourceRequest F C γ scaleCoeff scaleRep R).ordinary.larger) :
    t ∈ C.ordinaryDomain := by
  have h := (displayedSourceRoom_larger_subset F C γ scaleCoeff scaleRep R ht).1.1.1
  simpa only [Set.mem_preimage, Complex.ofReal_re] using h

theorem displayedSourceRequest_controlsSame {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) :
    (displayedSourceRequest F C γ scaleCoeff scaleRep R).ControlsSame R :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem displayedSourceRequest_raiseSideWeight {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) (W : ℝ) :
    displayedSourceRequest F C γ scaleCoeff scaleRep (R.raiseSideWeight W) =
      (displayedSourceRequest F C γ scaleCoeff scaleRep R).raiseSideWeight W := rfl

section SourceMembership

variable {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
  (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
  (R : PacketRequest m n k b)

theorem mem_sourceUses_of_base {u : PacketDomainUse m}
    (hu : u ∈ displayedBaseUses F C γ scaleCoeff R) :
    u ∈ (displayedSourceRequest F C γ scaleCoeff scaleRep R).domainUses :=
  List.mem_append_left _ (List.mem_append_left _ hu)

/-- The displayed output lists the parent of each selected transition. -/
theorem parent_mem_outputLabels {t : TransitionRequest m} (ht : t ∈ R.transitions) :
    (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈ displayedOutputLabels F C γ scaleCoeff R :=
  Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩))

/-- The native source also lists each selected transition parent. -/
theorem parent_mem_sourceLabels {t : TransitionRequest m} (ht : t ∈ R.transitions) :
    (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈
      (displayedSourceRequest F C γ scaleCoeff scaleRep R).labels :=
  displayedOutputLabels_subset_sourceLabels F C γ scaleCoeff R
    (parent_mem_outputLabels F C γ scaleCoeff R ht)

theorem child_mem_baseUses {t : TransitionRequest m} (ht : t ∈ R.transitions) {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff) t.sign t.band
      t.prefixValues t.budget).terms) :
    (PacketDomainUse.mk (t.sign) (PacketLabel.child t.band t.prefixValues a) (none) (t.band) (PacketRegion.fringe) : PacketDomainUse m) ∈
      displayedBaseUses F C γ scaleCoeff R := by
  refine List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)))
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩)

theorem parent_mem_baseUses {t : TransitionRequest m} (ht : t ∈ R.transitions) :
    (PacketDomainUse.mk (t.sign) (⟨t.band.castSucc, t.prefixValues⟩) (none) (t.band) (PacketRegion.band) : PacketDomainUse m) ∈
      displayedBaseUses F C γ scaleCoeff R :=
  List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, List.mem_cons_self⟩)))

theorem backgroundChild_mem_baseUses {t : TransitionRequest m} (ht : t ∈ R.transitions)
    (l : Fin m) (sign : Bool) (j : Fin m) (matched : t.Matches sign j 0) {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms) :
    (PacketDomainUse.mk sign (PacketLabel.child j 0 a) (some l) j .fringe : PacketDomainUse m) ∈
      displayedBaseUses F C γ scaleCoeff R := by
  obtain ⟨side, samePrefix⟩ := matched
  have band : t.band = j := Fin.castSucc_injective _ (congrArg Sigma.fst samePrefix)
  subst sign
  subst j
  refine List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨t, List.mem_append_left _ ht, ?_⟩))
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l,
    List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩⟩)

theorem zeroPrefix_mem_baseUses (sign : Bool) (j : Fin m) :
    (PacketDomainUse.mk (sign) (⟨j.castSucc, 0⟩) (none) (j) (PacketRegion.band) : PacketDomainUse m) ∈ displayedBaseUses F C γ scaleCoeff R := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨sign, ?_,
    List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩)
  cases sign <;> simp

theorem ownBand_mem {us : List (PacketDomainUse m)} {u : PacketDomainUse m} (hu : u ∈ us)
    (h : u.label.1.val < m) :
    (PacketDomainUse.mk (u.sign) (u.label) (u.backgroundNode) (⟨u.label.1.val, h⟩) (PacketRegion.band) : PacketDomainUse m) ∈ ownBandUses us :=
  List.mem_flatMap.mpr ⟨u, hu, by simp [h]⟩

theorem ownBand_own {us : List (PacketDomainUse m)} {u : PacketDomainUse m}
    (hu : u ∈ ownBandUses us) : u.owner.val = u.label.1.val ∧ u.region = .band := by
  obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hu
  split_ifs at hv with h
  · simp only [List.mem_singleton] at hv
    subst hv
    exact ⟨rfl, rfl⟩
  · cases hv

/-- An own-band use is its own own-band use. -/
theorem ownBand_eq_self {u : PacketDomainUse m} (hown : u.owner.val = u.label.1.val)
    (hreg : u.region = .band) (h : u.label.1.val < m) :
    (PacketDomainUse.mk (u.sign) (u.label) (u.backgroundNode) (⟨u.label.1.val, h⟩) (PacketRegion.band) : PacketDomainUse m) = u := by
  cases u
  simp only at hown hreg ⊢
  subst hreg
  rw [PacketDomainUse.mk.injEq]
  exact ⟨rfl, rfl, rfl, Fin.ext hown.symm, rfl⟩

end SourceMembership

section Monotone

variable {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
  (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))

theorem displayedTerminalUsesDomain_anti {us vs : List (PacketDomainUse m)}
    (h : ∀ u ∈ us, u ∈ vs) :
    displayedTerminalUsesDomain F C γ scaleCoeff scaleRep vs ⊆
      displayedTerminalUsesDomain F C γ scaleCoeff scaleRep us := by
  induction us with
  | nil => exact fun _ _ => Set.mem_univ _
  | cons u us ih =>
    intro z hz
    exact ⟨displayedTerminalUsesDomain_subset_of_mem F C γ scaleCoeff scaleRep
      (h u List.mem_cons_self) hz, ih (fun v hv => h v (List.mem_cons_of_mem _ hv)) hz⟩

theorem ownBandUses_mono {us vs : List (PacketDomainUse m)} (h : ∀ u ∈ us, u ∈ vs) :
    ∀ u ∈ ownBandUses us, u ∈ ownBandUses vs := by
  intro u hu
  obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp hu
  exact List.mem_flatMap.mpr ⟨v, h v hv, hu⟩

variable {L R : PacketRequest m n k b}

theorem displayedBaseUses_mono (h : L.Refines R) :
    ∀ u ∈ displayedBaseUses F C γ scaleCoeff L, u ∈ displayedBaseUses F C γ scaleCoeff R := by
  intro u hu
  rcases h with ⟨_, _, _, huses, _, _, htrans, _⟩
  unfold displayedBaseUses at hu ⊢
  rcases List.mem_append.mp hu with hu | hu
  · rcases List.mem_append.mp hu with hu | hu
    · rcases List.mem_append.mp hu with hu | hu
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (huses u hu)))
      · obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp hu
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨t, htrans t ht, hu⟩)))
    · obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp hu
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨t, displayedSourceTransitions_mono C γ htrans t ht, hu⟩))
  · exact List.mem_append_right _ hu

theorem displayedMainUses_mono (h : L.Refines R) :
    ∀ u ∈ displayedMainUses F C γ scaleCoeff L, u ∈ displayedMainUses F C γ scaleCoeff R := by
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact List.mem_append_left _ (displayedBaseUses_mono F C γ scaleCoeff h u hu)
  · obtain ⟨x, announced, used⟩ := List.mem_flatMap.mp hu
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨x, Finset.mem_toList.mpr (h.1 (Finset.mem_toList.mp announced)), used⟩)

theorem displayedOutputLabels_mono (h : L.Refines R) :
    displayedOutputLabels F C γ scaleCoeff L ⊆ displayedOutputLabels F C γ scaleCoeff R := by
  intro p hp
  rcases Finset.mem_union.mp hp with old | parent
  · apply Finset.mem_union_left
    rcases Finset.mem_union.mp old with listed | zero
    · exact Finset.mem_union_left _ (h.1 listed)
    · exact Finset.mem_union_right _ zero
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp parent)
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨t, h.2.2.2.2.2.2.1 _ ht, rfl⟩))

/-- The native preparation is monotone in the list of displayed outputs. -/
theorem displayedSourceLabels_mono (refines : L.Refines R) :
    displayedSourceLabels F C γ scaleCoeff L ⊆ displayedSourceLabels F C γ scaleCoeff R := by
  classical
  intro y used
  rcases Finset.mem_union.mp used with output | native
  · exact Finset.mem_union_left _ (displayedOutputLabels_mono F C γ scaleCoeff refines output)
  · obtain ⟨x, selected, needed⟩ := Finset.mem_biUnion.mp native
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨x, displayedOutputLabels_mono F C γ scaleCoeff refines selected, needed⟩)

theorem displayedSourceUses_mono (h : L.Refines R) :
    ∀ u ∈ displayedSourceUses F C γ scaleCoeff L, u ∈ displayedSourceUses F C γ scaleCoeff R := by
  intro u hu
  rcases List.mem_append.mp hu with main | extra
  · exact List.mem_append_left _ (displayedMainUses_mono F C γ scaleCoeff h u main)
  · apply List.mem_append_right
    rcases List.mem_append.mp extra with factors | terminal
    · apply List.mem_append_left
      rcases List.mem_append.mp factors with labels | uses
      · obtain ⟨p, hp, used⟩ := List.mem_flatMap.mp labels
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, Finset.mem_toList.mpr
          (displayedOutputLabels_mono F C γ scaleCoeff h (Finset.mem_toList.mp hp)), used⟩)
      · obtain ⟨v, hv, used⟩ := List.mem_flatMap.mp uses
        exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨v, displayedMainUses_mono F C γ scaleCoeff h v hv, used⟩)
    · exact List.mem_append_right _ terminal

theorem displayedRoomSet_anti (h : L.Refines R) :
    displayedRoomSet F C γ scaleCoeff scaleRep R ⊆ displayedRoomSet F C γ scaleCoeff scaleRep L :=
  fun _ hz => ⟨⟨hz.1.1, displayedTerminalUsesDomain_anti F C γ scaleCoeff scaleRep
    (fun v hv => by
      rcases List.mem_append.mp hv with hv | hv
      · exact List.mem_append_left _ (displayedSourceUses_mono F C γ scaleCoeff h v hv)
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
        exact List.mem_append_right _ (List.mem_map.mpr ⟨x, Finset.mem_toList.mpr
          (displayedOutputLabels_mono F C γ scaleCoeff h (Finset.mem_toList.mp hx)), rfl⟩))
    hz.1.2⟩, h.2.2.2.2.2.2.2.2.2.2.2.2.1 hz.2⟩

/-- A finite minimum decreases when its generated-use list grows. The list
inclusions are `displayedSourceUses_mono` and `displayedSourceLabels_mono`;
the initial fixed radius is the same for both requests.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/
theorem displayedRequestRadius_anti (h : L.Refines R) :
    displayedRequestRadius F C γ scaleCoeff scaleRep R ≤
      displayedRequestRadius F C γ scaleCoeff scaleRep L := by
  let radius := displayedUseRadius F C γ scaleCoeff scaleRep
  let base := canonicalRadius b (displayedFixedRoomSet C) / 4
  have hroom : ∀ u ∈ displayedRoomUses F C γ scaleCoeff L,
      u ∈ displayedRoomUses F C γ scaleCoeff R := by
    intro u hu
    unfold displayedRoomUses at hu ⊢
    rcases List.mem_append.mp hu with hu | hu
    · exact List.mem_append_left _ (displayedSourceUses_mono F C γ scaleCoeff h u hu)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
      exact List.mem_append_right _ (List.mem_map.mpr ⟨p,
        Finset.mem_toList.mpr
          (displayedOutputLabels_mono F C γ scaleCoeff h (Finset.mem_toList.mp hp)), rfl⟩)
  have hbase : ∀ us : List (PacketDomainUse m),
      (us.map radius).foldr min base ≤ base := by
    intro us
    induction us with
    | nil => simp
    | cons u us ih =>
      exact le_trans (min_le_right _ _) ih
  have hfold : ∀ us : List (PacketDomainUse m),
      (∀ u ∈ us, u ∈ displayedRoomUses F C γ scaleCoeff R) →
        (displayedRoomUses F C γ scaleCoeff R |>.map radius).foldr min base ≤
          (us.map radius).foldr min base := by
    intro us
    induction us with
    | nil => intro _; exact hbase (displayedRoomUses F C γ scaleCoeff R)
    | cons u us ih =>
      intro hu
      have hhead : (displayedRoomUses F C γ scaleCoeff R |>.map radius).foldr min base ≤ radius u :=
        List.min_le_of_le' base
          (List.mem_map.mpr ⟨u, hu u List.mem_cons_self, rfl⟩) le_rfl
      have htail := ih (fun v hv => hu v (List.mem_cons_of_mem _ hv))
      simpa [List.map_cons, List.foldr] using (le_min hhead htail)
  change (displayedRoomUses F C γ scaleCoeff R |>.map radius).foldr min base ≤
    (displayedRoomUses F C γ scaleCoeff L |>.map radius).foldr min base
  exact hfold (displayedRoomUses F C γ scaleCoeff L) hroom

/-- The source preparation refines with the request, using its itemwise radius.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,288–354. -/
theorem displayedSourceRequest_mono (h : L.Refines R) :
    (displayedSourceRequest F C γ scaleCoeff scaleRep L).Refines
      (displayedSourceRequest F C γ scaleCoeff scaleRep R) := by
  have hr := displayedRequestRadius_anti F C γ scaleCoeff scaleRep h
  have href := h
  obtain ⟨_, hj, hd, _, hw, he, ht, hn, hjet, hTaylor, hb, hs, hl, hreq⟩ := href
  refine ⟨displayedSourceLabels_mono F C γ scaleCoeff h, hj, hd,
    displayedSourceUses_mono F C γ scaleCoeff h, hw, he,
    ?_, hn, hjet, hTaylor, hb, ?_, ?_, hreq⟩
  · intro t hmem
    rcases List.mem_append.mp hmem with old | extra
    · exact List.mem_append_left _ (displayedSourceTransitions_mono C γ ht t old)
    · obtain ⟨u, hu, hg⟩ := List.mem_flatMap.mp extra
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, ht u hu, hg⟩)
  · exact Set.inter_subset_inter hs (Metric.ball_subset_ball hr)
  · exact Set.inter_subset_inter hl (Metric.ball_subset_ball (by linarith))

/-- The source preparation commutes with growth extensions. -/
theorem displayedSourceRequest_growthExtension (h : L.GrowthExtension R) :
    (displayedSourceRequest F C γ scaleCoeff scaleRep L).GrowthExtension
      (displayedSourceRequest F C γ scaleCoeff scaleRep R) := by
  refine ⟨displayedSourceRequest_mono F C γ scaleCoeff scaleRep h.refines,
    h.retainedJoins, h.derivatives, h.maximumJoinEpsilon, h.normalizations, h.jetOrder,
    h.taylorOrder, h.backstep, h.angularBufferPowers, h.safeIntervalLength,
    h.collarWindowConstant⟩

end Monotone

/-- Growth of the displayed labels of a request from growth `K` of its prepared
base labels: the label growth constants of its labels and words, applied to
the factor growth `|K| (Re Z + entering)` plus the scale size, together with
the base constant for the requested background labels. Both listed and
used main labels enter the finite constant.
Source: 04-calculus.tex:101–109,288–306. -/
def displayedGrowthTransport {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (_scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) (K : ℝ) : ℝ :=
  (|K| + 3) * displayedRequestConst F C γ
    (displayedFactorKeys R.labels R.domainUses).toFinset R.derivatives + |K| + 1



/-- The extra labels from domain uses cannot reduce the original
finite growth allowance. Source: 03-separation.tex:132–147 and
04-calculus.tex:291–306,315–346. -/
theorem displayedGrowthTransport_ge_labels {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) (K : ℝ) :
    (|K| + 3) * displayedRequestConst F C γ R.labels R.derivatives + |K| + 1 ≤
      displayedGrowthTransport F C γ scaleCoeff R K := by
  unfold displayedGrowthTransport
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold displayedRequestConst
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ =>
    Finset.sum_nonneg fun w _ => displayedLabelConst_nonneg F C γ p w.length)
  exact fun _ h => List.mem_toFinset.mpr (List.mem_append_left _ (Finset.mem_toList.mpr h))

/-- The height allowance also covers the base estimate alone.
Source: 04-calculus.tex:291–306. -/
theorem displayedGrowthTransport_ge_abs {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) (K : ℝ) :
    |K| + 1 ≤ displayedGrowthTransport F C γ scaleCoeff R K := by
  refine le_trans ?_ (displayedGrowthTransport_ge_labels F C γ scaleCoeff R K)
  exact add_le_add (le_add_of_nonneg_left (mul_nonneg (by positivity)
    (displayedRequestConst_nonneg F C γ R.labels R.derivatives))) le_rfl

/-- The factors and current backgrounds needed for growth of the labels of
one fixed request, without another source-preparation pass.
Source: 04-calculus.tex:299–306,315–354. -/
def displayedFactorDemand {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) (γ : Space m)
    (L : PacketRequest m n k b) : PacketRequest m n k b :=
  { L with
    domainUses := L.domainUses ++
      (L.labels.toList.flatMap (taylorFactorUses C γ) ++
        L.domainUses.flatMap (taylorFactorUsesAt C γ)) }

/-- A common positive gap for the finite displayed source children.
Source: 04-calculus.tex:299–304,315–354; 03-separation.tex:142–147. -/
def displayedSourceMargin {Tag : Type} {m n k : ℕ} (F : FlagSignature m k)
    {b : Space n} (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) : ℝ :=
  positiveSourceGapMargin
    (transitionSourceGaps (displayedPacketTree F C γ scaleCoeff) R.transitions)

open Classical in
/-- Include the finite child labels when choosing a displayed growth coefficient.
Source: 04-calculus.tex:299–304,315–354. -/
def displayedSourceChildRequest {Tag : Type} {m n k : ℕ} (F : FlagSignature m k)
    {b : Space n} (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with labels := R.labels ∪
      ((R.transitions.flatMap (transitionUses F C γ scaleCoeff)).map
        fun u => (u.sign, u.label)).toFinset }

/-- A margin-dependent contribution paying the displayed child growth.
Source: 04-calculus.tex:299–304,315–354; 03-separation.tex:142–147. -/
def displayedFringeSideNeed {Tag : Type} {m n k : ℕ} (F : FlagSignature m k)
    {b : Space n} (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) (K : ℝ) : ℝ :=
  4 * (displayedGrowthTransport F C γ scaleCoeff
    (displayedSourceChildRequest F C γ scaleCoeff R) K + 1) /
      displayedSourceMargin F C γ scaleCoeff R


/-- The side weight absorbing outer-label growth at the finite positive
source-exponent margins.
Source: 04-calculus.tex:288–306; 03-separation.tex:142–147. -/
def displayedSideNeed {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) (K : ℝ) : ℝ :=
  4 * (displayedGrowthTransport F C γ scaleCoeff R K + 1) +
    |displayedFringeSideNeed F C γ scaleCoeff R K|

/-- The base request of the displayed plan: the source request, with the side
weight absorbing the outer losses at the base growth constant of the source
request. Source: 04-calculus.tex:288–306. -/
def displayedBaseRequest {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (D : PacketData C) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  (displayedSourceRequest F C γ scaleCoeff scaleRep R).raiseSideWeight
    (displayedSideNeed F C γ scaleCoeff R
      (D.uniform_forward_anchors.growthBound (displayedSourceRequest F C γ scaleCoeff scaleRep R)))

theorem displayedSourceRequest_growthExtension_base {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (D : PacketData C) (R : PacketRequest m n k b) :
    (displayedSourceRequest F C γ scaleCoeff scaleRep R).GrowthExtension
      (displayedBaseRequest F C γ scaleCoeff scaleRep D R) :=
  PacketRequest.growthExtension_raiseSideWeight _ _

theorem displayedSideNeed_le_base {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (D : PacketData C) (R : PacketRequest m n k b) :
    displayedSideNeed F C γ scaleCoeff R
        (D.uniform_forward_anchors.growthBound (displayedSourceRequest F C γ scaleCoeff scaleRep R)) ≤
      (displayedBaseRequest F C γ scaleCoeff scaleRep D R).minimumSideWeight :=
  le_max_right _ _

/-- Merge a caller request `R` with a base working request `Q` refining
`displayedSourceRequest F C γ scaleCoeff scaleRep R`: retains `Q`'s numerical
guards, ordinary room, and Taylor/jet orders while keeping `R`'s transitions
and the displayed source request's labels, domain uses and derivative words.
Source: 04-calculus.tex:59–63,101–109,315–354. -/
def displayedMergeRequest {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R Q : PacketRequest m n k b) : PacketRequest m n k b :=
  { Q with
    transitions := R.transitions
    domainUses := (displayedSourceRequest F C γ scaleCoeff scaleRep R).domainUses
    labels := displayedOutputLabels F C γ scaleCoeff R
    derivatives := (displayedSourceRequest F C γ scaleCoeff scaleRep R).derivatives
    derivatives_sublist := (displayedSourceRequest F C γ scaleCoeff scaleRep R).derivatives_sublist }


end

end Hilbert16.ExponentialMonomial
