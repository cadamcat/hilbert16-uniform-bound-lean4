import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Items
import Hilbert16.OrdinaryPacketPackages.Coordinate.Plan
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateMainUses
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceCuts
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceListsNhds
import Hilbert16.OrdinaryPacketPackages.Pending.SourceCutRadius
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanTwoCallUses
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanUseCases
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Set
open Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem keyRadius_le_cut (C : PacketCore Tag F n b) (ℓ : ℕ) (y : PacketDomainUse m) :
    keyRadius C ℓ y ≤ listCutRadius b (coordinateKeyDomains C y) := by
  unfold keyRadius
  exact div_le_self (listCutRadius_pos b _).le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))

private theorem keyRadius_succ_div (C : PacketCore Tag F n b) (ℓ : ℕ) (y : PacketDomainUse m) :
    keyRadius C (ℓ + 1) y = keyRadius C ℓ y / 4 := by
  unfold keyRadius
  rw [pow_succ, ← div_div]

/-- A band use at the depth of its label is its own own-band use. -/
theorem useLevel_bandUse (sign : Bool) (i : Fin m) (α : Space i.val) (node : Option (Fin m)) :
    useLevel (⟨sign, ⟨i.castSucc, α⟩, node, i, .band⟩ : PacketDomainUse m) = 1 := by
  unfold useLevel
  rw [if_neg]
  rintro ⟨_, other⟩
  exact other rfl

private theorem useLevel_fixedZeroUse (C : PacketCore Tag F n b) {y : PacketDomainUse m}
    (hy : y ∈ fixedZeroUses C) : useLevel y = 1 := by
  rcases (mem_fixedZeroUses C y).mp hy with main | ⟨l, i, sign, rfl⟩ | ⟨l, sign, rfl⟩
  · simp only [fixedZeroMainUses, List.mem_flatMap, List.mem_map] at main
    obtain ⟨sign, _, i, _, rfl⟩ := main
    exact useLevel_bandUse sign i 0 none
  · exact useLevel_bandUse sign i 0 (some l)
  · unfold useLevel
    rw [if_neg]
    rintro ⟨below, _⟩
    exact Nat.lt_irrefl m below

theorem useLevel_le_two (y : PacketDomainUse m) : useLevel y ≤ 2 := by
  unfold useLevel
  split_ifs <;> omega

/-- The depth of a generated key lies below the depth of the use itself. -/
theorem keyRadius_three_le (C : PacketCore Tag F n b) (y : PacketDomainUse m) :
    keyRadius C 3 y ≤ keyRadius C (useLevel y + 1) y := by
  unfold keyRadius
  exact div_le_div_of_nonneg_left (listCutRadius_pos _ _).le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (useLevel_le_two y)))

private theorem coordinateSourceRadius_le_use (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) {u : PacketDomainUse m} (hu : u ∈ R.domainUses) :
    coordinateSourceRadius C R ≤ keyRadius C (useLevel u) u :=
  minRadius_le (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨u, hu, rfl⟩))))

private theorem coordinateSourceRadius_le_zero (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) {y : PacketDomainUse m} (hy : y ∈ fixedZeroUses C) :
    coordinateSourceRadius C R ≤ keyRadius C 3 y :=
  minRadius_le (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨y, hy, rfl⟩))))

private theorem coordinateSourceRadius_le_generated (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) {t : TransitionRequest m} {y : PacketDomainUse m}
    (ht : t ∈ R.transitions) (hy : y ∈ coordinateGeneratedUses C t) :
    coordinateSourceRadius C R ≤ keyRadius C 3 y :=
  minRadius_le (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨y, hy, rfl⟩⟩)))

private theorem coordinateSourceRadius_le_label (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) {y : PacketDomainUse m} (hy : y ∈ R.mainBandUses) :
    coordinateSourceRadius C R ≤ keyRadius C (useLevel y + 1) y :=
  minRadius_le (List.mem_append_right _ (List.mem_map.mpr ⟨y, hy, rfl⟩))

/-- The uses of a transition on the coordinate tree and on the background trees are generated keys.
Source: 03-separation.tex:62–76; 04-calculus.tex:101–158. -/
theorem sourceUse_mem_coordinateGeneratedUses (P : RealPacketField Tag F n b) (j : Fin n)
    (t : TransitionRequest m) {y : PacketDomainUse m}
    (hy : y ∈ sourceMainUses (coordinateCore P j) t ∨ y ∈ sourceBackgroundUses (coordinateCore P j) t) :
    y ∈ coordinateGeneratedUses P.core t := by
  apply List.mem_append_left
  rcases hy with main | background
  · exact List.mem_append_left _ ((mem_sourceMainUses_coordinateCore P j t y).mp main)
  · exact List.mem_append_right _ background

/-- The source radius of a request is at most the least cut radius of the key domains of every use
of its source plan, and, for a use that the source plan adds, at most a quarter of the use's own key
radius.
Source: 03-separation.tex:91–98,106–112,1146–1162; 04-calculus.tex:46–77,101–158. -/
theorem coordinateSourceRadius_le_key (P : RealPacketField Tag F n b) (j : Fin n)
    (K : PacketRequest m n k b) {y : PacketDomainUse m}
    (hy : y ∈ (coordinatePreplan P j K).working.domainUses) :
    coordinateSourceRadius P.core K ≤ listCutRadius b (coordinateKeyDomains P.core y) ∧
      (y ∉ K.domainUses →
        coordinateSourceRadius P.core K ≤ keyRadius P.core (useLevel y) y / 4) := by
  have deep (cut : coordinateSourceRadius P.core K ≤ keyRadius P.core (useLevel y + 1) y) :
      coordinateSourceRadius P.core K ≤ listCutRadius b (coordinateKeyDomains P.core y) ∧
        (y ∉ K.domainUses →
          coordinateSourceRadius P.core K ≤ keyRadius P.core (useLevel y) y / 4) :=
    ⟨cut.trans (keyRadius_le_cut P.core _ y),
      fun _ => cut.trans (keyRadius_succ_div P.core (useLevel y) y).le⟩
  have planned : y ∈ (buildInitialSourcePlan (coordinateCore P j) K).working.domainUses := hy
  rcases (mem_buildInitialSourcePlan_domainUses (coordinateCore P j) K y).mp planned with
      (asked | listed) | zero | ⟨t, ht, used⟩
  · exact ⟨(coordinateSourceRadius_le_use P.core K asked).trans (keyRadius_le_cut P.core _ y),
      fun fresh => (fresh asked).elim⟩
  · exact deep (coordinateSourceRadius_le_label P.core K listed)
  · have fixed : y ∈ fixedZeroUses P.core := zero
    exact deep ((coordinateSourceRadius_le_zero P.core K fixed).trans (keyRadius_three_le P.core y))
  · exact deep ((coordinateSourceRadius_le_generated P.core K ht
      (sourceUse_mem_coordinateGeneratedUses P j t used)).trans (keyRadius_three_le P.core y))

/-- A set listed for a use is one of its key domains or its key ball.
Source: 03-separation.tex:91–98,106–112; 04-calculus.tex:46–77. -/
theorem mem_coordinateUseLists_cases (C : PacketCore Tag F n b) (y : PacketDomainUse m)
    {U : Set (ComplexSpace n)} (hU : U ∈ coordinateUseLists C y) :
    U ∈ coordinateKeyDomains C y ∨
      U = Metric.ball (fun j => (b j : ℂ)) (keyRadius C (useLevel y) y) := by
  change U ∈ (PacketRequest.labelTerminalDomains C (y.sign, y.label) ++ C.useDomains y) ++
    (coordinateKeyDomains C y ++
      [Metric.ball (fun j => (b j : ℂ)) (keyRadius C (useLevel y) y)]) at hU
  rcases List.mem_append.mp hU with base | cut
  · refine Or.inl (List.mem_flatMap.mpr ⟨y, List.mem_append_left _ (List.mem_singleton_self y), ?_⟩)
    exact List.mem_append_left _ (List.mem_append_left _ base)
  · exact (List.mem_append.mp cut).imp_right List.mem_singleton.mp

/-- A set listed for a label is a key domain of any use of that label, or a key domain or the
key ball of its band use. Source: 03-separation.tex:91–98,106–112; 04-calculus.tex:46–77. -/
theorem mem_coordinateLabelLists_cases (C : PacketCore Tag F n b) (y : PacketDomainUse m)
    {U : Set (ComplexSpace n)} (hU : U ∈ coordinateLabelLists C (y.sign, y.label)) :
    U ∈ coordinateKeyDomains C y ∨
      ∃ v ∈ sourceLabelBandUses (y.sign, y.label), U ∈ coordinateKeyDomains C v ∨
        U = Metric.ball (fun j => (b j : ℂ)) (keyRadius C (useLevel v + 1) v) := by
  change U ∈ (PacketRequest.labelTerminalDomains C (y.sign, y.label) ++
    C.labelDomains (y.sign, y.label)) ++ coordinateSourceLabelList C (y.sign, y.label) at hU
  rcases List.mem_append.mp hU with base | cut
  · refine Or.inl (List.mem_flatMap.mpr ⟨y, List.mem_append_left _ (List.mem_singleton_self y), ?_⟩)
    exact List.mem_append_right _ (List.mem_append_left _ base)
  · obtain ⟨v, band, listed⟩ := List.mem_flatMap.mp cut
    exact Or.inr ⟨v, band, (List.mem_append.mp listed).imp_right List.mem_singleton.mp⟩

private theorem closedBall_subset_of_keyDomain (C : PacketCore Tag F n b)
    {y : PacketDomainUse m} {ρ : ℝ} (hρ : ρ ≤ listCutRadius b (coordinateKeyDomains C y))
    {U : Set (ComplexSpace n)} (hU : U ∈ coordinateKeyDomains C y) :
    Metric.closedBall (fun j => (b j : ℂ)) (2 * ρ) ⊆ U :=
  (Metric.closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_left (hρ.trans (listCutRadius_le hU)) (by norm_num))).trans
    (closedBall_cutRadius_subset ((coordinateSourceLists_nhds C).1 y U hU))

private theorem closedBall_subset_of_keyBall {ρ r : ℝ} (hρ : ρ ≤ r / 4) (hr : 0 < r) :
    Metric.closedBall (fun j => (b j : ℂ)) (2 * ρ) ⊆ Metric.ball (fun j => (b j : ℂ)) r :=
  Metric.closedBall_subset_ball (by linarith)

/-- The closed box of the source cut lies in every set listed for a use that the source plan adds.
Source: 03-separation.tex:91–98,106–112,1146–1162; 04-calculus.tex:46–77,101–158. -/
theorem coordinateSourceRadius_newUse_subset (P : RealPacketField Tag F n b) (j : Fin n)
    (K : PacketRequest m n k b) {ρ : ℝ} (hρ : ρ ≤ coordinateSourceRadius P.core K)
    {y : PacketDomainUse m} (hy : y ∈ (coordinatePreplan P j K).working.domainUses)
    (fresh : y ∉ K.domainUses) {U : Set (ComplexSpace n)} (hU : U ∈ coordinateUseLists P.core y) :
    Metric.closedBall (fun j => (b j : ℂ)) (2 * ρ) ⊆ U := by
  obtain ⟨cut, ball⟩ := coordinateSourceRadius_le_key P j K hy
  rcases mem_coordinateUseLists_cases P.core y hU with key | rfl
  · exact closedBall_subset_of_keyDomain P.core (hρ.trans cut) key
  · exact closedBall_subset_of_keyBall (hρ.trans (ball fresh)) (keyRadius_pos P.core _ y)

/-- The closed box of the source cut lies in every set listed for a label that the source plan
adds: the label is a fixed zero or the parent of a transition, and its band use is a key cut at
depth three. Source: 03-separation.tex:91–98,106–112,1146–1162; 04-calculus.tex:46–77,101–158. -/
theorem coordinateSourceRadius_newLabel_subset (P : RealPacketField Tag F n b) (j : Fin n)
    (K : PacketRequest m n k b) {ρ : ℝ} (hρ : ρ ≤ coordinateSourceRadius P.core K)
    {x : Bool × PacketLabel m} (hx : x ∈ (coordinatePreplan P j K).working.labels)
    (fresh : x ∉ K.labels) {U : Set (ComplexSpace n)} (hU : U ∈ coordinateLabelLists P.core x) :
    Metric.closedBall (fun j => (b j : ℂ)) (2 * ρ) ⊆ U := by
  have deep (sign : Bool) (i : Fin m) (α : Space i.val)
      (cut : coordinateSourceRadius P.core K ≤
        keyRadius P.core 3 (⟨sign, ⟨i.castSucc, α⟩, none, i, .band⟩ : PacketDomainUse m))
      (listed : U ∈ coordinateLabelLists P.core (sign, ⟨i.castSucc, α⟩)) :
      Metric.closedBall (fun j => (b j : ℂ)) (2 * ρ) ⊆ U := by
    let y : PacketDomainUse m := ⟨sign, ⟨i.castSucc, α⟩, none, i, .band⟩
    have key (domain : U ∈ coordinateKeyDomains P.core y) :
        Metric.closedBall (fun j => (b j : ℂ)) (2 * ρ) ⊆ U :=
      closedBall_subset_of_keyDomain P.core ((hρ.trans cut).trans (keyRadius_le_cut P.core 3 y)) domain
    rcases mem_coordinateLabelLists_cases P.core y listed with domain | ⟨v, band, listed⟩
    · exact key domain
    · have same : v = y := by
        unfold sourceLabelBandUses at band
        rw [dif_pos (show (y.sign, y.label).2.1.val < m from i.isLt)] at band
        exact List.mem_singleton.mp band
      subst same
      rcases listed with domain | rfl
      · exact key domain
      · refine closedBall_subset_of_keyBall ((hρ.trans cut).trans ?_) (keyRadius_pos P.core _ _)
        rw [useLevel_bandUse sign i α none]
        exact (keyRadius_succ_div P.core 2 _).le
  have planned : x ∈ (buildInitialSourcePlan (coordinateCore P j) K).working.labels := hx
  rcases (mem_buildInitialSourcePlan_labels (coordinateCore P j) K x).mp planned with
      (asked | ⟨u, zero, rfl⟩) | ⟨t, ht, rfl⟩
  · exact (fresh asked).elim
  · have fixed : u ∈ fixedZeroUses P.core := (mem_fixedZeroUses P.core u).mpr (Or.inl zero)
    have cut := coordinateSourceRadius_le_zero P.core K fixed
    simp only [sourceZeroUses, List.mem_flatMap, List.mem_map] at zero
    obtain ⟨sign, _, i, _, rfl⟩ := zero
    exact deep sign i 0 cut hU
  · exact deep t.sign t.band t.prefixValues (coordinateSourceRadius_le_generated P.core K ht
      (sourceUse_mem_coordinateGeneratedUses P j t (y := sourceParentUse t)
        (Or.inl List.mem_cons_self))) hU

#print axioms coordinateSourceRadius_newUse_subset
#print axioms coordinateSourceRadius_newLabel_subset

end Hilbert16.OrdinaryPacketPackages
