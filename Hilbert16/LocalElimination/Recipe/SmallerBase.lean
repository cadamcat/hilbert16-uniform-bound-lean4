import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
/-! # Common bases for the evaluation of packet operands

A smaller base of a packet core is the same packet on a smaller room. Its raw and central
representatives are local restrictions of the original ones at the same tag, and on a room of
sheets, taken label by label, it keeps every original raw representative at its own tag. The room
holds the ready parts of fitted families: for every controlled family of tests with fitted room
heights, past one threshold of chart comparisons for the family, every evaluation of the original
reads the labels its request asks inside the room. It has the same backgrounds, logarithms, real
lift, cutoffs, tree and free domain, a smaller real room cofinal for every request, and the same
ordinary domains of every item that a later request may add: the coefficient domains and the
transition, label and use lists.

So the rooms of sheets of finitely many smaller bases of one core meet in such a room
(`ReadySheetRoom.iInter`). A room that fits a later request on the original fits it on a smaller
base, so the room-fit clause of a preparation holds on a smaller base exactly when it holds on the
original (`SmallerPacketBase.preparationRoomFit_iff`).
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,90–100,245–354,623–652`. -/

set_option autoImplicit false

namespace Hilbert16.LocalElimination

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A lifted function is locally another on a room at a set of tags: near each of its points
in the room, every representative of the first with a tag in the set is a representative of
the second with the same tag.
Source: `04-calculus.tex:90–100,239–241,1121–1124`. -/
def LiftedInclusionOn {T : Type} {d : ℕ} (U : Set (ComplexSpace d)) (tags : Set T)
    (f g : LiftedFunction T d) : Prop :=
  ∀ r x, x ∈ f.domain r → x ∈ U → f.tag r ∈ tags →
    ∃ (W : Set (ComplexSpace d)) (s : g.Representative),
      IsOpen W ∧ x ∈ W ∧ W ⊆ f.domain r ∧ W ⊆ g.domain s ∧
        g.tag s = f.tag r ∧ Set.EqOn (f.value r) (g.value s) W

/-- An inclusion on a room at a set of tags holds on every smaller room at every smaller set
of tags. -/
theorem LiftedInclusionOn.mono {T : Type} {d : ℕ} {U V : Set (ComplexSpace d)}
    {tags tags' : Set T} {f g : LiftedFunction T d} (hVU : V ⊆ U) (htags : tags' ⊆ tags)
    (h : LiftedInclusionOn U tags f g) : LiftedInclusionOn V tags' f g :=
  fun r x hx hxV ht => h r x hx (hVU hxV) (htags ht)

theorem liftedInclusionOn_refl {T : Type} {d : ℕ} (f : LiftedFunction T d) :
    LiftedInclusionOn Set.univ Set.univ f f :=
  fun r _ hx _ _ => ⟨f.domain r, r, f.domain_open r, hx, Subset.rfl, Subset.rfl, rfl,
    fun _ _ => rfl⟩

/-- A lifted function keeps the sheets of another on a room of sheets: at each tag, every
representative of the first at a point of the room of that tag is, near the point, a
representative of the second with the same tag.
Source: `03-separation.tex:105–109`; `04-calculus.tex:90–100,239–241`. -/
def LiftedSheetsOn {T : Type} {d : ℕ} (room : T → Set (ComplexSpace d))
    (f g : LiftedFunction T d) : Prop :=
  ∀ t, LiftedInclusionOn (room t) {t} f g

/-- Sheets kept on a room are kept on every smaller room. -/
theorem LiftedSheetsOn.mono {T : Type} {d : ℕ} {room room' : T → Set (ComplexSpace d)}
    {f g : LiftedFunction T d} (hroom : ∀ t, room' t ⊆ room t) (h : LiftedSheetsOn room f g) :
    LiftedSheetsOn room' f g :=
  fun t => (h t).mono (hroom t) Subset.rfl

/-- A lifted function keeps its own sheets everywhere. -/
theorem liftedSheetsOn_refl {T : Type} {d : ℕ} (room : T → Set (ComplexSpace d))
    (f : LiftedFunction T d) : LiftedSheetsOn room f f :=
  fun _ => (liftedInclusionOn_refl f).mono (subset_univ _) (subset_univ _)

/-- The fitted heights of the rooms of a test: the room conditions of a chart test that do not
read the chart's backgrounds. Each room ends within twice its side width above its side, the side
width is at most twice its minimal polynomial size, the buffer power exceeds the side power by
two, and the first band reaches below the real ray only within angular height `1/Λ₀`. These are
the fixed angular rooms of a finite request on which the primitives are holomorphic.
Source: `04-calculus.tex:40–56,128–133`; `02-flags.tex:581–634,656–657`;
`03-separation.tex:114–147`. -/
def FittedRoomHeights {R : PacketRequest m n k b} (T : PacketTest F n b R) : Prop :=
  (∀ sign j u, (T.geometry.room sign j).start < u →
    (T.geometry.room sign j).upper u ≤
        (T.geometry.room sign j).side u + 2 * (T.geometry.room sign j).sideWidth u ∧
      (T.geometry.room sign j).sideWidth u ≤
        2 / (T.geometry.constant * T.path.rate j u *
          (1 + T.path.referenceLog j u) ^ T.geometry.bufferPower)) ∧
  T.geometry.sidePower + 2 ≤ T.geometry.bufferPower ∧
  ∀ sign (j : Fin m), j.val = 0 → ∀ u, (T.geometry.room sign j).start < u →
    -(1 / T.path.rate j u) ≤ (T.geometry.room sign j).lower u

/-- The band rooms of a test on which its request asks a raw label of the core: the band room of
a band label that the request lists or uses for a main raw, and the band room of the owner of a
main-raw use of a terminal label. Every region on which an evaluation must read a raw label lies
in these rooms (`PacketEvaluation.requested_band`, `requested_domains`, `fringe_overlap`).
Source: `03-separation.tex:78–112`; `04-calculus.tex:46–56,90–109`. -/
def AskedRaw {R : PacketRequest m n k b} (T : PacketTest F n b R) (sign : Bool)
    (α : PacketLabel m) (z : ℂ) : Prop :=
  (∃ (j : Fin m) (a : Space j.val), α = ⟨j.castSucc, a⟩ ∧
      ((sign, α) ∈ R.labels ∨
        ∃ u ∈ R.domainUses, u.sign = sign ∧ u.label = α ∧ u.backgroundNode = none) ∧
      z ∈ (T.geometry.room sign j).domain) ∨
    α.1 = Fin.last m ∧ ∃ u ∈ R.domainUses, u.sign = sign ∧ u.label = α ∧
      u.backgroundNode = none ∧ z ∈ (T.geometry.room sign u.owner).domain

/-- A band room is open. -/
theorem bandRoom_domain_open {sign : Bool} (B : BandRoom sign) : IsOpen B.domain := by
  have h : Continuous (signedHeight sign) := continuous_const.mul Complex.continuous_im
  exact (isOpen_lt continuous_const Complex.continuous_re).and
    ((isOpen_lt (B.continuous_lower.comp Complex.continuous_re) h).and
      (isOpen_lt h (B.continuous_upper.comp Complex.continuous_re)))

/-- The points at which a request asks a raw label form an open set. -/
theorem askedRaw_open {R : PacketRequest m n k b} (T : PacketTest F n b R) (sign : Bool)
    (α : PacketLabel m) : IsOpen {z | AskedRaw T sign α z} := by
  rw [isOpen_iff_forall_mem_open]
  rintro z (⟨j, a, hα, hask, hz⟩ | ⟨hlast, u, hu, hs, hl, hbg, hz⟩)
  · exact ⟨_, fun w hw => Or.inl ⟨j, a, hα, hask, hw⟩, bandRoom_domain_open _, hz⟩
  · exact ⟨_, fun w hw => Or.inr ⟨hlast, u, hu, hs, hl, hbg, hw⟩, bandRoom_domain_open _, hz⟩

/-- A room of sheets of a core: for each raw label and each determination (tag), a set of
complex inputs, which holds the late part of every evaluation of the core along every test with
fitted room heights, at the labels the test's request asks and at the determinations that the
evaluation reads them in. From some real part on, which may depend on the test and on the
evaluation, every point at which the request asks a raw label lies in the room of that label at
the evaluation's lift of it: the band's lift on its band and owning fringe, the terminal lift at
terminal labels (`PacketEvaluation.raw_lift`, `raw_terminal_lift`). Raws of different labels
may have different domains, so the room is taken label by label.
Source: `03-separation.tex:91–112` (estimates hold eventually at infinity on the same path,
with smaller ordinary neighbourhoods and starts farther out; the return time to a smaller
ordinary neighbourhood may depend on the test); `04-calculus.tex:46–77,128–133,623–652`. -/
def SheetRoom (C : PacketCore Tag F n b)
    (room : Bool → PacketLabel m → Tag → Set (ComplexSpace (n + k))) : Prop :=
  ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R), FittedRoomHeights T →
    ∀ E : PacketEvaluation C T,
    ∃ start : ℝ, ∀ (sign : Bool) (α : PacketLabel m) (z : ℂ), AskedRaw T sign α z →
      start < z.re → T.input z ∈ room sign α ((E.raw sign α).lift)

/-- The whole space is a room of sheets of every core. -/
theorem SheetRoom.univ (C : PacketCore Tag F n b) :
    SheetRoom C fun _ _ _ => (Set.univ : Set (ComplexSpace (n + k))) :=
  fun _ _ _ _ => ⟨0, fun _ _ _ _ _ => trivial⟩

/-- A room of sheets is a room of sheets of every larger room. -/
theorem SheetRoom.mono {C : PacketCore Tag F n b}
    {room room' : Bool → PacketLabel m → Tag → Set (ComplexSpace (n + k))}
    (hroom : ∀ sign α t, room sign α t ⊆ room' sign α t) (h : SheetRoom C room) :
    SheetRoom C room' := by
  intro R T hT E
  obtain ⟨start, hstart⟩ := h R T hT E
  exact ⟨start, fun sign α z hz hlate => hroom _ _ _ (hstart sign α z hz hlate)⟩

/-- Finitely many rooms of sheets of one core meet in a room of sheets: past the latest of their
finitely many starts. This is the common smaller room of finitely many operands.
Source: `04-calculus.tex:647–650` (finite intersections of the primitive safe sets suffice);
`03-separation.tex:91–112`. -/
theorem SheetRoom.iInter {C : PacketCore Tag F n b} {s : ℕ}
    {room : Fin s → Bool → PacketLabel m → Tag → Set (ComplexSpace (n + k))}
    (h : ∀ i, SheetRoom C (room i)) :
    SheetRoom C fun sign α t => ⋂ i, room i sign α t := by
  intro R T hT E
  choose start hstart using fun i => h i R T hT E
  obtain ⟨u, hu⟩ := (Set.finite_range start).bddAbove
  have hle : ∀ i, start i ≤ u := fun i => hu (Set.mem_range_self i)
  refine ⟨u, fun sign α z hz hlate => ?_⟩
  exact mem_iInter.mpr fun i => hstart i sign α z hz ((hle i).trans_lt hlate)

/-- A room of sheets of a core, label by label, holds the ready parts of fitted families: for
every controlled family of tests with fitted room heights there is a threshold of chart
comparisons such that, along every test that reads the inputs of a member on smaller band
rooms, every evaluation of the core reads every asked raw label, at every point where the
threshold is ready, inside the room of that label at the evaluation's lift of it. The
threshold is one for the whole family: the primitives are covered past a threshold common to a
controlled family (`ChartFramePacketOfArguments.family_coverage`).
Source: `03-separation.tex:78–112`; `04-calculus.tex:46–56,90–109,128–133`. -/
def ReadySheetRoom (C : PacketCore Tag F n b)
    (room : Bool → PacketLabel m → Tag → Set (ComplexSpace (n + k))) : Prop :=
  ∀ (R : PacketRequest m n k b) (ι : Type) (A : ControlledPacketTests F b R ι),
    (∀ i, FittedRoomHeights (A.test i)) →
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, OneRateLayers.ChartComparison e) ∧
      ∀ (i : ι) (R' : PacketRequest m n k b) (U : PacketTest F n b R'),
        (A.test i).SameInputs U →
        (∀ sign j, (U.geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain) →
        ∀ (E : PacketEvaluation C U) (sign : Bool) (α : PacketLabel m) (z : ℂ),
          AskedRaw U sign α z → H.Ready U.path z.re →
            U.input z ∈ room sign α ((E.raw sign α).lift)

/-- The whole space holds the ready parts of fitted families of every core. -/
theorem ReadySheetRoom.univ (C : PacketCore Tag F n b) :
    ReadySheetRoom C fun _ _ _ => (Set.univ : Set (ComplexSpace (n + k))) :=
  fun _ _ _ _ => ⟨⟨[]⟩, fun _ he => by simp at he, fun _ _ _ _ _ _ _ _ _ _ _ => trivial⟩

/-- A room holding the ready parts of fitted families holds them in every larger room. -/
theorem ReadySheetRoom.mono {C : PacketCore Tag F n b}
    {room room' : Bool → PacketLabel m → Tag → Set (ComplexSpace (n + k))}
    (hroom : ∀ sign α t, room sign α t ⊆ room' sign α t) (h : ReadySheetRoom C room) :
    ReadySheetRoom C room' := by
  intro R ι A hA
  obtain ⟨H, hH, hcov⟩ := h R ι A hA
  exact ⟨H, hH, fun l R' U hs hd E sign α z hz hready =>
    hroom _ _ _ (hcov l R' U hs hd E sign α z hz hready)⟩

/-- Finitely many rooms holding the ready parts of fitted families meet in such a room: the
threshold is the list of all their comparisons, ready exactly where each of them is ready.
Source: `04-calculus.tex:647–650`; `03-separation.tex:91–112`. -/
theorem ReadySheetRoom.iInter {C : PacketCore Tag F n b} {s : ℕ}
    {room : Fin s → Bool → PacketLabel m → Tag → Set (ComplexSpace (n + k))}
    (h : ∀ i, ReadySheetRoom C (room i)) :
    ReadySheetRoom C fun sign α t => ⋂ i, room i sign α t := by
  intro R ι A hA
  choose H hH hcov using fun i => h i R ι A hA
  refine ⟨⟨(List.finRange s).flatMap fun i => (H i).comparisons⟩, ?_, ?_⟩
  · intro e he
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp he
    exact hH i e hi
  · intro l R' U hs hd E sign α z hz hready
    refine mem_iInter.mpr fun i => hcov i l R' U hs hd E sign α z hz ?_
    intro e he
    exact hready e (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, he⟩)

/-- A smaller base of a packet core. It is a restriction of the core: the same background
atlas, backgrounds, logarithms and real lift, a smaller real room, cofinal for every request.
It keeps the free domain, the cutoffs and the formal tree. Its raw and central representatives
are local restrictions of the original ones at the same tag, and it keeps every original raw
sheet on a room of sheets of the original, label by label, which holds the ready parts of fitted
families: past one threshold of chart comparisons for each controlled family of tests with fitted
room heights, every evaluation of the original reads the asked labels inside the room. Its smaller
room starts later along each test and lies in smaller ordinary neighbourhoods. It keeps the ordinary domains of the items that a request may
add: the coefficient domain of every terminal label and the transition, label and use lists, so a
later request reads on it the domains it reads on the original. Its own data may start the
bands later and use smaller ordinary rooms.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,280–313,623–652`. -/
structure SmallerPacketBase (C K : PacketCore Tag F n b) : Prop where
  restriction : Nonempty (PacketRestriction C K)
  free_domain : K.freeDomain = C.freeDomain
  cutoff_type : K.Cutoff = C.Cutoff
  cutoff : HEq K.cutoff C.cutoff
  tree : K.tree = C.tree
  raw : ∀ sign α, LiftedInclusionOn Set.univ Set.univ (K.raw sign α) (C.raw sign α)
  central : LiftedInclusionOn Set.univ Set.univ K.central C.central
  /-- The sheets kept on a room of the original holding the ready parts of its fitted families.
  Source: `03-separation.tex:91–112`; `04-calculus.tex:46–52,128–133,623–652`. -/
  sheets : ∃ room : Bool → PacketLabel m → Tag → Set (ComplexSpace (n + k)),
    ReadySheetRoom C room ∧
    ∀ sign α, LiftedSheetsOn (room sign α) (C.raw sign α) (K.raw sign α)
  /-- The ordinary coefficient domains of the terminal labels.
  Source: `03-separation.tex:91–98`; `04-calculus.tex:46–52`. -/
  coefficient_domain : ∀ sign ν, (K.coefficient sign ν).domain = (C.coefficient sign ν).domain
  /-- The ordinary domains of the items a request may add.
  Source: `03-separation.tex:91–98,1146–1162`; `04-calculus.tex:46–77,280–313`. -/
  transition_domains : K.transitionDomains = C.transitionDomains
  label_domains : K.labelDomains = C.labelDomains
  use_domains : K.useDomains = C.useDomains

/-- Every packet core is a smaller base of itself. -/
theorem SmallerPacketBase.refl (C : PacketCore Tag F n b) : SmallerPacketBase C C where
  restriction := ⟨{
    backgroundAtlas := rfl
    background := rfl
    logarithm := rfl
    lift := rfl
    real_subset := Subset.rfl
    cofinal := fun R => ⟨R, PacketRequest.refines_refl R,
      fun T => Eventually.of_forall T.point_admissible⟩ }⟩
  free_domain := rfl
  cutoff_type := rfl
  cutoff := HEq.rfl
  tree := rfl
  raw := fun _ _ => liftedInclusionOn_refl _
  central := liftedInclusionOn_refl _
  sheets := ⟨fun _ _ _ => Set.univ, ReadySheetRoom.univ C, fun _ _ => liftedSheetsOn_refl _ _⟩
  coefficient_domain := fun _ _ => rfl
  transition_domains := rfl
  label_domains := rfl
  use_domains := rfl

namespace SmallerPacketBase

variable {C K : PacketCore Tag F n b}

theorem backgroundAtlas_eq (h : SmallerPacketBase C K) : K.backgroundAtlas = C.backgroundAtlas :=
  h.restriction.elim fun P => P.backgroundAtlas

/-- A later request adds the same terminal labels on a smaller base as on the original. -/
theorem newLabel_iff (h : SmallerPacketBase C K) (R R' : PacketRequest m n k b) (sign : Bool)
    (α : PacketLabel m) :
    PacketRequest.NewLabel K R R' sign α ↔ PacketRequest.NewLabel C R R' sign α := by
  unfold PacketRequest.NewLabel
  rw [h.tree, h.backgroundAtlas_eq]

/-- A later request reads the same new item domains on a smaller base as on the original. -/
theorem newItemDomain_iff (h : SmallerPacketBase C K) (R R' : PacketRequest m n k b)
    (U : Set (ComplexSpace n)) :
    PacketRequest.NewItemDomain K R R' U ↔ PacketRequest.NewItemDomain C R R' U := by
  unfold PacketRequest.NewItemDomain
  rw [h.transition_domains, h.label_domains, h.use_domains]

/-- A room fits a later request on a smaller base exactly when it fits it on the original.
Source: `03-separation.tex:91–98,1146–1162`; `04-calculus.tex:46–77,280–313`. -/
theorem ordinaryRoomFits_iff (h : SmallerPacketBase C K) (R R' : PacketRequest m n k b) :
    OrdinaryRoomFits K R R' ↔ OrdinaryRoomFits C R R' := by
  unfold OrdinaryRoomFits
  simp only [h.newLabel_iff, h.newItemDomain_iff, h.coefficient_domain]

/-- The room-fit clause of a preparation holds on a smaller base exactly when it holds on the
original: the later requests of a map out of the smaller base are accounted for by the domains of
the original. Source: `03-separation.tex:91–98,106–112`; `04-calculus.tex:46–77,280–304`. -/
theorem preparationRoomFit_iff (h : SmallerPacketBase C K) {Q : PacketCore Tag F n b}
    {prep : PacketRequest m n k b → PacketRequest m n k b} :
    PreparationRoomFit K Q prep ↔ PreparationRoomFit C Q prep := by
  constructor
  · intro hK
    exact ⟨hK.prepare_refines, fun R R' O hR hfit hO =>
      (h.ordinaryRoomFits_iff O (prep R')).mp (hK.prepare_roomFits R R' O hR hfit hO)⟩
  · intro hC
    exact ⟨hC.prepare_refines, fun R R' O hR hfit hO =>
      (h.ordinaryRoomFits_iff O (prep R')).mpr (hC.prepare_roomFits R R' O hR hfit hO)⟩

/-- The terminal domain list of a label pair is the same on a smaller base. -/
theorem labelTerminalDomains_eq (h : SmallerPacketBase C K) (x : Bool × PacketLabel m) :
    PacketRequest.labelTerminalDomains K x = PacketRequest.labelTerminalDomains C x := by
  unfold PacketRequest.labelTerminalDomains
  split <;> simp [h.coefficient_domain]

open Classical in
private theorem finite_toList_congr {α : Type} {S S' : Set α} (hS : S = S') :
    (if h : S.Finite then h.toFinset.toList else []) =
      (if h : S'.Finite then h.toFinset.toList else []) := by
  subst hS
  rfl

/-- The window list of a transition is the same on a smaller base. -/
theorem transitionWindowDomains_eq (h : SmallerPacketBase C K) (t : TransitionRequest m) :
    PacketRequest.transitionWindowDomains K t = PacketRequest.transitionWindowDomains C t := by
  unfold PacketRequest.transitionWindowDomains
  refine finite_toList_congr ?_
  ext U
  simp only [Set.mem_ofPred_eq, h.tree, h.backgroundAtlas_eq, h.coefficient_domain]

/-- The base domains of a label pair, a domain use and a transition are the same on a smaller
base. Source: `03-separation.tex:91–98`; `04-calculus.tex:46–77,280–313`. -/
theorem baseLabel_eq (h : SmallerPacketBase C K) (X : ItemDomainLists m n b)
    (x : Bool × PacketLabel m) :
    ItemDomainLists.baseLabel K X x = ItemDomainLists.baseLabel C X x := by
  unfold ItemDomainLists.baseLabel
  rw [h.labelTerminalDomains_eq, h.label_domains]

theorem baseUse_eq (h : SmallerPacketBase C K) (X : ItemDomainLists m n b)
    (u : PacketDomainUse m) :
    ItemDomainLists.baseUse K X u = ItemDomainLists.baseUse C X u := by
  unfold ItemDomainLists.baseUse
  rw [h.labelTerminalDomains_eq, h.use_domains]

theorem baseTransition_eq (h : SmallerPacketBase C K) (X : ItemDomainLists m n b)
    (t : TransitionRequest m) :
    ItemDomainLists.baseTransition K X t = ItemDomainLists.baseTransition C X t := by
  unfold ItemDomainLists.baseTransition
  rw [h.transitionWindowDomains_eq, h.transition_domains]

end SmallerPacketBase

end Hilbert16.LocalElimination
