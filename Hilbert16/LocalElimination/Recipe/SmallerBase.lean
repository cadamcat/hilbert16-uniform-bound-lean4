import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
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

/-- A lifted function keeps the sheets of another on a room of sheets: at each tag, every
representative of the first at a point of the room of that tag is, near the point, a
representative of the second with the same tag.
Source: `03-separation.tex:105–109`; `04-calculus.tex:90–100,239–241`. -/
def LiftedSheetsOn {T : Type} {d : ℕ} (room : T → Set (ComplexSpace d))
    (f g : LiftedFunction T d) : Prop :=
  ∀ t, LiftedInclusionOn (room t) {t} f g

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

namespace SmallerPacketBase

variable {C K : PacketCore Tag F n b}

end SmallerPacketBase

end Hilbert16.LocalElimination
