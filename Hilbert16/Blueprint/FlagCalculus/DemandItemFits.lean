import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
/-! # Item lists of a tail demand

A tail (an owning derivative symbol, a packet tail, a band root) prepares a request by its
demand: the request with the finite base demands its construction evaluates. The ordinary room of
a later finite request is fixed inside the finitely many coefficient domains that the request
uses, and shrunk finitely often (03-separation.tex:91–98). So the demand lists, item by item, the
ordinary domains that its base demand of one item uses: the coefficient domains of the base
terminal labels it generates, the requirements it adds, the base core's own item lists of the
base items it generates, and the balls of the room cuts it makes. A later request whose room lies
in the lists of its new items has a demand whose new base items fit that room, and whose room cut
is idle on it. These are the item lists (`PacketCore.transitionDomains`, `labelDomains`,
`useDomains`) of a core evaluated through the tail.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Finite lists of ordinary domains, one per item (transition, label pair, domain use), each a
neighbourhood of the germ point, the lists of a transition growing with its budget.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/
structure ItemDomainLists (m n : ℕ) (b : Space n) where
  transition : TransitionRequest m → List (Set (ComplexSpace n))
  label : Bool × PacketLabel m → List (Set (ComplexSpace n))
  use : PacketDomainUse m → List (Set (ComplexSpace n))
  transition_nhds : ∀ (t : TransitionRequest m) (U : Set (ComplexSpace n)),
    U ∈ transition t → U ∈ 𝓝 (fun j => (b j : ℂ))
  label_nhds : ∀ (x : Bool × PacketLabel m) (U : Set (ComplexSpace n)),
    U ∈ label x → U ∈ 𝓝 (fun j => (b j : ℂ))
  use_nhds : ∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
    U ∈ use u → U ∈ 𝓝 (fun j => (b j : ℂ))
  transition_budget : ∀ (t : TransitionRequest m) (B : ℝ) (U : Set (ComplexSpace n)),
    t.budget ≤ B → U ∈ transition t → U ∈ transition { t with budget := B }
  /-- Every listed domain is open (03-separation.tex:91–112; 04-calculus.tex:46–77). -/
  transition_open : ∀ (t : TransitionRequest m) (U : Set (ComplexSpace n)),
    U ∈ transition t → IsOpen U
  label_open : ∀ (x : Bool × PacketLabel m) (U : Set (ComplexSpace n)),
    U ∈ label x → IsOpen U
  use_open : ∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
    U ∈ use u → IsOpen U

/-- The empty lists (a demand that generates no base item beyond the request's own).
Source: 03-separation.tex:91–98. -/
def ItemDomainLists.empty : ItemDomainLists m n b where
  transition := fun _ => []
  label := fun _ => []
  use := fun _ => []
  transition_nhds := by intros; simp_all
  label_nhds := by intros; simp_all
  use_nhds := by intros; simp_all
  transition_budget := by intros; simp_all
  transition_open := by intros; simp_all
  label_open := by intros; simp_all
  use_open := by intros; simp_all

/-- The base domains of a transition of the request: the coefficient domains of the terminal
labels in its window on the base core, the base core's own list of it, and the listed ones.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,101–158. -/
def ItemDomainLists.baseTransition (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (t : TransitionRequest m) : List (Set (ComplexSpace n)) :=
  PacketRequest.transitionWindowDomains C t ++ C.transitionDomains t ++ X.transition t

/-- The base domains of a label pair of the request: its coefficient domain on the base core when
it is terminal, the base core's own list of it, and the listed ones.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/
def ItemDomainLists.baseLabel (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (x : Bool × PacketLabel m) : List (Set (ComplexSpace n)) :=
  PacketRequest.labelTerminalDomains C x ++ C.labelDomains x ++ X.label x

/-- The base domains of a domain use of the request: the coefficient domain of its label on the
base core when it is terminal, the base core's own list of it, and the listed ones.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/
def ItemDomainLists.baseUse (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (u : PacketDomainUse m) : List (Set (ComplexSpace n)) :=
  PacketRequest.labelTerminalDomains C (u.sign, u.label) ++ C.useDomains u ++ X.use u

/-- Every set of the window list of a transition is the coefficient domain of a terminal label,
hence open. Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/
theorem PacketRequest.transitionWindowDomains_open (C : PacketCore Tag F n b)
    (t : TransitionRequest m) (U : Set (ComplexSpace n))
    (hU : U ∈ PacketRequest.transitionWindowDomains C t) : IsOpen U := by
  rw [PacketRequest.transitionWindowDomains] at hU
  split at hU
  · rename_i hfin
    rw [Finset.mem_toList, hfin.mem_toFinset] at hU
    obtain ⟨sign, α, hα, a, ha, hcase, rfl⟩ := hU
    exact (C.coefficient sign (α.terminalExponent hα)).domain_open
  · simp at hU

/-- The terminal-domain list of a label pair holds at most its coefficient domain, which is open.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/
theorem PacketRequest.labelTerminalDomains_open (C : PacketCore Tag F n b)
    (x : Bool × PacketLabel m) (U : Set (ComplexSpace n))
    (hU : U ∈ PacketRequest.labelTerminalDomains C x) : IsOpen U := by
  rw [PacketRequest.labelTerminalDomains] at hU
  split at hU
  · rename_i hx
    simp only [List.mem_singleton] at hU
    subst hU
    exact (C.coefficient x.1 (x.2.terminalExponent hx)).domain_open
  · simp at hU

/-- Every base domain of a transition is open. Source: 03-separation.tex:91–98. -/
theorem ItemDomainLists.baseTransition_open (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (t : TransitionRequest m) (U : Set (ComplexSpace n)) (hU : U ∈ X.baseTransition C t) :
    IsOpen U := by
  simp only [ItemDomainLists.baseTransition, List.mem_append] at hU
  rcases hU with (h | h) | h
  · exact PacketRequest.transitionWindowDomains_open C t U h
  · exact C.transitionDomains_open t U h
  · exact X.transition_open t U h

/-- Every base domain of a label pair is open. Source: 03-separation.tex:91–98. -/
theorem ItemDomainLists.baseLabel_open (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (x : Bool × PacketLabel m) (U : Set (ComplexSpace n)) (hU : U ∈ X.baseLabel C x) :
    IsOpen U := by
  simp only [ItemDomainLists.baseLabel, List.mem_append] at hU
  rcases hU with (h | h) | h
  · exact PacketRequest.labelTerminalDomains_open C x U h
  · exact C.labelDomains_open x U h
  · exact X.label_open x U h

/-- Every base domain of a domain use is open. Source: 03-separation.tex:91–98. -/
theorem ItemDomainLists.baseUse_open (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (u : PacketDomainUse m) (U : Set (ComplexSpace n)) (hU : U ∈ X.baseUse C u) :
    IsOpen U := by
  simp only [ItemDomainLists.baseUse, List.mem_append] at hU
  rcases hU with (h | h) | h
  · exact PacketRequest.labelTerminalDomains_open C (u.sign, u.label) U h
  · exact C.useDomains_open u U h
  · exact X.use_open u U h

/-- A base domain of an item that the later request `R` adds beyond `L`: a domain of the base
lists (`ItemDomainLists.baseTransition`, `baseLabel`, `baseUse`) of a transition, label pair or
domain use of `R` that `L` lacks.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77. -/
def PacketRequest.NewBaseItemDomain (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (L R : PacketRequest m n k b) (U : Set (ComplexSpace n)) : Prop :=
  (∃ t ∈ R.transitions, t ∉ L.transitions ∧ U ∈ X.baseTransition C t) ∨
  (∃ x ∈ R.labels, x ∉ L.labels ∧ U ∈ X.baseLabel C x) ∨
    ∃ u ∈ R.domainUses, u ∉ L.domainUses ∧ U ∈ X.baseUse C u

/-- The demands `P` of `L` and `P'` of a later request `R` fit item by item on the lists `X`:
1. the coefficient domain of every terminal label that `P'` may use beyond `P` on the base core
   (`PacketRequest.NewLabel`) is a base domain of an item `R` adds beyond `L`;
2. so is every ordinary domain requirement of `P'` beyond those of `P` and of `R`;
3. so is every domain that the base core lists for an item `P'` adds beyond `P`
   (`PacketRequest.NewItemDomain`);
4. the room cuts of the demand are idle on every room `(W, V)` inside that of `R` (`W ⊆ V`, `V` in the
   larger box, `W` in the smaller box of `R`) whose closure lies in every base domain of every item `R`
   adds beyond `L`: the larger box of `P` within `V` lies in that of `P'`, the smaller box of `P`
   within `W` in that of `P'` (a forward family keeps its base room, inside the room of its later
   request, 03-separation.tex:91–112).
Source: 03-separation.tex:91–98,106–112,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/
def DemandItemFits (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (L R P P' : PacketRequest m n k b) : Prop :=
  (∀ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m),
    PacketRequest.NewLabel C P P' sign α →
      PacketRequest.NewBaseItemDomain C X L R (C.coefficient sign (α.terminalExponent hα)).domain) ∧
  (∀ U ∈ P'.ordinaryDomainRequirements, U ∉ P.ordinaryDomainRequirements →
    U ∉ R.ordinaryDomainRequirements → PacketRequest.NewBaseItemDomain C X L R U) ∧
  (∀ U : Set (ComplexSpace n), PacketRequest.NewItemDomain C P P' U →
    PacketRequest.NewBaseItemDomain C X L R U) ∧
  (∀ V W : Set (ComplexSpace n), V ⊆ R.ordinary.larger → W ⊆ R.ordinary.smaller → W ⊆ V →
    (∀ U : Set (ComplexSpace n), PacketRequest.NewBaseItemDomain C X L R U → closure V ⊆ U) →
      P.ordinary.larger ∩ V ⊆ P'.ordinary.larger ∧ P.ordinary.smaller ∩ W ⊆ P'.ordinary.smaller)

open Classical in
/-- The two root labels `⟨p, π⟩` of a tail, one per sign. -/
def PacketRequest.rootPair (p : Fin m) (π : Space p.val) : Finset (Bool × PacketLabel m) :=
  {(true, ⟨p.castSucc, π⟩), (false, ⟨p.castSucc, π⟩)}

/-- An item-free request over given roots: no labels beyond the roots, no domain uses, no
transitions and no ordinary domain requirements. Its room and its other controls are arbitrary.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–54. -/
def PacketRequest.ItemFree (E : PacketRequest m n k b) (roots : Finset (Bool × PacketLabel m)) :
    Prop :=
  E.labels ⊆ roots ∧ E.domainUses = [] ∧ E.transitions = [] ∧ E.ordinaryDomainRequirements = []

/-- The demand `P` of a request `E` adds only domains of the list `Lst`, and its room cuts are idle
on the rooms inside that of `E` whose closure lies in `Lst`:
1. the coefficient domain of every terminal label that `P` may use beyond `E` lies in `Lst`;
2. so does every ordinary domain requirement of `P` beyond those of `E`;
3. so does every domain that the core lists for an item `P` adds beyond `E`;
4. every room `(W, V)` inside that of `E` (`W ⊆ V`, `V` in the larger box, `W` in the smaller box)
   whose closure lies in every domain of `Lst` lies in the room of `P`.
This is `DemandItemFits` with the request itself as the earlier demand and one list for all items.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–54. -/
def DemandFloor (C : PacketCore Tag F n b) (Lst : List (Set (ComplexSpace n)))
    (E P : PacketRequest m n k b) : Prop :=
  (∀ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m),
    PacketRequest.NewLabel C E P sign α → (C.coefficient sign (α.terminalExponent hα)).domain ∈ Lst) ∧
  (∀ U ∈ P.ordinaryDomainRequirements, U ∉ E.ordinaryDomainRequirements → U ∈ Lst) ∧
  (∀ U : Set (ComplexSpace n), PacketRequest.NewItemDomain C E P U → U ∈ Lst) ∧
  (∀ V W : Set (ComplexSpace n), V ⊆ E.ordinary.larger → W ⊆ E.ordinary.smaller → W ⊆ V →
    (∀ U ∈ Lst, closure V ⊆ U) → V ⊆ P.ordinary.larger ∧ W ⊆ P.ordinary.smaller)

end Hilbert16.Blueprint
