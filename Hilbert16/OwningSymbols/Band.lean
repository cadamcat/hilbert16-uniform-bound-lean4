import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Band expansions of tails

A band function at the label `⟨i, π⟩` expands on the owning fringes of band `i`
in powers `W_i^a`. Its coefficients are tails beginning at band `i + 1` under the
children `⟨i + 1, (π, a)⟩`. The tail atlas of the function is grafted from those
coefficient tails; its band-`i` estimates are those of the expansion itself.
Source: 03-separation.tex:62–76,132–147; 04-calculus.tex:101–127,356–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A label beyond band `i` under the prefix `π` and the band-`i` child `a`. -/
def InChild (i : Fin m) (π : Space i.val) (a : ℝ) (α : PacketLabel m) : Prop :=
  ∃ h : i.val < α.1.val,
    (∀ l : Fin i.val, α.2 ⟨l.val, lt_trans l.isLt h⟩ = π l) ∧ α.2 ⟨i.val, h⟩ = a

/-- The coefficient tails of a band-`i` expansion of `root` at the label `⟨i, π⟩`:
the children `a` with left-finite sets, the coefficient functions and their
tails at `⟨i + 1, (π, a)⟩` (vanishing for absent children), the independence of
`root`, and, on the first band, a holomorphic central function for `root`.
Source: 03-separation.tex:62–76; 04-calculus.tex:101–127,141–158,356–390. -/
structure BandData (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m)
    (hi : i.val + 1 < m) (π : Space i.val) (root : Bool → LiftedFunction Tag (n + k)) where
  children : Bool → Set ℝ
  children_left_finite : ∀ sign M, (children sign ∩ Set.Iic M).Finite
  coefficient : ℝ → Bool → LiftedFunction Tag (n + k)
  tail : ∀ a, PacketTailCore C D ⟨i.val + 1, hi⟩ (Fin.snoc π a) (coefficient a)
  tail_keeps : ∀ a, (tail a).KeepsOrders
  absent : ∀ sign a, a ∉ children sign →
    ∀ r x, x ∈ (coefficient a sign).domain r → (coefficient a sign).value r x = 0
  absent_tail : ∀ sign a, a ∉ children sign → ∀ ν, ((tail a).atlas.tree.array sign).coeff ν = 0
  root_formula : ∀ sign, ∃ f : PacketFormula C, LocalPacketFormula C (root sign) f
  root_independent : ∀ sign,
    (root sign).IndependentBefore (fun l => (F.freeNode l).val) i.val
  first : i.val = 0 → ∃ central : LiftedFunction Tag (n + k),
    (∀ r, AnalyticOnNhd ℂ (central.value r) (central.domain r)) ∧
    (∀ sign r x, x ∈ (root sign).domain r →
      Nonempty (RepresentativeAt central ((root sign).tag r) x)) ∧
    ∀ sign lift x (r : RepresentativeAt (root sign) lift x)
      (s : RepresentativeAt central lift x), r.value = s.value

open Classical in
/-- An atlas grafted from band data: `root` at `⟨i, π⟩`, the coefficient tails
under their children, globally defined zero raws at every other label.
Source: 03-separation.tex:62–76,238–253. -/
structure BandAtlas {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) where
  atlas : PacketAtlas Tag F n b
  root_eq : ∀ sign, atlas.raw sign ⟨i.castSucc, π⟩ = root sign
  child_raw : ∀ sign a α, InChild i π a α → atlas.raw sign α = (BD.tail a).atlas.raw sign α
  other_raw : ∀ sign (α : PacketLabel m), α ≠ ⟨i.castSucc, π⟩ → (∀ a, ¬ InChild i π a α) →
    (∀ t : Tag, ∃ r : (atlas.raw sign α).Representative,
      (atlas.raw sign α).tag r = t ∧ (atlas.raw sign α).domain r = Set.univ) ∧
    ∀ r x, (atlas.raw sign α).value r x = 0
  root_children : ∀ sign, atlas.tree.children sign i π = BD.children sign
  child_children : ∀ sign a (j : Fin m) (β : Space j.val), InChild i π a ⟨j.castSucc, β⟩ →
    atlas.tree.children sign j β = (BD.tail a).atlas.tree.children sign j β
  array : ∀ sign ν, (atlas.tree.array sign).coeff ν =
    if ∀ (j : Fin m) (hj : j.val < i.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩ then
      ((BD.tail (exponentCoordinates m ν i)).atlas.tree.array sign).coeff ν
    else 0

open Classical in
/-- The band-`i` part of the requested part of a request: its band-`i` labels with
the two root labels, its band-`i` uses and transitions, and its words. The band
root is evaluated and estimated there. Source: 04-calculus.tex:101–127,356–390. -/
def bandPart (i : Fin m) (π : Space i.val) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { tailRequested i π R with
    labels := (tailRequested i π R).labels.filter (fun x => x.2.1.val = i.val)
    domainUses := R.domainUses.filter (fun u => decide (u.label.1.val = i.val))
    transitions := R.transitions.filter (fun t => decide (t.band = i)) }

/-- The same band selection keeps covered labels, uses and transitions.
Source: 03-separation.tex:132–147; 04-calculus.tex:101–127,356–390. -/
theorem bandPart_heldDemandsKept (i : Fin m) (π : Space i.val)
    {R Q : PacketRequest m n k b} (kept : WordsItemsKept R Q) :
    WordsItemsKept (bandPart i π R) (bandPart i π Q) := by
  classical
  have tail := tailRequested_heldDemandsKept i π kept
  refine ⟨kept.1, ?_, ?_, kept.2.normalizations, ?_, ?_⟩
  · intro j hj l mem touches
    obtain ⟨listed, band⟩ := Finset.mem_filter.mp mem
    exact Finset.mem_filter.mpr ⟨tail.2.labels j hj l listed touches, band⟩
  · intro j hj u mem touches
    obtain ⟨listed, band⟩ := List.mem_filter.mp mem
    exact List.mem_filter.mpr ⟨kept.2.uses j hj u listed touches, band⟩
  · intro j hj t mem before fresh
    obtain ⟨listed, band⟩ := List.mem_filter.mp mem
    have bound : t.band = i := of_decide_eq_true band
    have parent := tail.2.transitions j hj t listed before
      (fun old => fresh (List.mem_filter.mpr ⟨old, band⟩))
    exact Finset.mem_filter.mpr ⟨parent, congrArg Fin.val bound⟩
  · intro j hj t mem earlier
    obtain ⟨listed, band⟩ := List.mem_filter.mp mem
    exact List.mem_filter.mpr ⟨kept.2.earlierTransitions j hj t listed earlier, band⟩

/-- Estimates of a grafted atlas on band-`i` demands: the labels at band `i`
and the transitions at band `i`, along every controlled family with the packet's
differentiated bounds. These are the estimates of the expansion itself.
Source: 04-calculus.tex:101–127,141–158,356–390. -/
structure BandRootEstimates {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) where
  demand : ∀ R : PacketRequest m n k b, PrefixTailRequest i π R → PacketRequest m n k b
  demand_root : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) (sign : Bool),
    (sign, ⟨i.castSucc, π⟩) ∈ (demand R hR).labels
  demand_guarded : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R),
    TailUsesGuarded R → TailUsesGuarded (demand R hR)
  /-- Every band-`i` label, use, transition and word of `R` is demanded. -/
  demand_band : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R),
    (∀ sign α, (sign, α) ∈ R.labels → α.1.val = i.val → (sign, α) ∈ (demand R hR).labels) ∧
    (∀ u ∈ R.domainUses, u.label.1.val = i.val → u ∈ (demand R hR).domainUses) ∧
    (∀ t ∈ R.transitions, t.band = i → t ∈ (demand R hR).transitions) ∧
    R.derivatives ⊆ (demand R hR).derivatives
  /-- Only band-`i` labels and transitions are demanded. -/
  demand_only : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R),
    (∀ sign α, (sign, α) ∈ (demand R hR).labels → α.1.val = i.val) ∧
    (∀ t ∈ (demand R hR).transitions, t.band = i)
  /-- The demand adds finite demands and orders only, as a loose preparation. -/
  demand_loose : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R),
    RequestControlsLoose (demand R hR) R
  /-- The demand keeps the orders of the request. -/
  demand_orders : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R),
    (demand R hR).jetOrder = R.jetOrder ∧ (demand R hR).taylorOrder = R.taylorOrder
  demand_raiseSideWeight : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R)
    (W : ℝ), demand (R.raiseSideWeight W) hR = (demand R hR).raiseSideWeight W
  /-- Every required transition is generated by a transition at
  the same band. Keeping that input entry keeps the generated entry.
  Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
  demand_transitions : ∀ (L R : PacketRequest m n k b) (hL : PrefixTailRequest i π L)
    (hR : PrefixTailRequest i π R),
    TransitionOrigins L.transitions R.transitions
      (demand L hL).transitions (demand R hR).transitions
  demand_growthExtension : ∀ (L R : PacketRequest m n k b) (hL : PrefixTailRequest i π L)
    (hR : PrefixTailRequest i π R), L.GrowthExtension R →
      (demand L hL).GrowthExtension (demand R hR)
  /-- The demand is monotone in the request. Source: 03-separation.tex:91–112;
  04-calculus.tex:34–77,101–127. -/
  demand_mono : ∀ (L R : PacketRequest m n k b) (hL : PrefixTailRequest i π L)
    (hR : PrefixTailRequest i π R), L.Refines R → (demand L hL).Refines (demand R hR)
  /-- The demand reads only the shape of the request: requests with the same labels, domain
  uses, transitions and words have demands with the same shape (its room cuts may differ).
  Source: 03-separation.tex:93–103; 04-calculus.tex:101–127,245–313. -/
  demand_sameShape : ∀ (L L' : PacketRequest m n k b) (hL : PrefixTailRequest i π L)
    (hL' : PrefixTailRequest i π L'), L.SameGrowthShape L' → (demand L hL).SameGrowthShape (demand L' hL')
  /-- The demand fits item by item on lists of its own (`DemandItemFits`): the base
  terminal labels, requirements and base item domains that the demand of a later request adds are
  base domains of items the later request adds, and its room cuts are idle on a room inside those
  lists. The lists are chosen with the tail, before any request.
  Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/
  demand_itemFits : ∃ X : ItemDomainLists m n b, ∀ (L R : PacketRequest m n k b)
    (hL : PrefixTailRequest i π L) (hR : PrefixTailRequest i π R), L.Refines R →
      DemandItemFits C X L R (demand L hL) (demand R hR)
  /-- The demand of an item-free request (`PacketRequest.ItemFree` over the two band roots)
  adds only domains of one finite list of neighbourhoods of the germ point, chosen with the
  estimates before any request, and its room cuts are idle on every room inside the request's
  room whose closure lies in that list (`DemandFloor`).
  Source: 03-separation.tex:91–98; 04-calculus.tex:46–54. -/
  demand_floor : ∃ Lst : List (Set (ComplexSpace n)),
    (∀ U ∈ Lst, U ∈ nhds (fun j => (b j : ℂ))) ∧
    (∀ U ∈ Lst, IsOpen U) ∧
    ∀ (E : PacketRequest m n k b) (hE : PrefixTailRequest i π E),
      E.ItemFree (PacketRequest.rootPair i π) → DemandFloor C Lst E (demand E hE)
  /-- The band root is evaluated on the band part of the request along every test of a
  request refining the demand. -/
  evaluate : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R)
    (W : PacketRequest m n k b), (demand R hR).Refines W →
    ∀ (T : PacketTest F n b W) (E : PacketEvaluation C T), TailEvalOn (bandPart i π R) BA.atlas E
  /-- Forgetting demands at an unchanged backstep preserves the evaluated domains.
  Source: 03-separation.tex:91–112, 04-calculus.tex:93–109,356–390. -/
  evaluate_weaken : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R)
    (W W' : PacketRequest m n k b) (hW : (demand R hR).Refines W) (hW' : (demand R hR).Refines W')
    (h : W.Refines W') (hB : W.backstep = W'.backstep)
    (T : PacketTest F n b W') (E : PacketEvaluation C T),
    (evaluate R hR W hW (T.weaken h) (E.weaken h)).domain = (evaluate R hR W' hW' T E).domain
  /-- Request-level growth constants of the tail labels. -/
  growth : PacketRequest m n k b → ℝ → ℝ
  growth_raiseSideWeight : ∀ (L : PacketRequest m n k b) (W K : ℝ),
    growth (L.raiseSideWeight W) K = growth L K
  /-- The growth constants read only the shape of the smaller request.
  Source: 03-separation.tex:93–103; 04-calculus.tex:245–313. -/
  growth_sameShape : ∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' →
    ∀ K, growth L K = growth L' K
  growthOfBase : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R)
    (W : PacketRequest m n k b) (hW : (demand R hR).Refines W)
    (ι : Type) (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (L : PacketRequest m n k b) (hL : PrefixTailRequest i π L) (K : ℝ), L.GrowthExtension R →
    PacketLabelGrowth A E (demand L hL) K →
      TailLabelGrowth L (bandPart i π R) BA.atlas A
        (fun a => evaluate R hR W hW (A.test a) (E a)) (growth L K)
  /-- The side weight that absorbs the tail's logarithmic losses. -/
  sideNeed : PacketRequest m n k b → ℝ → ℝ
  sideNeed_raiseSideWeight : ∀ (R : PacketRequest m n k b) (W K : ℝ),
    sideNeed (R.raiseSideWeight W) K = sideNeed R K
  /-- Along every controlled family of such a request with the packet's
  differentiated bounds, on which the demanded labels grow at `K`, and whose
  side weight pays `sideNeed`, the evaluations have tail bounds. -/
  bounds : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R), TailUsesGuarded R →
    ∀ (W : PacketRequest m n k b) (hW : (demand R hR).Refines W)
    (ι : Type) (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
    PacketLabelGrowth A E (demand R hR) K → sideNeed R K ≤ R.minimumSideWeight →
      Nonempty (TailBoundsOn (bandPart i π R) BA.atlas A E B
        (fun a => evaluate R hR W hW (A.test a) (E a)))

end Hilbert16.OwningSymbols
