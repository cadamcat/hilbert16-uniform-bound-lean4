import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.TerminalOpenDomain
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.TailWindow
/-!
# Evaluation of a dependent owning symbol on its band demand

Source: 04-calculus.tex:93–109,356–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section SymbolEval

open scoped Classical
open Classical

variable {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
  {slot : ComplexDerivativeSlot (n + k)}
  {σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ slot' : ComplexDerivativeSlot (n + k),
    SymbolTail C D q slot'}
  {hsource : LaterSlotSources C D i hi slot σ}
  {BA : BandAtlas (symbolBandData C D i hi slot σ hsource)}
  {W : PacketRequest m n k b} {T : PacketTest F n b W} {E : PacketEvaluation C T}

/-- The band room, its collar and its fringe all lie in the room. -/
private lemma packetRegion_subset_domain (sign : Bool) (j : Fin m) (region : PacketRegion) :
    (match region with
      | .band => (T.geometry.room sign j).domain
      | .collar => (T.geometry.room sign j).collar
      | .fringe => (T.geometry.room sign j).fringe) ⊆ (T.geometry.room sign j).domain := by
  cases region with
  | band => intro z hz; exact hz
  | collar => intro z hz; exact hz.1
  | fringe => intro z hz; exact hz.1

/-- No label of band `i` lies under a band-`i` child. -/
private lemma not_inChild_at_band {α : PacketLabel m} (h : α.1.val = i.val) (a : ℝ) :
    ¬ InChild i (0 : Space i.val) a α := by
  intro ⟨hlt, _, _⟩
  simp only [h] at hlt
  exact lt_irrefl _ hlt

/-- Every background use of the symbol demand names a background node. -/
private lemma symbolBackgroundUses_node_some {R : PacketRequest m n k b}
    {u : PacketDomainUse m} (hu : u ∈ symbolBackgroundUses C i hi R) :
    u.backgroundNode ≠ none := by
  unfold symbolBackgroundUses at hu
  rw [List.mem_append] at hu
  rcases hu with hu | hu
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hu
    simp
  · obtain ⟨_, -, ht⟩ := List.mem_flatMap.mp hu
    obtain ⟨_, -, hsl⟩ := List.mem_flatMap.mp ht
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hsl
    simp

/-- Domain of the grafted evaluation: the owning room at the root, the plane on
the rest of band `i`, and empty elsewhere. -/
private def symbolEvalDomain (T : PacketTest F n b W) (i : Fin m) (sign : Bool)
    (α : PacketLabel m) : Set ℂ :=
  if α = ⟨i.castSucc, (0 : Space i.val)⟩ then (T.geometry.room sign i).domain
  else if α.1.val = i.val then Set.univ else ∅

private lemma symbolEvalDomain_root (T : PacketTest F n b W) (i : Fin m) (sign : Bool) :
    symbolEvalDomain T i sign ⟨i.castSucc, (0 : Space i.val)⟩ =
      (T.geometry.room sign i).domain := by
  unfold symbolEvalDomain
  rw [ite_eq_left rfl]

private lemma symbolEvalDomain_band (T : PacketTest F n b W) (i : Fin m) (sign : Bool)
    (α : PacketLabel m) (hroot : α ≠ ⟨i.castSucc, (0 : Space i.val)⟩)
    (hband : α.1.val = i.val) :
    symbolEvalDomain T i sign α = Set.univ := by
  unfold symbolEvalDomain
  rw [ite_eq_right hroot, ite_eq_left hband]

private lemma symbolEvalDomain_other (T : PacketTest F n b W) (i : Fin m) (sign : Bool)
    (α : PacketLabel m) (hroot : α ≠ ⟨i.castSucc, (0 : Space i.val)⟩)
    (hband : α.1.val ≠ i.val) :
    symbolEvalDomain T i sign α = ∅ := by
  unfold symbolEvalDomain
  rw [ite_eq_right hroot, ite_eq_right hband]

private lemma symbolEvalDomain_contains_room (T : PacketTest F n b W) (i : Fin m)
    (sign : Bool) (α : PacketLabel m) (h : α.1.val = i.val) :
    (T.geometry.room sign i).domain ⊆ symbolEvalDomain T i sign α := by
  by_cases hroot : α = ⟨i.castSucc, (0 : Space i.val)⟩
  · rw [hroot, symbolEvalDomain_root]
    try exact fun _ hz => hz
  · rw [symbolEvalDomain_band T i sign α hroot h]
    exact Set.subset_univ _

/-- Transport of a lifted evaluation along an equality of the raw function. -/
private lemma liftedEvaluation_cast_fn_jet
    {g₁ g₂ : LiftedFunction Tag (n + k)} (h : g₁ = g₂)
    {Dd : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (Ev : LiftedEvaluation g₁ Dd input) : (h ▸ Ev).jet = Ev.jet := by
  subst h
  rfl

private lemma liftedEvaluation_cast_fn_lift
    {g₁ g₂ : LiftedFunction Tag (n + k)} (h : g₁ = g₂)
    {Dd : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (Ev : LiftedEvaluation g₁ Dd input) : (h ▸ Ev).lift = Ev.lift := by
  subst h
  rfl

/-- Transport of a lifted evaluation along an equality of its domain. -/
private lemma liftedEvaluation_cast_dom_jet
    {g : LiftedFunction Tag (n + k)} {D₁ D₂ : Set ℂ} (h : D₁ = D₂)
    {input : ℂ → ComplexSpace (n + k)} (Ev : LiftedEvaluation g D₁ input) :
    (h ▸ Ev).jet = Ev.jet := by
  subst h
  rfl

private lemma liftedEvaluation_cast_dom_lift
    {g : LiftedFunction Tag (n + k)} {D₁ D₂ : Set ℂ} (h : D₁ = D₂)
    {input : ℂ → ComplexSpace (n + k)} (Ev : LiftedEvaluation g D₁ input) :
    (h ▸ Ev).lift = Ev.lift := by
  subst h
  rfl

private lemma complexIndependentJet_const_zero
    (word : List (ComplexDerivativeSlot (n + k))) (x : ComplexSpace (n + k)) :
    complexIndependentJet word (fun _ : ComplexSpace (n + k) => (0 : ℂ)) x = 0 := by
  cases word with
  | nil => rfl
  | cons s rest =>
      exact complexIndependentJet_const (s :: rest) 0 x (List.cons_ne_nil s rest)

/-- The root raw is the owning symbol, by the grafted atlas. -/
private def symbolRootEvaluation (BA : BandAtlas (symbolBandData C D i hi slot σ hsource))
    (E : PacketEvaluation C T) (sign : Bool) :
    LiftedEvaluation (BA.atlas.raw sign ⟨i.castSucc, (0 : Space i.val)⟩)
      (T.geometry.room sign i).domain T.input :=
  (BA.root_eq sign).symm ▸ owningDerivativeEvaluation E sign i slot

private lemma symbolRootEvaluation_jet (BA : BandAtlas (symbolBandData C D i hi slot σ hsource))
    (E : PacketEvaluation C T) (sign : Bool)
    (word : List (ComplexDerivativeSlot (n + k))) :
    (symbolRootEvaluation BA E sign).jet word =
      (owningDerivativeEvaluation E sign i slot).jet word := by
  rw [symbolRootEvaluation, liftedEvaluation_cast_fn_jet]
  try rfl

private lemma symbolRootEvaluation_lift (BA : BandAtlas (symbolBandData C D i hi slot σ hsource))
    (E : PacketEvaluation C T) (sign : Bool) :
    (symbolRootEvaluation BA E sign).lift = E.lift sign i := by
  rw [symbolRootEvaluation, liftedEvaluation_cast_fn_lift]
  rfl

/-- A tag for a label: the band's lift when the label is not terminal, and
the terminal determination at a terminal label. -/
private def symbolLabelLift (E : PacketEvaluation C T) (_i : Fin m) (sign : Bool)
    (α : PacketLabel m) : Tag :=
  if h : α.1.val < m then E.lift sign ⟨α.1.val, h⟩ else E.terminalLift sign

private lemma symbolLabelLift_castSucc (E : PacketEvaluation C T) (i : Fin m)
    (sign : Bool) (j : Fin m) (β : Space j.val) :
    symbolLabelLift E i sign ⟨j.castSucc, β⟩ = E.lift sign j := by
  unfold symbolLabelLift
  rw [dite_eq_left (show (⟨j.castSucc, β⟩ : PacketLabel m).1.val < m from j.isLt)]
  rfl

/-- The tag of a terminal label is the terminal determination. -/
private lemma symbolLabelLift_leaf (E : PacketEvaluation C T) (i : Fin m)
    (sign : Bool) (ν : Space m) :
    symbolLabelLift E i sign (PacketLabel.leaf m ν) = E.terminalLift sign := by
  unfold symbolLabelLift
  exact dite_eq_right (show ¬ (PacketLabel.leaf m ν).1.val < m from
    Nat.not_lt.mpr (Nat.le_refl m))

/-- Zero jets of a raw that is identically zero on a global representative. -/
private def symbolZeroEvaluation (g : LiftedFunction Tag (n + k)) (lift : Tag)
    (input : ℂ → ComplexSpace (n + k))
    (hrep : ∀ t : Tag, ∃ r : g.Representative, g.tag r = t ∧ g.domain r = Set.univ)
    (hval : ∀ r x, g.value r x = 0) : LiftedEvaluation g Set.univ input where
  lift := lift
  jet := fun _ _ => 0
  locally_represented := by
    intro z _
    obtain ⟨r, htag, hdom⟩ := hrep lift
    refine ⟨Set.univ, r, isOpen_univ, Set.mem_univ z, htag, ?_⟩
    intro w _
    refine ⟨?_, ?_⟩
    · rw [hdom]
      exact Set.mem_univ _
    · intro word
      rw [show g.value r = fun _ => (0 : ℂ) from funext fun x => hval r x]
      exact (complexIndependentJet_const_zero word (input w)).symm

/-- Vacuous evaluation on the empty set, with zero jets. -/
private def symbolEmptyEvaluation (g : LiftedFunction Tag (n + k)) (lift : Tag)
    (input : ℂ → ComplexSpace (n + k)) : LiftedEvaluation g ∅ input where
  lift := lift
  jet := fun _ _ => 0
  locally_represented := fun z hz => absurd hz (Set.notMem_empty z)

private def symbolEvalRaw (BA : BandAtlas (symbolBandData C D i hi slot σ hsource))
    (E : PacketEvaluation C T) (sign : Bool) (α : PacketLabel m) :
    LiftedEvaluation (BA.atlas.raw sign α) (symbolEvalDomain T i sign α) T.input :=
  if hroot : α = ⟨i.castSucc, (0 : Space i.val)⟩ then
    (show (T.geometry.room sign i).domain = symbolEvalDomain T i sign α from by
      rw [hroot]
      exact (symbolEvalDomain_root T i sign).symm) ▸
      ((congrArg (BA.atlas.raw sign) hroot.symm) ▸ symbolRootEvaluation BA E sign)
  else if hband : α.1.val = i.val then
    (symbolEvalDomain_band T i sign α hroot hband).symm ▸
      symbolZeroEvaluation (BA.atlas.raw sign α) (symbolLabelLift E i sign α) T.input
        (BA.other_raw sign α hroot (not_inChild_at_band hband)).1
        (BA.other_raw sign α hroot (not_inChild_at_band hband)).2
  else
    (symbolEvalDomain_other T i sign α hroot hband).symm ▸
      symbolEmptyEvaluation (BA.atlas.raw sign α) (symbolLabelLift E i sign α) T.input

private lemma symbolEvalRaw_root_jet (BA : BandAtlas (symbolBandData C D i hi slot σ hsource))
    (E : PacketEvaluation C T) (sign : Bool)
    (word : List (ComplexDerivativeSlot (n + k))) :
    (symbolEvalRaw BA E sign ⟨i.castSucc, (0 : Space i.val)⟩).jet word =
      (owningDerivativeEvaluation E sign i slot).jet word := by
  rw [symbolEvalRaw, dite_eq_left rfl, liftedEvaluation_cast_dom_jet]
  try rw [liftedEvaluation_cast_fn_jet]
  rw [symbolRootEvaluation_jet]
  try rfl

private lemma symbolEvalRaw_jet_zero (BA : BandAtlas (symbolBandData C D i hi slot σ hsource))
    (E : PacketEvaluation C T) (sign : Bool) (α : PacketLabel m)
    (hα : α ≠ ⟨i.castSucc, (0 : Space i.val)⟩)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (symbolEvalRaw BA E sign α).jet word z = 0 := by
  rw [symbolEvalRaw, dite_eq_right hα]
  by_cases hband : α.1.val = i.val
  · rw [dite_eq_left hband, liftedEvaluation_cast_dom_jet]
    rfl
  · rw [dite_eq_right hband, liftedEvaluation_cast_dom_jet]
    rfl

private lemma symbolEvalRaw_lift (BA : BandAtlas (symbolBandData C D i hi slot σ hsource))
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (β : Space j.val) :
    (symbolEvalRaw BA E sign ⟨j.castSucc, β⟩).lift = E.lift sign j := by
  rw [symbolEvalRaw]
  by_cases hroot : (⟨j.castSucc, β⟩ : PacketLabel m) = ⟨i.castSucc, (0 : Space i.val)⟩
  · have hj : j = i := Fin.castSucc_inj.mp (congrArg Sigma.fst hroot)
    rw [dite_eq_left hroot, liftedEvaluation_cast_dom_lift, liftedEvaluation_cast_fn_lift,
      symbolRootEvaluation_lift, hj]
  · rw [dite_eq_right hroot]
    by_cases hband : (⟨j.castSucc, β⟩ : PacketLabel m).1.val = i.val
    · rw [dite_eq_left hband, liftedEvaluation_cast_dom_lift]
      exact symbolLabelLift_castSucc E i sign j β
    · rw [dite_eq_right hband, liftedEvaluation_cast_dom_lift]
      exact symbolLabelLift_castSucc E i sign j β

/-- The terminal raws carry the terminal determination: a terminal label is not
the root (the band lies below `m`) and not on band `i`, so its raw is the empty
evaluation with the terminal tag. -/
private lemma symbolEvalRaw_leaf_lift (BA : BandAtlas (symbolBandData C D i hi slot σ hsource))
    (E : PacketEvaluation C T) (sign : Bool) (ν : Space m) :
    (symbolEvalRaw BA E sign (PacketLabel.leaf m ν)).lift = E.terminalLift sign := by
  rw [symbolEvalRaw]
  have hroot : ¬ PacketLabel.leaf m ν = ⟨i.castSucc, (0 : Space i.val)⟩ := by
    intro h
    have hm : m = i.val := congrArg (fun α : PacketLabel m => α.1.val) h
    omega
  rw [dite_eq_right hroot]
  have hband : ¬ (PacketLabel.leaf m ν).1.val = i.val := by
    intro h
    have hm : m = i.val := h
    omega
  rw [dite_eq_right hband, liftedEvaluation_cast_dom_lift]
  exact symbolLabelLift_leaf E i sign ν

private lemma symbolEval_requested {R : PacketRequest m n k b} (sign : Bool) (j : Fin m)
    (β : Space j.val) (hmem : (sign, ⟨j.castSucc, β⟩) ∈ (symbolDemand C i hi R).labels) :
    (T.geometry.room sign j).domain ⊆ symbolEvalDomain T i sign ⟨j.castSucc, β⟩ := by
  have hj : j = i := by
    dsimp only [symbolDemand] at hmem
    rcases Finset.mem_union.mp hmem with h | h
    · exact Fin.ext (Finset.mem_filter.mp h).2
    · rcases Finset.mem_insert.mp h with heq | hsing
      · exact Fin.castSucc_inj.mp (congrArg Sigma.fst (congrArg Prod.snd heq))
      · exact Fin.castSucc_inj.mp
          (congrArg Sigma.fst (congrArg Prod.snd (Finset.mem_singleton.mp hsing)))
  have hroom : (T.geometry.room sign j).domain = (T.geometry.room sign i).domain := by
    rw [hj]
  rw [hroom]
  exact symbolEvalDomain_contains_room T i sign ⟨j.castSucc, β⟩ (congrArg Fin.val hj)

private lemma symbolEval_domain_uses {R : PacketRequest m n k b} (u : PacketDomainUse m)
    (hu : u ∈ (symbolDemand C i hi R).domainUses) (hbg : u.backgroundNode = none)
    (hguard : u.owner.val = u.label.1.val ∨
      (u.owner.val + 1 = u.label.1.val ∧ u.region = .fringe) ∨ u.label.1.val = m) :
    T.ownerRegion u.sign u.owner u.region ⊆
      symbolEvalDomain T i u.sign u.label := by
  dsimp only [symbolDemand] at hu
  rw [List.mem_append] at hu
  rcases hu with hfilt | hback
  · have hlab : u.label.1.val = i.val :=
      of_decide_eq_true (List.mem_filter.mp hfilt).2
    rcases hguard with howner | hfringe | hm
    · have hown : u.owner = i := Fin.ext (howner.trans hlab)
      rw [hown]
      exact (T.ownerRegion_subset_domain u.sign i u.region).trans
        (symbolEvalDomain_contains_room T i u.sign u.label hlab)
    · obtain ⟨hnext, hregion⟩ := hfringe
      rw [hregion]
      have hlt : u.owner.val + 1 < m := by
        rw [hnext, hlab]
        exact i.isLt
      have hdomEq : (T.geometry.room u.sign ⟨u.owner.val + 1, hlt⟩).domain =
          (T.geometry.room u.sign i).domain :=
        congrArg (fun q : Fin m => (T.geometry.room u.sign q).domain)
          (Fin.ext (hnext.trans hlab))
      have hover : (T.geometry.room u.sign u.owner).fringe ⊆
          (T.geometry.room u.sign i).domain := by
        rw [← hdomEq]
        exact T.geometry.fringe_overlap u.sign u.owner hlt
      exact hover.trans (symbolEvalDomain_contains_room T i u.sign u.label hlab)
    · exact absurd (hlab.symm.trans hm) (ne_of_lt i.isLt)
  · exact absurd hbg (symbolBackgroundUses_node_some hback)

end SymbolEval

/- Proof sketch. Domains: `(T.geometry.room sign i).domain` at `⟨i, 0⟩`, `Set.univ` at
the other band-`i` labels `⟨i, β⟩` (`β ≠ 0`), `∅` at every other label. Raws: at
`⟨i, 0⟩` rewrite with `BA.root_eq` and use `owningDerivativeEvaluation E sign i slot`;
at `⟨i, β⟩`, `β ≠ 0`, `BA.other_raw` (not the root, and no `InChild i 0 a` holds at
band `i`) gives a representative with every tag and domain `univ` and value `0`,
so the constant jet evaluation with lift `E.lift sign i` (jets `0`); on `∅` the
`LiftedEvaluation` with lift `E.lift sign j` at castSucc labels, the terminal
determination at terminal labels, and jet `0` (vacuous `locally_represented`).
The root jets are transported along `BA.root_eq` unchanged.
`lift`: by construction (`owningDerivativeEvaluation` has lift `E.lift sign i`).
`terminal_lift`: a terminal label is off the band, so its raw is the empty
evaluation, whose tag is the terminal determination.
`requested`: the demand's labels are at band `i` (`symbolDemand`, filters).
`domain_uses`: the demand's uses with `backgroundNode = none` are uses of `R` at a
band-`i` label; with the guard, the owner is `i` (any region is in the band-`i`
domain), or `i - 1` with the fringe (`fringe_overlap`), and `u.label.1.val = m` is
impossible at band `i < m`. -/
/-- Along every test of a request refining the demand, a grafted atlas of the
owning symbol is evaluated on the band demand: by the symbol's own evaluation at
the root, with zero jets at every other label. Source: 04-calculus.tex:93–109,356–390. -/
theorem symbolEvaluation_exists (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m)
    (hi : i.val + 1 < m) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ slot' : ComplexDerivativeSlot (n + k),
      SymbolTail C D q slot')
    (hsource : LaterSlotSources C D i hi slot σ)
    (BA : BandAtlas (symbolBandData C D i hi slot σ hsource)) (R : PacketRequest m n k b)
    (hR : PrefixTailRequest i 0 R)
    (W : PacketRequest m n k b) (hW : (symbolDemand C i hi R).Refines W)
    (T : PacketTest F n b W) (E : PacketEvaluation C T) :
    ∃ L : TailEvalOn (symbolDemand C i hi R) BA.atlas E,
      (∀ sign, L.domain sign ⟨i.castSucc, 0⟩ = (T.geometry.room sign i).domain) ∧
      (∀ sign word, (L.raw sign ⟨i.castSucc, 0⟩).jet word =
        (owningDerivativeEvaluation E sign i slot).jet word) ∧
      (∀ sign α, α ≠ ⟨i.castSucc, 0⟩ → ∀ word z, (L.raw sign α).jet word z = 0) ∧
      (∀ sign α, α ≠ ⟨i.castSucc, 0⟩ → α.1.val = i.val → L.domain sign α = Set.univ) ∧
      ∀ sign α, α ≠ ⟨i.castSucc, 0⟩ → α.1.val ≠ i.val → L.domain sign α = ∅ := by
  have orig := T.ownerRegion_onTail_subset
    (T.tailRoom_of_backstep (S := symbolDemand C i hi R) hW.2.2.2.2.2.2.2.2.2.2.1)
  refine ⟨{
    room := T.tailRoom_of_backstep hW.2.2.2.2.2.2.2.2.2.2.1
    coverageThreshold := ⟨[]⟩
    coverage_ready := Filter.Eventually.of_forall fun _ _ he => (List.not_mem_nil he).elim
    domain := symbolEvalDomain (T := T) (i := i)
    domain_open := fun sign α => by
      unfold symbolEvalDomain
      split_ifs
      · exact (T.geometry.room sign i).isOpen_domain
      · exact isOpen_univ
      · exact isOpen_empty
    raw := fun sign α => symbolEvalRaw (BA := BA) (E := E) sign α
    lift := fun sign j α => symbolEvalRaw_lift (BA := BA) (E := E) sign j α
    terminal_lift := fun sign ν => symbolEvalRaw_leaf_lift (BA := BA) (E := E) sign ν
    requested := fun sign j α hmem _ hz =>
      symbolEval_requested (T := T) (i := i) sign j α hmem (orig sign j .band hz.1).1
    domain_uses := fun u hu hbg hguard _ hz =>
      symbolEval_domain_uses (T := T) (i := i) u hu hbg hguard (orig u.sign u.owner u.region hz.1)
  }, ?_, ?_, ?_, fun sign α hroot hband => symbolEvalDomain_band T i sign α hroot hband,
    fun sign α hroot hband => symbolEvalDomain_other T i sign α hroot hband⟩
  · intro sign
    exact symbolEvalDomain_root (T := T) (i := i) sign
  · intro sign word
    exact symbolEvalRaw_root_jet (BA := BA) (E := E) sign word
  · intro sign α hα word z
    exact symbolEvalRaw_jet_zero (BA := BA) (E := E) sign α hα word z

end Hilbert16.OwningSymbols
