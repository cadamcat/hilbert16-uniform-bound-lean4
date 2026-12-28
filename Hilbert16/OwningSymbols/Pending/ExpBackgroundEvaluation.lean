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
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.ExpBackgroundDefs
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.TailWindow
/-!
# Evaluation of the background exponential on its band demand

Source: 04-calculus.tex:93–109,141–158.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m) (hp : p.val + 1 < m)
  (hp0 : 0 < p.val) (l : Fin m) (next : CoefTail C D (nextBand p hp) 0)
  (control : ExpBackgroundProductControl C D p hp l next)

open scoped Classical
open Classical

/-- Jets of a chosen representative equal the jets of any other representative at
the same lift and point. -/
private lemma repValue_jet_of_representative {d : ℕ} (g : LiftedFunction Tag d) {t : Tag}
    {x : ComplexSpace d} (r : RepresentativeAt g t x)
    (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (repValue g t x) x =
      complexIndependentJet word (g.value r.representative) x := by
  classical
  have hne : Nonempty (RepresentativeAt g t x) := ⟨r⟩
  have hfun : repValue g t x = g.value hne.some.representative := by
    funext y
    simp only [repValue, dite_eq_left hne]
  rw [hfun]
  exact representative_jet_eq g hne.some r word

/-- The band room, its collar and its fringe all lie in the room. -/
private lemma packetRegion_subset_domain {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (sign : Bool) (j : Fin m) (region : PacketRegion) :
    (match region with
      | .band => (T.geometry.room sign j).domain
      | .collar => (T.geometry.room sign j).collar
      | .fringe => (T.geometry.room sign j).fringe) ⊆ (T.geometry.room sign j).domain := by
  cases region with
  | band => intro z hz; exact hz
  | collar => intro z hz; exact hz.1
  | fringe => intro z hz; exact hz.1

/-- No label of band `p` lies under a band-`p` child. -/
private lemma not_inChild_at_band {α : PacketLabel m} (h : α.1.val = p.val) (a : ℝ) :
    ¬ InChild p (0 : Space p.val) a α := by
  intro ⟨hlt, _, _⟩
  simp only [h] at hlt
  exact lt_irrefl _ hlt

/-- Every background use of the symbol demand names a background node. -/
private lemma symbolBackgroundUses_node_some {R : PacketRequest m n k b}
    {u : PacketDomainUse m} (hu : u ∈ symbolBackgroundUses C p hp R) :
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
the rest of band `p`, and empty elsewhere. -/
private def expEvalDomain {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (sign : Bool) (α : PacketLabel m) : Set ℂ :=
  if α = ⟨p.castSucc, (0 : Space p.val)⟩ then (T.geometry.room sign p).domain
  else if α.1.val = p.val then Set.univ else ∅

private lemma expEvalDomain_root {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (sign : Bool) :
    expEvalDomain p T sign ⟨p.castSucc, (0 : Space p.val)⟩ =
      (T.geometry.room sign p).domain := by
  unfold expEvalDomain
  rw [ite_eq_left rfl]

private lemma expEvalDomain_band {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (sign : Bool) (α : PacketLabel m) (hroot : α ≠ ⟨p.castSucc, (0 : Space p.val)⟩)
    (hband : α.1.val = p.val) :
    expEvalDomain p T sign α = Set.univ := by
  unfold expEvalDomain
  rw [ite_eq_right hroot, ite_eq_left hband]

private lemma expEvalDomain_other {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (sign : Bool) (α : PacketLabel m) (hroot : α ≠ ⟨p.castSucc, (0 : Space p.val)⟩)
    (hband : α.1.val ≠ p.val) :
    expEvalDomain p T sign α = ∅ := by
  unfold expEvalDomain
  rw [ite_eq_right hroot, ite_eq_right hband]

private lemma expEvalDomain_contains_room {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (sign : Bool) (α : PacketLabel m) (h : α.1.val = p.val) :
    (T.geometry.room sign p).domain ⊆ expEvalDomain p T sign α := by
  by_cases hroot : α = ⟨p.castSucc, (0 : Space p.val)⟩
  · rw [hroot, expEvalDomain_root]
    try exact fun _ hz => hz
  · rw [expEvalDomain_band p T sign α hroot h]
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

/-- The root raw is the exponential of the band background. Its jets are the jets of
the chosen representative of `liftedExp` at the band lift: `liftedExp` keeps the
representatives, tags and domains of the background, and the background evaluation
covers the room at `E.lift sign p`. -/
private def expBackgroundRootEval {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (E : PacketEvaluation C T) (sign : Bool) :
    LiftedEvaluation (liftedExp (C.background sign p l))
      (T.geometry.room sign p).domain T.input where
  lift := E.lift sign p
  jet := fun word z =>
    complexIndependentJet word
      (repValue (liftedExp (C.background sign p l)) (E.lift sign p) (T.input z))
      (T.input z)
  locally_represented := by
    classical
    intro z hz
    obtain ⟨Wset, r, hW, hzW, htag, hloc⟩ :=
      (E.background sign p l).locally_represented z hz
    have htag' : (liftedExp (C.background sign p l)).tag r = E.lift sign p :=
      htag.trans (E.background_lift sign p l)
    refine ⟨Wset, r, hW, hzW, htag', ?_⟩
    intro w hw
    have hx : T.input w ∈ (liftedExp (C.background sign p l)).domain r := (hloc w hw).1
    refine ⟨hx, ?_⟩
    intro word
    exact repValue_jet_of_representative (liftedExp (C.background sign p l))
      ⟨r, hx, htag'⟩ word

private def expRootEvaluation {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (BA : BandAtlas (expBackgroundBandData C D p hp hp0 l next control))
    (E : PacketEvaluation C T) (sign : Bool) :
    LiftedEvaluation (BA.atlas.raw sign ⟨p.castSucc, (0 : Space p.val)⟩)
      (T.geometry.room sign p).domain T.input :=
  (BA.root_eq sign).symm ▸ expBackgroundRootEval C p l E sign

private lemma expRootEvaluation_jet {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (BA : BandAtlas (expBackgroundBandData C D p hp hp0 l next control))
    (E : PacketEvaluation C T) (sign : Bool)
    (word : List (ComplexDerivativeSlot (n + k))) :
    (expRootEvaluation C D p hp hp0 l next control BA E sign).jet word =
      fun z => complexIndependentJet word
        (repValue (liftedExp (C.background sign p l)) (E.lift sign p) (T.input z))
        (T.input z) := by
  rw [expRootEvaluation, liftedEvaluation_cast_fn_jet]
  rfl

private lemma expRootEvaluation_lift {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (BA : BandAtlas (expBackgroundBandData C D p hp hp0 l next control))
    (E : PacketEvaluation C T) (sign : Bool) :
    (expRootEvaluation C D p hp hp0 l next control BA E sign).lift = E.lift sign p := by
  rw [expRootEvaluation, liftedEvaluation_cast_fn_lift]
  rfl

/-- A tag for a label: the owning band's lift below the terminal level, and the
retained terminal determination at a leaf. -/
private def expLabelLift {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (E : PacketEvaluation C T) (sign : Bool) (α : PacketLabel m) : Tag :=
  if h : α.1.val < m then E.lift sign ⟨α.1.val, h⟩ else
    (fun _ : Fin m => E.terminalLift sign) p

private lemma expLabelLift_castSucc {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (β : Space j.val) :
    expLabelLift C p E sign ⟨j.castSucc, β⟩ = E.lift sign j := by
  unfold expLabelLift
  rw [dite_eq_left (show (⟨j.castSucc, β⟩ : PacketLabel m).1.val < m from j.isLt)]
  rfl

/-- Zero jets of a raw that is identically zero on a global representative. -/
private def expZeroEvaluation (g : LiftedFunction Tag (n + k)) (lift : Tag)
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
private def expEmptyEvaluation (g : LiftedFunction Tag (n + k)) (lift : Tag)
    (input : ℂ → ComplexSpace (n + k)) : LiftedEvaluation g ∅ input where
  lift := lift
  jet := fun _ _ => 0
  locally_represented := fun z hz => absurd hz (Set.notMem_empty z)

private def expEvalRaw {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (BA : BandAtlas (expBackgroundBandData C D p hp hp0 l next control))
    (E : PacketEvaluation C T) (sign : Bool) (α : PacketLabel m) :
    LiftedEvaluation (BA.atlas.raw sign α) (expEvalDomain p T sign α) T.input :=
  if hroot : α = ⟨p.castSucc, (0 : Space p.val)⟩ then
    (show (T.geometry.room sign p).domain = expEvalDomain p T sign α from by
      rw [hroot]
      exact (expEvalDomain_root p T sign).symm) ▸
      ((congrArg (BA.atlas.raw sign) hroot.symm) ▸ expRootEvaluation C D p hp hp0 l next control BA E sign)
  else if hband : α.1.val = p.val then
    (expEvalDomain_band p T sign α hroot hband).symm ▸
      expZeroEvaluation (BA.atlas.raw sign α) (expLabelLift C p E sign α) T.input
        (BA.other_raw sign α hroot (not_inChild_at_band p hband)).1
        (BA.other_raw sign α hroot (not_inChild_at_band p hband)).2
  else
    (expEvalDomain_other p T sign α hroot hband).symm ▸
      expEmptyEvaluation (BA.atlas.raw sign α) (expLabelLift C p E sign α) T.input

private lemma expEvalRaw_root_jet {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (BA : BandAtlas (expBackgroundBandData C D p hp hp0 l next control))
    (E : PacketEvaluation C T) (sign : Bool)
    (word : List (ComplexDerivativeSlot (n + k))) :
    (expEvalRaw C D p hp hp0 l next control BA E sign ⟨p.castSucc, (0 : Space p.val)⟩).jet word =
      fun z => complexIndependentJet word
        (repValue (liftedExp (C.background sign p l)) (E.lift sign p) (T.input z))
        (T.input z) := by
  rw [expEvalRaw, dite_eq_left rfl, liftedEvaluation_cast_dom_jet]
  try rw [liftedEvaluation_cast_fn_jet]
  rw [expRootEvaluation_jet]
  try rfl

private lemma expEvalRaw_jet_zero {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (BA : BandAtlas (expBackgroundBandData C D p hp hp0 l next control))
    (E : PacketEvaluation C T) (sign : Bool) (α : PacketLabel m)
    (hα : α ≠ ⟨p.castSucc, (0 : Space p.val)⟩)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (expEvalRaw C D p hp hp0 l next control BA E sign α).jet word z = 0 := by
  rw [expEvalRaw, dite_eq_right hα]
  by_cases hband : α.1.val = p.val
  · rw [dite_eq_left hband, liftedEvaluation_cast_dom_jet]
    rfl
  · rw [dite_eq_right hband, liftedEvaluation_cast_dom_jet]
    rfl

private lemma expEvalRaw_lift {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (BA : BandAtlas (expBackgroundBandData C D p hp hp0 l next control))
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (β : Space j.val) :
    (expEvalRaw C D p hp hp0 l next control BA E sign ⟨j.castSucc, β⟩).lift = E.lift sign j := by
  rw [expEvalRaw]
  by_cases hroot : (⟨j.castSucc, β⟩ : PacketLabel m) = ⟨p.castSucc, (0 : Space p.val)⟩
  · have hj : j = p := Fin.castSucc_inj.mp (congrArg Sigma.fst hroot)
    rw [dite_eq_left hroot, liftedEvaluation_cast_dom_lift, liftedEvaluation_cast_fn_lift,
      expRootEvaluation_lift, hj]
  · rw [dite_eq_right hroot]
    by_cases hband : (⟨j.castSucc, β⟩ : PacketLabel m).1.val = p.val
    · rw [dite_eq_left hband, liftedEvaluation_cast_dom_lift]
      exact expLabelLift_castSucc C p E sign j β
    · rw [dite_eq_right hband, liftedEvaluation_cast_dom_lift]
      exact expLabelLift_castSucc C p E sign j β

/-- A leaf sits at level `m`, so its tag is the terminal determination. -/
private lemma expLabelLift_leaf {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (E : PacketEvaluation C T) (sign : Bool) (ν : Space m) :
    expLabelLift C p E sign (PacketLabel.leaf m ν) = E.terminalLift sign := by
  unfold expLabelLift
  have hlt : ¬ (PacketLabel.leaf m ν).1.val < m := by
    rw [PacketLabel.leaf, Fin.val_last]
    exact lt_irrefl _
  rw [dite_eq_right hlt]

/-- The leaf raw is the empty evaluation at the terminal determination. Its level
is `m`, so it is neither the band root nor a band-`p` label. -/
private lemma expEvalRaw_terminal_lift {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (BA : BandAtlas (expBackgroundBandData C D p hp hp0 l next control))
    (E : PacketEvaluation C T) (sign : Bool) (ν : Space m) :
    (expEvalRaw C D p hp hp0 l next control BA E sign (PacketLabel.leaf m ν)).lift =
      E.terminalLift sign := by
  rw [expEvalRaw]
  have hroot : PacketLabel.leaf m ν ≠ ⟨p.castSucc, (0 : Space p.val)⟩ := by
    intro h
    have hfst := congrArg Sigma.fst h
    rw [PacketLabel.leaf] at hfst
    have hval := congrArg Fin.val hfst
    rw [Fin.val_last, Fin.val_castSucc] at hval
    exact (ne_of_lt p.isLt) hval.symm
  rw [dite_eq_right hroot]
  have hband : (PacketLabel.leaf m ν).1.val ≠ p.val := by
    rw [PacketLabel.leaf, Fin.val_last]
    exact (ne_of_lt p.isLt).symm
  rw [dite_eq_right hband, liftedEvaluation_cast_dom_lift]
  exact expLabelLift_leaf C p E sign ν

private lemma expEval_requested {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {R : PacketRequest m n k b} (sign : Bool) (j : Fin m) (β : Space j.val)
    (hmem : (sign, ⟨j.castSucc, β⟩) ∈ (symbolDemand C p hp R).labels) :
    (T.geometry.room sign j).domain ⊆ expEvalDomain p T sign ⟨j.castSucc, β⟩ := by
  have hj : j = p := by
    dsimp only [symbolDemand] at hmem
    rcases Finset.mem_union.mp hmem with h | h
    · exact Fin.ext (Finset.mem_filter.mp h).2
    · rcases Finset.mem_insert.mp h with heq | hsing
      · exact Fin.castSucc_inj.mp (congrArg Sigma.fst (congrArg Prod.snd heq))
      · exact Fin.castSucc_inj.mp
          (congrArg Sigma.fst (congrArg Prod.snd (Finset.mem_singleton.mp hsing)))
  have hroom : (T.geometry.room sign j).domain = (T.geometry.room sign p).domain := by
    rw [hj]
  rw [hroom]
  exact expEvalDomain_contains_room p T sign ⟨j.castSucc, β⟩ (congrArg Fin.val hj)

private lemma expEval_domain_uses {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {R : PacketRequest m n k b} (u : PacketDomainUse m)
    (hu : u ∈ (symbolDemand C p hp R).domainUses) (hbg : u.backgroundNode = none)
    (hguard : u.owner.val = u.label.1.val ∨
      (u.owner.val + 1 = u.label.1.val ∧ u.region = .fringe) ∨ u.label.1.val = m) :
    T.ownerRegion u.sign u.owner u.region ⊆
      expEvalDomain p T u.sign u.label := by
  dsimp only [symbolDemand] at hu
  rw [List.mem_append] at hu
  rcases hu with hfilt | hback
  · have hlab : u.label.1.val = p.val :=
      of_decide_eq_true (List.mem_filter.mp hfilt).2
    rcases hguard with howner | hfringe | hm
    · have hown : u.owner = p := Fin.ext (howner.trans hlab)
      rw [hown]
      exact (T.ownerRegion_subset_domain u.sign p u.region).trans
        (expEvalDomain_contains_room p T u.sign u.label hlab)
    · obtain ⟨hnext, hregion⟩ := hfringe
      rw [hregion]
      have hlt : u.owner.val + 1 < m := by
        rw [hnext, hlab]
        exact p.isLt
      have hdomEq : (T.geometry.room u.sign ⟨u.owner.val + 1, hlt⟩).domain =
          (T.geometry.room u.sign p).domain :=
        congrArg (fun q : Fin m => (T.geometry.room u.sign q).domain)
          (Fin.ext (hnext.trans hlab))
      have hover : (T.geometry.room u.sign u.owner).fringe ⊆
          (T.geometry.room u.sign p).domain := by
        rw [← hdomEq]
        exact T.geometry.fringe_overlap u.sign u.owner hlt
      exact hover.trans (expEvalDomain_contains_room p T u.sign u.label hlab)
    · exact absurd (hlab.symm.trans hm) (ne_of_lt p.isLt)
  · exact absurd hbg (symbolBackgroundUses_node_some C p hp hback)

/- Proof sketch. As `symbolEvaluation_exists` (Pending/SymbolEvaluation.lean): at the root
labels the domain is the band room and the raw is the band background evaluation
(`E.background`-type local coverage of `C.background sign p l` at `E.lift sign p`) composed
with `Complex.exp` (jets of the composite on the chosen representative at that lift); at
every other label the domain is empty and the jets are zero (the requested band-`p` labels
other than the roots carry the zero raws `BA.other_raw`). -/
/-- The background exponential is evaluated on its band demand along every test of a
refining request. Source: 04-calculus.tex:93–109,141–158. -/
theorem expBackgroundEvaluation_exists
    (BA : BandAtlas (expBackgroundBandData C D p hp hp0 l next control)) (R : PacketRequest m n k b)
    (hR : PrefixTailRequest p 0 R)
    (W : PacketRequest m n k b) (hW : (symbolDemand C p hp R).Refines W)
    (T : PacketTest F n b W) (E : PacketEvaluation C T) :
    ∃ L : TailEvalOn (symbolDemand C p hp R) BA.atlas E,
      (∀ sign, L.domain sign ⟨p.castSucc, 0⟩ = (T.geometry.room sign p).domain) ∧
      (∀ sign word z, z ∈ (T.geometry.room sign p).domain →
        (L.raw sign ⟨p.castSucc, 0⟩).jet word z =
          complexIndependentJet word
            (repValue (liftedExp (C.background sign p l)) (E.lift sign p) (T.input z))
            (T.input z)) ∧
      (∀ sign α, α ≠ ⟨p.castSucc, 0⟩ → ∀ word z, (L.raw sign α).jet word z = 0) ∧
      (∀ sign α, α ≠ ⟨p.castSucc, 0⟩ → α.1.val = p.val → L.domain sign α = Set.univ) ∧
      ∀ sign α, α ≠ ⟨p.castSucc, 0⟩ → α.1.val ≠ p.val → L.domain sign α = ∅ := by
  have orig := T.ownerRegion_onTail_subset
    (T.tailRoom_of_backstep (S := symbolDemand C p hp R) hW.2.2.2.2.2.2.2.2.2.2.1)
  refine ⟨{
    room := T.tailRoom_of_backstep hW.2.2.2.2.2.2.2.2.2.2.1
    coverageThreshold := ⟨[]⟩
    coverage_ready := Filter.Eventually.of_forall fun _ _ he => (List.not_mem_nil he).elim
    domain := fun sign α => expEvalDomain p (T := T) sign α
    domain_open := fun sign α => by
      unfold expEvalDomain
      split_ifs
      · exact (T.geometry.room sign p).isOpen_domain
      · exact isOpen_univ
      · exact isOpen_empty
    raw := fun sign α => expEvalRaw C D p hp hp0 l next control (BA := BA) (E := E) sign α
    lift := fun sign j α =>
      expEvalRaw_lift C D p hp hp0 l next control (BA := BA) (E := E) sign j α
    terminal_lift := fun sign ν =>
      expEvalRaw_terminal_lift C D p hp hp0 l next control (BA := BA) (E := E) sign ν
    requested := fun sign j α hmem _ hz =>
      expEval_requested C p hp (T := T) sign j α hmem (orig sign j .band hz.1).1
    domain_uses := fun u hu hbg hguard _ hz =>
      expEval_domain_uses C p hp (T := T) u hu hbg hguard (orig _ _ _ hz.1)
  }, ?_, ?_, ?_, fun sign α hroot hband => expEvalDomain_band p T sign α hroot hband,
    fun sign α hroot hband => expEvalDomain_other p T sign α hroot hband⟩
  · intro sign
    exact expEvalDomain_root p (T := T) sign
  · intro sign word z _
    exact congrFun (expEvalRaw_root_jet C D p hp hp0 l next control (BA := BA) (E := E) sign word) z
  · intro sign α hα word z
    exact expEvalRaw_jet_zero C D p hp hp0 l next control (BA := BA) (E := E) sign α hα word z

end

end Hilbert16.OwningSymbols
