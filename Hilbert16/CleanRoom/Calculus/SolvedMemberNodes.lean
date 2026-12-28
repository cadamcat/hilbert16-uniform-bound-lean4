import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.FringeReads
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.NodePays
import Hilbert16.CleanRoom.Calculus.NodeServed
import Hilbert16.CleanRoom.Calculus.OldEstimates
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SheetService
import Hilbert16.CleanRoom.Calculus.SolvedBandPaid
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedMemberBands
import Hilbert16.CleanRoom.Calculus.SolvedMemberSteps
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.Retest.PrefixSupport
/-! # The nodes of all bands of one member, fixed before its items

The nodes of a member are those of each of its atlases (its own and those of its backgrounds), of each sign and of each band, with the
given isomorphism on the inner bands and the limit Jacobian on the last band. Before the items every old item fixes, at each node, a
budget of its transition and further old items, and every node fixes some old items of its own. Then for finitely many old items and
finitely many demands at them, the node of every band pays the demands on far enough sheets, when the old items of the member contain
these items with their further ones and the steps which the node reads are read.
Source: `03-separation.tex:91–147,1107–1115`; `04-calculus.tex:46–77,95–127,280–306,494–537,889–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

/-- The nodes of one member: an atlas, a sign and a band. -/
abbrev MemberNode (m : ℕ) := Option (Fin m) × Bool × Fin m

variable (P) in
/-- The isomorphism at the node of a band: the given one on the inner bands, the limit Jacobian on the last band. -/
def nodeJacobian (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) (j : Fin m) : ComplexSpace q ≃L[ℝ] ComplexSpace q :=
  if j.val + 1 < m then J else limitJacobian P

theorem nodeJacobian_inner {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {j : Fin m} (h : j.val + 1 < m) : nodeJacobian P J j = J :=
  if_pos h

theorem nodeJacobian_last {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {j : Fin m} (h : j.val + 1 = m) :
    nodeJacobian P J j = limitJacobian P :=
  if_neg (by omega)

/-- The budgets and extra items come from the formal nodes before
the sheet service or any testing family is chosen. -/
def memberNodeSource (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q)
    {c₀ gain : ℝ} {p : MemberNode m → ℝ} (c0 : 0 < c₀) (gain0 : 0 < gain) (lt : ∀ i, gain < p i) (p1 : ∀ i, p i ≤ 1)
    (least : ∀ (i : MemberNode m) r, ∀ a ∈ kids (contextSymbols S) (SheetService.memberAtlas C i.1) (SheetService.memberClean clean i.1)
      i.2.1 i.2.2 (.equation r) 0 (max 0 1 + 1), a = 0 ∨ p i ≤ a) :=
  exists_item_nodes (G := G) (contextSymbols S)
    (fun i : MemberNode m => SheetService.memberAtlas C i.1) (fun i => SheetService.memberClean clean i.1)
    (fun i => nodeJacobian P J i.2.2) (fun i => i.2.1) (fun i => i.2.2) c0 gain0 lt p1 least

/-- All additional raw items at a signed band of the member. A
transition reads every relevant atlas at its own band. The fixed
join demands use the union over all signed bands.
Source: `03-separation.tex:132–147`, `04-calculus.tex:1010–1075`. -/
def memberNodeExtras (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool)
    (extra : MemberNode m → OldItem m q → Finset (OldItem m q)) (extra₀ : MemberNode m → Finset (OldItem m q))
    (owner : Bool × Fin m) (T : Finset (OldItem m q)) : Finset (OldItem m q) := by
  classical
  exact Finset.univ.biUnion fun σ : Option (Fin m) =>
    let i : MemberNode m := (σ, owner)
    extra₀ i ∪ T.biUnion (extra i) ∪
    (equationKids S (contextSymbols S) (SheetService.memberAtlas C i.1) (SheetService.memberClean clean i.1) i.2.1 i.2.2).image
      fun y => OldItem.raw y.1 y.2

/-- The payments of the nodes at fixed budgets and old items. -/
def MemberNodePayment (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool)
    (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) (gain c₀ : ℝ)
    (β : MemberNode m → OldItem m q → ℝ) (extras : Bool × Fin m → Finset (OldItem m q) → Finset (OldItem m q)) : Prop :=
  ∀ (tD : Finset (OldItem m q)) (D : Finset (Demand m n k q)), (∀ d ∈ D, d.Within tD) →
        ∃ (Nn : ℕ) (δ α : MemberNode m → ℝ), (∀ i, 0 < δ i) ∧
          ∀ {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
            {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)} {c : PacketRequest m n k b} {ι : Type}
            {A : ControlledPacketTests F b c ι} {N : ℕ} (X : SheetService G V mark branch J ρ O A (N + 1)), Nn ≤ N →
          ∀ {t : Finset (OldItem m q)} {d : ℕ} {H : RateThreshold m} {K : ℝ} {next : X.Index → Bool → Fin m → Tag}
            {nexts : Set (X.Index → Bool → Fin m → Tag)} (i : MemberNode m), tD ∪ extras i.2 tD ⊆ t →
          (∀ nx, nx = next ∨ nx ∈ nexts → ∀ (Z : Finset (Source m q × FlagExponent m)) (β' : ℝ),
            (Z = ownerLabels i.2.2 ∧ β' = 1) ∨ (Z = equationLabels m q ∧ β' = 1) ∨ Z = transitionLabels ∅ ∨
              (∃ o ∈ tD, Z = transitionLabels {o} ∧ β' = β i o) →
            StepsRead (contextSymbols S) (SheetService.memberAtlas C i.1) (SheetService.memberClean clean i.1) X.serving.actual X.old nx
              i.2.1 i.2.2 Z β' d H K (Set.range X.trials.input)) →
          BandPaid (contextSymbols S) (SheetService.memberAtlas C i.1) (SheetService.memberClean clean i.1) X t d H next nexts
            (nodeJacobian P J i.2.2) i.2.1 i.2.2 D gain c₀ (δ i) (α i)

open Classical in
/-- The nodes of all bands of one member. Before the items, every old item fixes a budget at each node, and the old items fix further
old items. For finitely many old items and demands at them there are an order and constants such that on the sheets of that order the
node of every band pays the demands, when the old items of the member contain the items with their further ones and the steps which
the node reads are read: those of the owning symbols and of the equations at budget one, and those of the transitions of the items at
their budgets. Source: `03-separation.tex:91–147,1107–1115`; `04-calculus.tex:46–77,95–127,280–306,494–537,889–1004`. -/
theorem member_nodes_at (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q)
    {c₀ gain : ℝ} {p : MemberNode m → ℝ} (c0 : 0 < c₀) (gain0 : 0 < gain) (lt : ∀ i, gain < p i) (p1 : ∀ i, p i ≤ 1)
    (least : ∀ (i : MemberNode m) r, ∀ a ∈ kids (contextSymbols S) (SheetService.memberAtlas C i.1) (SheetService.memberClean clean i.1)
      i.2.1 i.2.2 (.equation r) 0 (max 0 1 + 1), a = 0 ∨ p i ≤ a)  :
    let plan := memberNodeSource (G := G) C clean J c0 gain0 lt p1 least
    MemberNodePayment (G := G) C clean J gain c₀ plan.choose
      (memberNodeExtras (S := S) C clean plan.choose_spec.choose plan.choose_spec.choose_spec.choose_spec.choose) := by
  classical
  intro plan
  let β := plan.choose
  let extra := plan.choose_spec.choose
  let β₀ := plan.choose_spec.choose_spec.choose
  let extra₀ := plan.choose_spec.choose_spec.choose_spec.choose
  have pay := plan.choose_spec.choose_spec.choose_spec.choose_spec.2.2
  let kidItems (i : MemberNode m) : Finset (OldItem m q) :=
    (equationKids S (contextSymbols S) (SheetService.memberAtlas C i.1) (SheetService.memberClean clean i.1) i.2.1 i.2.2).image
      fun y => OldItem.raw y.1 y.2
  intro tD D within
  choose Ni δ α δ0 α0 paid using fun i => pay tD i D within
  refine ⟨Finset.univ.sup Ni, δ, α, δ0, fun {V mark branch ρ O c ι A N} X le {t d H K next nexts} i sub reads => ?_⟩
  have hN : Ni i ≤ N := (Finset.le_sup (Finset.mem_univ i)).trans le
  have mem (o : OldItem m q) (h : o ∈ extra₀ i ∪ tD.biUnion (extra i) ∪ kidItems i) : o ∈ t :=
    sub (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ i.1, h⟩))
  refine bandPaid_of_items (δ0 i) (α0 i) (paid i N hN) (fun o ho => ?_) (fun y hy => ?_) (fun nx hnx Z β' hZ => reads nx hnx Z β' ?_)
  · rcases Finset.mem_union.mp ho with ho | ho
    · rcases Finset.mem_union.mp ho with ho | ho
      · exact sub (Finset.mem_union_left _ ho)
      · exact mem o (Finset.mem_union_left _ (Finset.mem_union_left _ ho))
    · exact mem o (Finset.mem_union_left _ (Finset.mem_union_right _ ho))
  · exact mem _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
  · rcases hZ with h | h | ⟨h, -⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

theorem exists_member_nodes (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q)
    {c₀ gain : ℝ} {p : MemberNode m → ℝ} (c0 : 0 < c₀) (gain0 : 0 < gain) (lt : ∀ i, gain < p i) (p1 : ∀ i, p i ≤ 1)
    (least : ∀ (i : MemberNode m) r, ∀ a ∈ kids (contextSymbols S) (SheetService.memberAtlas C i.1) (SheetService.memberClean clean i.1)
      i.2.1 i.2.2 (.equation r) 0 (max 0 1 + 1), a = 0 ∨ p i ≤ a)  :
    ∃ (β : MemberNode m → OldItem m q → ℝ) (extras : Bool × Fin m → Finset (OldItem m q) → Finset (OldItem m q)),
      MemberNodePayment (G := G) C clean J gain c₀ β extras :=
  ⟨_, _, member_nodes_at (G := G) C clean J c0 gain0 lt p1 least⟩

namespace SheetService

variable {v : ℕ} {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)} {c : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ} {C : PacketCore Tag F (n + q) (Fin.append b u)} {clean : Bool}
  {β : MemberNode m → OldItem m q → ℝ} {extras : Bool × Fin m → Finset (OldItem m q) → Finset (OldItem m q)} {gain c₀ : ℝ}
  {t : Finset (OldItem m q)} {d : ℕ} {H : RateThreshold m} {K : ℝ}
  {W : Fin v → PacketRequest m (n + q) k (Fin.append b u)} {x : Fin v} {equation : Fin q → Fin v}
  {symbolAsk : Fin m → Fin q → Bool → List (TransitionRequest m)}

/-- The node of one band of one atlas of a member is paid at an old answer when the old items of the member contain the items of its
demands with their further ones, and the old members ask the steps it reads: those of the owning symbols and of the equations at the
zero prefix at budget one, and those of the transitions of the items at the budgets of the node. -/
theorem member_bandPaid (X : SheetService G V mark branch J ρ O A (N + 1)) {tD : Finset (OldItem m q)} {D : Finset (Demand m n k q)}
    {δ α : MemberNode m → ℝ}
    (band : ∀ {next : X.Index → Bool → Fin m → Tag} {nexts : Set (X.Index → Bool → Fin m → Tag)} (i : MemberNode m),
      tD ∪ extras i.2 tD ⊆ t →
      (∀ nx, nx = next ∨ nx ∈ nexts → ∀ (Z : Finset (Source m q × FlagExponent m)) (β' : ℝ),
        (Z = ownerLabels i.2.2 ∧ β' = 1) ∨ (Z = equationLabels m q ∧ β' = 1) ∨ Z = transitionLabels ∅ ∨
          (∃ o ∈ tD, Z = transitionLabels {o} ∧ β' = β i o) →
        StepsRead (contextSymbols S) (memberAtlas C i.1) (memberClean clean i.1) X.serving.actual X.old nx i.2.1 i.2.2 Z β' d H K
          (Set.range X.trials.input)) →
      BandPaid (contextSymbols S) (memberAtlas C i.1) (memberClean clean i.1) X t d H next nexts (nodeJacobian P J i.2.2) i.2.1 i.2.2
        D gain c₀ (δ i) (α i))
    (steps : ∀ s sign (j : Fin m) (next' : X.Index → Bool → Fin m → Tag),
      (∀ i (h : j.val + 1 < m), next' i sign j = X.old i sign ⟨j.val + 1, h⟩) → ∀ (Z : Finset (Source m q × FlagExponent m)) (β' : ℝ),
        (∀ y ∈ Z, Source.At (j.val + 1) y.1 → y.2 ∈ readLabels (contextSymbols S) (memberAtlas C s) (memberClean clean s) sign y.1 j.val →
          OldStepAsked W x equation symbolAsk s y.1 ⟨sign, j, prefixOf j.castSucc y.2, β'⟩) →
        StepsRead (contextSymbols S) (memberAtlas C s) (memberClean clean s) X.serving.actual X.old next' sign j Z β' d H K
          (Set.range X.trials.input))
    (i : MemberNode m) (sub : tD ∪ extras i.2 tD ⊆ t)
    (owners : ∀ (l : Fin q) (im : Bool),
      OldStepAsked W x equation symbolAsk i.1 (.symbol i.2.2 l im) ⟨i.2.1, i.2.2, prefixOf i.2.2.castSucc 0, 1⟩)
    (eqs : ∀ r, OldStepAsked W x equation symbolAsk i.1 (.equation r) ⟨i.2.1, i.2.2, prefixOf i.2.2.castSucc 0, 1⟩)
    (items : ∀ o ∈ tD, ∀ (src : Source m q) (ν : FlagExponent m) (B : ℝ), o = .transition src ν B →
      Source.At (i.2.2.val + 1) src →
      ν ∈ readLabels (contextSymbols S) (memberAtlas C i.1) (memberClean clean i.1) i.2.1 src i.2.2.val →
      OldStepAsked W x equation symbolAsk i.1 src ⟨i.2.1, i.2.2, prefixOf i.2.2.castSucc ν, β i o⟩)
    {next : X.Index → Bool → Fin m → Tag} {nexts : Set (X.Index → Bool → Fin m → Tag)}
    (follows : ∀ nx, nx = next ∨ nx ∈ nexts → ∀ a (h : i.2.2.val + 1 < m), nx a i.2.1 i.2.2 = X.old a i.2.1 ⟨i.2.2.val + 1, h⟩) :
    BandPaid (contextSymbols S) (memberAtlas C i.1) (memberClean clean i.1) X t d H next nexts (nodeJacobian P J i.2.2) i.2.1 i.2.2 D
      gain c₀ (δ i) (α i) := by
  refine band i sub fun nx hnx Z β' hZ => ?_
  have read := X.reads_of_asked (steps i.1 i.2.1 i.2.2) follows owners eqs items (β₀ := β') nx hnx Z β'
  rcases hZ with h | h | h | h
  · exact read (Or.inl h)
  · exact read (Or.inr (Or.inl h))
  · exact read (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))
  · exact read (Or.inr (Or.inr (Or.inr h)))

/-- The nodes of all bands of all atlases of a member at an old answer, at the demands of its joins on the inner bands and at those of
each transition of its items on the band of the transition, in the form which the estimates of the member read. -/
theorem member_bands (X : SheetService G V mark branch J ρ O A (N + 1)) {keptJ : Finset (OldItem m q)}
    {kept : TransitionRequest m → Finset (OldItem m q)} {XJ : Finset (Demand m n k q)} {Xd : TransitionRequest m → Finset (Demand m n k q)}
    {δJ αJ : MemberNode m → ℝ} {δT αT : TransitionRequest m → MemberNode m → ℝ} {Wi : PacketRequest m n k b}
    (bandJ : ∀ {next : X.Index → Bool → Fin m → Tag} {nexts : Set (X.Index → Bool → Fin m → Tag)} (i : MemberNode m),
      keptJ ∪ extras i.2 keptJ ⊆ t →
      (∀ nx, nx = next ∨ nx ∈ nexts → ∀ (Z : Finset (Source m q × FlagExponent m)) (β' : ℝ),
        (Z = ownerLabels i.2.2 ∧ β' = 1) ∨ (Z = equationLabels m q ∧ β' = 1) ∨ Z = transitionLabels ∅ ∨
          (∃ o ∈ keptJ, Z = transitionLabels {o} ∧ β' = β i o) →
        StepsRead (contextSymbols S) (memberAtlas C i.1) (memberClean clean i.1) X.serving.actual X.old nx i.2.1 i.2.2 Z β' d H K
          (Set.range X.trials.input)) →
      BandPaid (contextSymbols S) (memberAtlas C i.1) (memberClean clean i.1) X t d H next nexts (nodeJacobian P J i.2.2) i.2.1 i.2.2
        XJ gain c₀ (δJ i) (αJ i))
    (bandT : ∀ tr ∈ Wi.transitions, ∀ {next : X.Index → Bool → Fin m → Tag} {nexts : Set (X.Index → Bool → Fin m → Tag)}
      (i : MemberNode m), kept tr ∪ extras i.2 (kept tr) ⊆ t →
      (∀ nx, nx = next ∨ nx ∈ nexts → ∀ (Z : Finset (Source m q × FlagExponent m)) (β' : ℝ),
        (Z = ownerLabels i.2.2 ∧ β' = 1) ∨ (Z = equationLabels m q ∧ β' = 1) ∨ Z = transitionLabels ∅ ∨
          (∃ o ∈ kept tr, Z = transitionLabels {o} ∧ β' = β i o) →
        StepsRead (contextSymbols S) (memberAtlas C i.1) (memberClean clean i.1) X.serving.actual X.old nx i.2.1 i.2.2 Z β' d H K
          (Set.range X.trials.input)) →
      BandPaid (contextSymbols S) (memberAtlas C i.1) (memberClean clean i.1) X t d H next nexts (nodeJacobian P J i.2.2) i.2.1 i.2.2
        (Xd tr) gain c₀ (δT tr i) (αT tr i))
    (steps : ∀ s sign (j : Fin m) (next' : X.Index → Bool → Fin m → Tag),
      (∀ i (h : j.val + 1 < m), next' i sign j = X.old i sign ⟨j.val + 1, h⟩) → ∀ (Z : Finset (Source m q × FlagExponent m)) (β' : ℝ),
        (∀ y ∈ Z, Source.At (j.val + 1) y.1 → y.2 ∈ readLabels (contextSymbols S) (memberAtlas C s) (memberClean clean s) sign y.1 j.val →
          OldStepAsked W x equation symbolAsk s y.1 ⟨sign, j, prefixOf j.castSucc y.2, β'⟩) →
        StepsRead (contextSymbols S) (memberAtlas C s) (memberClean clean s) X.serving.actual X.old next' sign j Z β' d H K
          (Set.range X.trials.input))
    (subJ : ∀ owner, keptJ ∪ extras owner keptJ ⊆ t)
    (subT : ∀ tr ∈ Wi.transitions, kept tr ∪ extras (tr.sign, tr.band) (kept tr) ⊆ t)
    (owners : ∀ s sign (j : Fin m) (l : Fin q) (im : Bool),
      OldStepAsked W x equation symbolAsk s (.symbol j l im) ⟨sign, j, prefixOf j.castSucc 0, 1⟩)
    (eqs : ∀ s sign (j : Fin m) r, OldStepAsked W x equation symbolAsk s (.equation r) ⟨sign, j, prefixOf j.castSucc 0, 1⟩)
    (itemsJ : ∀ i : MemberNode m, ∀ o ∈ keptJ, ∀ (src : Source m q) (ν : FlagExponent m) (B : ℝ), o = .transition src ν B →
      Source.At (i.2.2.val + 1) src →
      ν ∈ readLabels (contextSymbols S) (memberAtlas C i.1) (memberClean clean i.1) i.2.1 src i.2.2.val →
      OldStepAsked W x equation symbolAsk i.1 src ⟨i.2.1, i.2.2, prefixOf i.2.2.castSucc ν, β i o⟩)
    (itemsT : ∀ tr ∈ Wi.transitions, ∀ s, ∀ o ∈ kept tr, ∀ (src : Source m q) (ν : FlagExponent m) (B : ℝ), o = .transition src ν B →
      Source.At (tr.band.val + 1) src →
      ν ∈ readLabels (contextSymbols S) (memberAtlas C s) (memberClean clean s) tr.sign src tr.band.val →
      OldStepAsked W x equation symbolAsk s src ⟨tr.sign, tr.band, prefixOf tr.band.castSucc ν, β (s, tr.sign, tr.band) o⟩)
    {κ : ℝ} (weightJ : ∀ i, 24 * (κ + 1) / δJ i ≤ c.minimumSideWeight)
    (weightT : ∀ tr ∈ Wi.transitions, ∀ i, 24 * (κ + 1) / δT tr i ≤ c.minimumSideWeight)
    {next : X.Index → Bool → Fin m → Tag} (follows : ∀ a sign (j : Fin m) (h : j.val + 1 < m), next a sign j = X.old a sign ⟨j.val + 1, h⟩) :
    (∀ sign (j : Fin m), j.val + 1 < m → ∀ s, ∃ δ α, 24 * (κ + 1) / δ ≤ c.minimumSideWeight ∧
      BandPaid (contextSymbols S) (memberAtlas C s) (memberClean clean s) X t d H next {next} J sign j XJ gain c₀ δ α) ∧
    (∀ tr ∈ Wi.transitions, (tr.band.val + 1 < m → ∀ s, ∃ δ α, 24 * (κ + 1) / δ ≤ c.minimumSideWeight ∧
        BandPaid (contextSymbols S) (memberAtlas C s) (memberClean clean s) X t d H next {next} J tr.sign tr.band (Xd tr) gain c₀ δ α) ∧
      (tr.band.val + 1 = m → ∀ s, ∃ δ α, BandPaid (contextSymbols S) (memberAtlas C s) (memberClean clean s) X t d H next
        (range fun T : G.Lift => fun _ _ _ => G.erase T) (limitJacobian P) tr.sign tr.band (Xd tr) gain c₀ δ α)) := by
  have single (sign : Bool) (j : Fin m) : ∀ nx, nx = next ∨ nx ∈ ({next} : Set (X.Index → Bool → Fin m → Tag)) →
      ∀ a (h : j.val + 1 < m), nx a sign j = X.old a sign ⟨j.val + 1, h⟩ := by
    rintro nx (rfl | hnx) a h
    · exact follows a sign j h
    · rw [Set.mem_singleton_iff.mp hnx]
      exact follows a sign j h
  refine ⟨fun sign j h s => ⟨δJ (s, sign, j), αJ (s, sign, j), weightJ _, ?_⟩, fun tr htr =>
    ⟨fun h s => ⟨δT tr (s, tr.sign, tr.band), αT tr (s, tr.sign, tr.band), weightT tr htr _, ?_⟩,
      fun h s => ⟨δT tr (s, tr.sign, tr.band), αT tr (s, tr.sign, tr.band), ?_⟩⟩⟩
  · have hb := X.member_bandPaid bandJ steps (s, sign, j) (subJ (sign, j)) (owners s sign j) (eqs s sign j) (itemsJ (s, sign, j)) (single sign j)
    rwa [nodeJacobian_inner h] at hb
  · have hb := X.member_bandPaid (bandT tr htr) steps (s, tr.sign, tr.band) (subT tr htr) (owners s tr.sign tr.band)
      (eqs s tr.sign tr.band) (itemsT tr htr s) (single tr.sign tr.band)
    rwa [nodeJacobian_inner h] at hb
  · have hb := X.member_bandPaid (bandT tr htr) steps (s, tr.sign, tr.band) (subT tr htr) (owners s tr.sign tr.band)
      (eqs s tr.sign tr.band) (itemsT tr htr s) (next := next) (nexts := range fun T : G.Lift => fun _ _ _ => G.erase T)
      fun nx _ a h' => absurd (show tr.band.val + 1 < m from h') (by omega)
    rwa [nodeJacobian_last h] at hb

end SheetService

#print axioms exists_member_nodes
#print axioms SheetService.member_bands

end Hilbert16.CleanRoom.Series
