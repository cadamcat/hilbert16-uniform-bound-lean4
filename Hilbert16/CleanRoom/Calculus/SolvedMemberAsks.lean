import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedMemberItems
import Hilbert16.CleanRoom.Calculus.SolvedMemberNodes
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
import Hilbert16.CleanRoom.Calculus.SolvedMemberSteps
import Hilbert16.CleanRoom.Calculus.SolvedOldDemand
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.Retest.PrefixSupport
/-! # Where the old members ask the steps which the nodes of one member read

The old items of a new member ask, at the old member of the same index, the transitions of the main source of their transition items
at the budgets of the nodes of every atlas, with the uses of the bands of the backgrounds; at the equation members those of the
equations and the transitions of the equations at the zero prefix at budget one; and the transitions of the owning symbols are listed
for the tail requests of the context member, with those at the zero prefix at budget one. An old answer whose members contain the
request of kept items then asks every step which the nodes of the member read.
Source: `03-separation.tex:91–147,1107–1115`; `04-calculus.tex:46–77,95–127,280–306,494–537,1009–1093`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

/-- The budgets of the nodes of a member by atlas, sign and band. -/
def nodeBudgets (β : MemberNode m → OldItem m q → ℝ) : Option (Fin m) → Bool → Fin m → OldItem m q → ℝ :=
  fun σ sign j o => β (σ, sign, j) o

/-- The bands of a list from one band on. -/
def bandsFrom (j : Fin m) (bands : List (Bool × Fin m)) : List (Bool × Fin m) := bands.filter fun y => j ≤ y.2

theorem mem_bandsFrom {j : Fin m} {bands : List (Bool × Fin m)} {y : Bool × Fin m} (h : y ∈ bands) (le : j ≤ y.2) :
    y ∈ bandsFrom j bands :=
  List.mem_filter.mpr ⟨h, decide_eq_true le⟩

theorem le_of_mem_bandsFrom {j : Fin m} {bands : List (Bool × Fin m)} {y : Bool × Fin m} (h : y ∈ bandsFrom j bands) : j ≤ y.2 :=
  of_decide_eq_true (List.mem_filter.mp h).2

open Classical in
/-- The old items whose exponents begin at a band. -/
def firstItems (j : Fin m) (T : Finset (OldItem m q)) : Finset (OldItem m q) :=
  T.filter fun o => match o with
    | .raw _ ν => ν ∈ firstExponents j
    | .transition _ ν _ => ν ∈ firstExponents j

theorem transition_mem_firstItems {j : Fin m} {T : Finset (OldItem m q)} {src : Source m q} {ν : FlagExponent m} {B : ℝ}
    (h : OldItem.transition src ν B ∈ T) (first : ν ∈ firstExponents j) : OldItem.transition src ν B ∈ firstItems j T := by
  classical
  exact Finset.mem_filter.mpr ⟨h, first⟩

/-- The transitions of an owning symbol which the transition items of one part ask at its bands from the band of the symbol on and at
exponents which begin there, with those at the zero prefix at budget one. A node reads a symbol only from its band on and at exponents
which begin at that band, so these are the transitions which the nodes read of the symbol. -/
def symbolTransitions (β : Option (Fin m) → Bool → Fin m → OldItem m q → ℝ) (T : Finset (OldItem m q)) (j : Fin m) (i : Fin q)
    (im : Bool) (bands : List (Bool × Fin m)) : List (TransitionRequest m) :=
  sourceTransitions β (firstItems j T) (.symbol j i im) (bandsFrom j bands) ++ unitTransitions (bandsFrom j bands)

/-- The transitions of a symbol which one part asks lie at bands from the band of the symbol on, with zero prefixes before it: they
are transitions of tail requests of the symbol. -/
theorem symbolTransitions_tail {β : Option (Fin m) → Bool → Fin m → OldItem m q → ℝ} {T : Finset (OldItem m q)} {j : Fin m}
    {i : Fin q} {im : Bool} {bands : List (Bool × Fin m)} {τ : TransitionRequest m} (h : τ ∈ symbolTransitions β T j i im bands) :
    j ≤ τ.band ∧ ∀ l : Fin τ.band.val, l.val < j.val → τ.prefixValues l = 0 := by
  classical
  rcases List.mem_append.mp h with h | h
  · obtain ⟨o, ho, hτ⟩ := List.mem_flatMap.mp h
    cases o with
    | raw s ν => exact (List.not_mem_nil hτ).elim
    | transition s ν B =>
      simp only at hτ
      split_ifs at hτ with hs
      · obtain ⟨y, hy, hτ⟩ := List.mem_flatMap.mp hτ
        obtain ⟨σ, -, rfl⟩ := List.mem_map.mp hτ
        have first : ν ∈ firstExponents j := (Finset.mem_filter.mp (Finset.mem_toList.mp ho)).2
        have cut0 : cut j.val ν = 0 := (show cut j.val ν = 0 ∧ 0 ≤ exponentCoordinates m ν j from first).1
        refine ⟨le_of_mem_bandsFrom hy, fun l hl => ?_⟩
        show exponentCoordinates m ν _ = 0
        have hc := cut_coordinates j.val ν ⟨l.val, by have := l.isLt; have := y.2.isLt; omega⟩
        rw [cut0, coordinates_zero, if_pos hl] at hc
        exact hc.symm
      · exact (List.not_mem_nil hτ).elim
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact ⟨le_of_mem_bandsFrom hy, fun l _ => rfl⟩

/-- The transitions of the owning symbols which the nodes of a member read: those of the symbol items among its old items at the
budgets of the nodes, at all bands from the band of the symbol on for the items of the member itself and at the band of a transition
for those of the transition, and those at the zero prefix at budget one. -/
def memberSymbolAsk (β : MemberNode m → OldItem m q → ℝ) (O : OldItemsOf m q) {n₁ : ℕ} {b₁ : Space n₁}
    (Wi : PacketRequest m n₁ k b₁) (j : Fin m) (i : Fin q) (im : Bool) : List (TransitionRequest m) :=
  symbolTransitions (nodeBudgets β) O.base j i im (allBands m) ++
    Wi.transitions.flatMap (fun tr => symbolTransitions (nodeBudgets β) (O.transition tr) j i im [(tr.sign, tr.band)])

/-- Items among the demands of a request are among those of a request which contains its demands. -/
theorem ItemSet.In.of_demands {n₀ : ℕ} {b₀ : Space n₀} {I : ItemSet m} {Q Q' : PacketRequest m n₀ k b₀} (h : I.In Q)
    (d : DemandsIn Q Q') : I.In Q' :=
  ⟨h.labels.trans d.labels, fun y hy => d.uses y (h.uses y hy), fun t ht => d.transitions t (h.transitions t ht),
    fun ρ hρ => d.named _ (h.radii ρ hρ)⟩

theorem unit_mem_unitTransitions {bands : List (Bool × Fin m)} {sign : Bool} {j : Fin m} (h : (sign, j) ∈ bands) :
    (⟨sign, j, prefixOf j.castSucc 0, 1⟩ : TransitionRequest m) ∈ unitTransitions bands := by
  refine List.mem_map.mpr ⟨(sign, j), h, ?_⟩
  rw [prefixOf_zero]

section Asks

variable (symbols : OwningDerivativeSymbols S.context) (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool) (e : Fin v)
  (equation : Fin q → Fin v) (ctx : Fin v) (symbolSet : Finset (OldItem m q) → List (Bool × Fin m) → ItemSet m)
  (β : MemberNode m → OldItem m q → ℝ)

variable {symbols C clean e equation ctx symbolSet β} in
/-- The transition items of one old item set ask, at the old members, the steps which the node of a listed band of every atlas reads
for them. -/
theorem asked_of_set {W : Fin v → PacketRequest m (n + q) k (Fin.append b u)} {T : Finset (OldItem m q)} {bands : List (Bool × Fin m)}
    (inI : ∀ x, (oldItemSet symbols C clean e equation ctx symbolSet (nodeBudgets β) T bands x).In (W x))
    {symbolAsk : Fin m → Fin q → Bool → List (TransitionRequest m)}
    (sym : ∀ j i im, ∀ τ ∈ symbolTransitions (nodeBudgets β) T j i im bands, τ ∈ symbolAsk j i im)
    (σ : Option (Fin m)) {y : Bool × Fin m} (hy : y ∈ bands) {o : OldItem m q} (ho : o ∈ T) {src : Source m q} {ν : FlagExponent m}
    {B : ℝ} (hsrc : o = .transition src ν B) (first : ∀ j i im, src = .symbol j i im → j ≤ y.2 ∧ ν ∈ firstExponents j) :
    OldStepAsked W e equation symbolAsk σ src ⟨y.1, y.2, prefixOf y.2.castSucc ν, β (σ, y.1, y.2) o⟩ := by
  subst hsrc
  cases src with
  | main =>
    have mem := mem_sourceTransitions (β := nodeBudgets β) ho hy σ
    have ht := (inI e).transitions _ (transitions_main_of_eq symbols C clean e equation ctx symbolSet (nodeBudgets β) rfl _ mem)
    cases σ with
    | none => exact ht
    | some l =>
      exact ⟨ht, fun _ => (inI e).uses _ (uses_background_of_eq symbols C clean e equation ctx symbolSet (nodeBudgets β) rfl _
        (mem_backgroundUses_transition ho hy))⟩
  | equation r =>
    have mem := mem_sourceTransitions (β := nodeBudgets β) ho hy σ
    have ht := (inI (equation r)).transitions _ (transitions_equation_of_eq symbols C clean e equation ctx symbolSet (nodeBudgets β) rfl _
      (List.mem_append_left _ mem))
    cases σ <;> exact ht
  | symbol j i im =>
    obtain ⟨le, fe⟩ := first j i im rfl
    have mem := mem_sourceTransitions (β := nodeBudgets β) (transition_mem_firstItems ho fe) (mem_bandsFrom hy le) σ
    have ht := sym j i im _ (List.mem_append_left _ mem)
    cases σ <;> exact ht

variable (O : OldItemsOf m q) (free : ∀ T, (symbolSet T []).transitions = [])
  (band : ∀ T (t : TransitionRequest m), ∀ t' ∈ (symbolSet T [(t.sign, t.band)]).transitions, t'.band = t.band)
  (Wi : PacketRequest m n k b) (d : ℕ) (room : OrdinaryRoom (n + q) (Fin.append b u))

variable {symbols C clean e equation ctx symbolSet β O free band Wi d room}

/-- An old answer whose members contain the request of kept items of a member asks the steps which the nodes of the member read: those of
the owning symbols and of the equations at the zero prefix at budget one, those of the transition items of the member itself at every
band, and those of the transition items of each transition of its items at the band of the transition. -/
theorem member_asks {W : Fin v → PacketRequest m (n + q) k (Fin.append b u)}
    (inW : ∀ x, DemandsIn (MemberKept.request (MemberKept.ofOld symbols C clean e equation ctx symbolSet (nodeBudgets β) O free band)
      Wi d room x) (W x)) :
    (∀ s sign (j : Fin m) (l : Fin q) (im : Bool),
      OldStepAsked W e equation (memberSymbolAsk β O Wi) s (.symbol j l im) ⟨sign, j, prefixOf j.castSucc 0, 1⟩) ∧
    (∀ s sign (j : Fin m) r,
      OldStepAsked W e equation (memberSymbolAsk β O Wi) s (.equation r) ⟨sign, j, prefixOf j.castSucc 0, 1⟩) ∧
    (∀ i : MemberNode m, ∀ o ∈ O.base, ∀ (src : Source m q) (ν : FlagExponent m) (B : ℝ), o = .transition src ν B →
      Source.At (i.2.2.val + 1) src →
      ν ∈ readLabels symbols (SheetService.memberAtlas C i.1) (SheetService.memberClean clean i.1) i.2.1 src i.2.2.val →
      OldStepAsked W e equation (memberSymbolAsk β O Wi) i.1 src ⟨i.2.1, i.2.2, prefixOf i.2.2.castSucc ν, β i o⟩) ∧
    (∀ tr ∈ Wi.transitions, ∀ s, ∀ o ∈ O.transition tr, ∀ (src : Source m q) (ν : FlagExponent m) (B : ℝ), o = .transition src ν B →
      Source.At (tr.band.val + 1) src →
      ν ∈ readLabels symbols (SheetService.memberAtlas C s) (SheetService.memberClean clean s) tr.sign src tr.band.val →
      OldStepAsked W e equation (memberSymbolAsk β O Wi) s src
        ⟨tr.sign, tr.band, prefixOf tr.band.castSucc ν, β (s, tr.sign, tr.band) o⟩) := by
  classical
  have inBase (x : Fin v) := (ofOld_base_in symbols C clean e equation ctx symbolSet (nodeBudgets β)
    O free band Wi d room x).of_demands (inW x)
  have inTr (tr : TransitionRequest m) (htr : tr ∈ Wi.transitions) (x : Fin v) :=
    (MemberKept.request_In _ Wi d room x (Or.inr (Or.inl ⟨tr, htr, rfl⟩))).of_demands (inW x)
  refine ⟨fun s sign j l im => ?_, fun s sign j r => ?_, fun i o ho src ν B hsrc atBand read => ?_,
    fun tr htr s o ho src ν B hsrc atBand read => ?_⟩
  · have h : (⟨sign, j, prefixOf j.castSucc 0, 1⟩ : TransitionRequest m) ∈ memberSymbolAsk β O Wi j l im :=
      List.mem_append_left _ (List.mem_append_right _ (unit_mem_unitTransitions (mem_bandsFrom (mem_allBands _) le_rfl)))
    cases s <;> exact h
  · have h := (inBase (equation r)).transitions _ (transitions_equation_of_eq symbols C clean e equation ctx symbolSet (nodeBudgets β)
      rfl _ (List.mem_append_right _ (unit_mem_unitTransitions (mem_allBands (sign, j)))))
    cases s <;> exact h
  · obtain ⟨σ, sign, j⟩ := i
    exact asked_of_set inBase (fun j i im τ hτ => List.mem_append_left _ hτ) σ (mem_allBands (sign, j)) ho hsrc
      fun j' i' im' h => by
        subst h
        exact ⟨Fin.le_def.mpr (Nat.lt_succ_iff.mp atBand), read.2⟩
  · exact asked_of_set (inTr tr htr)
      (fun j i im τ hτ => List.mem_append_right _ (List.mem_flatMap.mpr ⟨tr, htr, hτ⟩)) s
      (List.mem_singleton_self (tr.sign, tr.band)) ho hsrc fun j' i' im' h => by
        subst h
        exact ⟨Fin.le_def.mpr (Nat.lt_succ_iff.mp atBand), read.2⟩

end Asks

#print axioms symbolTransitions_tail
#print axioms member_asks

end Hilbert16.CleanRoom.Series
